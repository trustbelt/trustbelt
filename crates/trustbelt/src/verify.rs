//! `trustbelt verify`: Verus with `--no-cheating` on the proved crates, each proved again only when
//! something it was proved from changed.
//!
//! A crate Verus proved with no error has a record of its proof (`proved`): on the next run a
//! crate whose record stands is neither cleaned nor proved, and is said proved before with its
//! count. Every other crate is cleaned, since cargo-verus proves nothing again when it thinks
//! nothing changed, and proved with every proved crate of the workspace it depends on given to
//! cargo with it, so that each is proved with the same flags whichever was named. `--again`
//! proves every crate from a clean state.
//!
//! Verus prints one result line for each crate it proves, `verification results:: N verified,
//! M errors`, as plain text among cargo's JSON messages and without the crate's name. A line comes
//! before cargo reports its crate built; a crate cargo finds fresh, built before, prints none. With
//! one job at a time (`--jobs 1`) a result line therefore belongs to the next crate cargo reports
//! built. With several, a line belongs to the next crate reported built only when no other line
//! came between: where two crates end at once their lines cannot be told apart, and those crates
//! are proved again, one at a time (`Tally::read`). A crate whose proof fails is never reported
//! built: its line, which counts errors, belongs to the crate whose errors came before it. A line
//! of a dependency such as `vstd` is therefore not counted for a requested crate, and a requested
//! crate that printed no line has no result and fails. So does one that reports `0 verified`: a
//! crate declared proved with nothing to prove. Cargo goes on past a crate that fails
//! (`--keep-going`), so every crate that does not depend on it gets its verdict, and one that does
//! is said not tried, because of which.

use anyhow::{Context, Result, bail};
use cargo_metadata::diagnostic::DiagnosticLevel;
use cargo_metadata::{Artifact, Message, Package, PackageId};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufReader;
use std::process::{ExitStatus, Stdio};

use crate::check;
use crate::proved::{self, Crate, Hashes, Made, Record, Seal};
use crate::record;
use crate::rules;
use crate::run::{self, Tools};
use crate::workspace::{self, Workspace};

/// What Verus reported for one crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Counts {
    pub verified: u64,
    pub errors: u64,
}

/// Reads a result line of Verus: `verification results:: 54 verified, 0 errors`.
pub fn result_line(line: &str) -> Option<Counts> {
    let rest = line.trim().strip_prefix("verification results:: ")?;
    let (verified, errors) = rest.split_once(", ")?;
    let verified = verified.strip_suffix(" verified")?.parse().ok()?;
    let errors = errors
        .strip_suffix(" errors")
        .or_else(|| errors.strip_suffix(" error"))?
        .parse()
        .ok()?;
    Some(Counts { verified, errors })
}

/// How the messages of a run are read: the packages Verus verifies, which take a result line
/// when built; those the run was asked to prove, which print exactly one; and whether cargo ran
/// one job at a time.
pub struct Reading<'a> {
    pub verified: &'a BTreeSet<PackageId>,
    pub roots: &'a BTreeSet<PackageId>,
    pub alone: bool,
}

/// The result lines of a run, by the crate each belongs to, the crates that gave an error, what
/// cargo reported built, and whether cargo finished well.
#[derive(Debug, Default)]
pub struct Tally {
    pub results: BTreeMap<PackageId, Vec<Counts>>,
    pub failed: BTreeSet<PackageId>,
    pub finished: Option<bool>,
    /// Every library and binary cargo reported, built now or fresh, by package.
    pub built: BTreeMap<PackageId, Vec<Artifact>>,
    /// The crates proved in this run whose line cannot be told apart from another crate's.
    pub unclear: BTreeSet<PackageId>,
    /// The crates reported built while lines they may not own waited, each group with the lines
    /// it took: together they are the group's own lines, but which is whose is not known.
    pub groups: Vec<(Vec<PackageId>, Vec<Counts>)>,
    /// A line went to a crate that did not print one, or was left at the end: no line of the
    /// run is known to be whose.
    pub lost: bool,
}

/// A crate to judge: its name, its package, and the crates of the workspace it depends on,
/// directly or through another, nearest first.
pub type Requested<'a> = (&'a str, &'a PackageId, Vec<(&'a str, &'a PackageId)>);

/// What became of one crate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Proved now, with this many verified and no error.
    Proved(u64),
    /// Proved before, with this many verified, and nothing it was proved from changed since.
    Before(u64),
    /// Proved now, but its result line cannot be told apart from another crate's.
    Unclear,
    /// Not proved, and why.
    Failed(String),
}

impl Verdict {
    /// The line `verify` prints for the crate `name`.
    pub fn line(&self, name: &str) -> String {
        match self {
            Verdict::Proved(verified) => format!("{name}: {verified} verified, 0 errors"),
            Verdict::Before(verified) => {
                format!("{name}: {verified} verified, 0 errors (proved before, nothing changed)")
            }
            Verdict::Unclear => format!(
                "{name}: FAILED: no result of its own: its line cannot be told apart from \
                 another crate's"
            ),
            Verdict::Failed(why) => format!("{name}: FAILED: {why}"),
        }
    }

    pub fn ok(&self) -> bool {
        matches!(self, Verdict::Proved(_) | Verdict::Before(_))
    }
}

impl Tally {
    /// Reads the messages of a run, printing what is meant for a person as it goes.
    ///
    /// With several jobs, a crate reported built takes the one line that came before it only when
    /// no other is waiting: two waiting lines may be its own and that of a crate still running,
    /// and are told apart only when they are equal. A crate built while lines it may not own wait
    /// is unclear, until no line waits; the crates built so and the lines they took are a group.
    /// A crate asked for that is built with no line waiting means a line went to a crate that did
    /// not print one; every crate asked for and built in the run is then unclear, and so is every
    /// one when a line is left at the end.
    pub fn read(
        messages: impl IntoIterator<Item = Message>,
        echo: bool,
        reading: &Reading,
    ) -> Tally {
        let mut tally = Tally::default();
        let mut pending: Vec<Counts> = Vec::new();
        let mut tainted = false;
        let mut group: (Vec<PackageId>, Vec<Counts>) = (Vec::new(), Vec::new());
        let mut lost = false;
        let mut speaking: Option<PackageId> = None;
        let mut erring: Vec<PackageId> = Vec::new();
        let mut told: BTreeSet<PackageId> = BTreeSet::new();
        for message in messages {
            match message {
                Message::TextLine(line) => match result_line(&line) {
                    // The line of a crate whose proof failed, which cargo never reports built.
                    Some(counts) if counts.errors > 0 && !erring.is_empty() => {
                        if let Some(id) = erring.pop() {
                            told.insert(id.clone());
                            tally.results.entry(id).or_default().push(counts);
                        }
                    }
                    Some(counts) => pending.push(counts),
                    None if echo => println!("{line}"),
                    None => {}
                },
                Message::CompilerMessage(message) => {
                    if echo && let Some(rendered) = &message.message.rendered {
                        eprint!("{rendered}");
                    }
                    if message.message.level == DiagnosticLevel::Error {
                        let id = message.package_id.clone();
                        tally.failed.insert(id.clone());
                        if !erring.contains(&id) && !told.contains(&id) {
                            erring.push(id);
                        }
                    }
                    speaking = Some(message.package_id);
                }
                Message::CompilerArtifact(artifact) => {
                    let id = artifact.package_id.clone();
                    let fresh = artifact.fresh;
                    tally.built.entry(id.clone()).or_default().push(artifact);
                    // A crate built before prints nothing, and one Verus does not verify neither.
                    if fresh || !reading.verified.contains(&id) {
                        continue;
                    }
                    if reading.alone {
                        let lines = std::mem::take(&mut pending);
                        tally.results.entry(id).or_default().extend(lines);
                        continue;
                    }
                    let exact = !tainted
                        && pending
                            .first()
                            .is_some_and(|first| pending.iter().all(|c| c == first));
                    match pending.first().copied() {
                        None => lost |= reading.roots.contains(&id),
                        Some(_) if exact => {
                            let counts = pending.remove(0);
                            tally.results.entry(id).or_default().push(counts);
                        }
                        Some(_) => {
                            tainted = true;
                            let counts = pending.remove(0);
                            tally.results.entry(id.clone()).or_default().push(counts);
                            tally.unclear.insert(id.clone());
                            group.0.push(id);
                            group.1.push(counts);
                        }
                    }
                    if pending.is_empty() {
                        tainted = false;
                        if !group.0.is_empty() {
                            tally.groups.push(std::mem::take(&mut group));
                        }
                    }
                }
                Message::BuildFinished(finished) => tally.finished = Some(finished.success),
                _ => {}
            }
        }
        if !pending.is_empty() {
            lost |= !reading.alone;
            if let Some(id) = speaking {
                tally.results.entry(id).or_default().extend(pending);
            }
        }
        tally.lost = lost;
        if lost {
            tally.groups.clear();
            let built: Vec<PackageId> = tally
                .built
                .iter()
                .filter(|(id, artifacts)| {
                    reading.roots.contains(*id) && artifacts.iter().any(|a| !a.fresh)
                })
                .map(|(id, _)| id.clone())
                .collect();
            tally.unclear.extend(built);
        }
        tally
    }

    /// Whether a crate gave an error, or a result line that counts one.
    fn failed(&self, id: &PackageId) -> bool {
        self.failed.contains(id)
            || self
                .results
                .get(id)
                .is_some_and(|all| all.iter().any(|c| c.errors > 0))
    }

    /// Whether cargo built the crate in this run, rather than finding it fresh.
    pub fn rebuilt(&self, id: &PackageId) -> bool {
        self.built
            .get(id)
            .is_some_and(|artifacts| artifacts.iter().any(|a| !a.fresh))
    }

    /// One verdict for each requested crate: its counts, or why it failed.
    pub fn judge(&self, requested: &[Requested]) -> Vec<Verdict> {
        requested
            .iter()
            .map(|(_, id, upstream)| {
                if self.unclear.contains(*id) && !self.failed(id) {
                    return Verdict::Unclear;
                }
                match self.results.get(*id).map(Vec::as_slice) {
                    None | Some([]) => match upstream.iter().find(|(_, up)| self.failed(up)) {
                        Some((failed, _)) => Verdict::Failed(format!(
                            "not tried: it depends on `{failed}`, which failed"
                        )),
                        None => Verdict::Failed(
                            "no result: it did not build, or Verus did not prove it".to_string(),
                        ),
                    },
                    Some(all) => {
                        let verified: u64 = all.iter().map(|c| c.verified).sum();
                        let errors: u64 = all.iter().map(|c| c.errors).sum();
                        let counts = format!("{verified} verified, {errors} errors");
                        match (verified, errors) {
                            (_, 1..) => Verdict::Failed(counts),
                            (0, 0) => Verdict::Failed(format!(
                                "{counts}: a crate declared proved \
                                 (`[package.metadata.verus] verify = true`) has nothing to \
                                 prove; write its blocks inside `verus! {{ ... }}`, or, if it is \
                                 a plain crate, delete `verify = true`"
                            )),
                            (1.., 0) => Verdict::Proved(verified),
                        }
                    }
                }
            })
            .collect()
    }
}

/// The crates of the workspace `package` depends on, directly or through another, nearest first;
/// a dependency of its tests aside.
fn upstream<'a>(workspace: &'a Workspace, package: &Package) -> Vec<&'a Package> {
    let members = workspace.members();
    let mut found: Vec<&Package> = Vec::new();
    let mut next = vec![package.id.clone()];
    while let Some(id) = next.first().cloned() {
        next.remove(0);
        let Some(at) = members.iter().find(|p| p.id == id) else {
            continue;
        };
        for dependency in &at.dependencies {
            if dependency.kind == cargo_metadata::DependencyKind::Development {
                continue;
            }
            if let Some(up) = members.iter().find(|p| p.name.as_str() == dependency.name)
                && up.id != package.id
                && !found.iter().any(|f| f.id == up.id)
            {
                found.push(up);
                next.push(up.id.clone());
            }
        }
    }
    found
}

/// The proved crates among `chosen`, or a refusal when there is none.
pub fn proved_among<'a>(chosen: &[&'a Package]) -> Result<Vec<&'a Package>> {
    let proved: Vec<&Package> = chosen
        .iter()
        .copied()
        .filter(|p| workspace::proved(p))
        .collect();
    if proved.is_empty() {
        let names: Vec<&str> = chosen.iter().map(|p| p.name.as_str()).collect();
        bail!("{}", nothing_to_prove(&names));
    }
    Ok(proved)
}

/// The refusal when none of the crates named, or no crate of the workspace when none is named,
/// is proved.
pub fn nothing_to_prove(names: &[&str]) -> String {
    if names.is_empty() {
        "no crate to prove: no crate of this workspace sets [package.metadata.verus] verify = \
         true, and a workspace of TrustBelt proves at least its domain"
            .to_string()
    } else {
        format!(
            "no crate to prove: none of {} sets [package.metadata.verus] verify = true",
            names.join(", ")
        )
    }
}

/// What `verify` and what it runs hold to prove a bounded context of `commands` commands, in
/// GB, before `MEMORY_MARGIN`: with one thread `.0 + .1 × commands`; a second thread adds
/// `MEMORY_SECOND × commands²`, and each after it `MEMORY_MORE.0 + MEMORY_MORE.1 × commands²`.
/// Verus holds the whole crate in one process; with more than one thread it sets up the state of
/// the modules it proves at once beside it, which grows with the square of the crate, so that the
/// second thread costs most, 2.5 GB at 150 commands, and each after it 0.3 to 0.5 GB.
///
/// Fitted on 28 November to the peaks of `trustbelt verify -p scale-domain` (the scope's
/// `memory.peak`, the tool, cargo, Verus and Z3 together) under a cap of 10 GB with no swap, on
/// the scale test's contexts, so that the estimate is on or above each peak:
///
/// | Commands | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 11 threads |
/// |---|---|---|---|---|---|---|---|---|
/// | 30 | 1.41 | 1.50 | | 1.71 | | 1.93 | | 2.31 GB |
/// | 80 | 3.07 | 3.78 | | 4.26 | | 4.55 | 4.89 | 5.34 GB |
/// | 120 | | | | | | | | 8.03 GB |
/// | 150 | 5.37 | 7.85 | 8.18 | 8.55 | 9.04 | 9.37 | 9.67 | 10.13 GB |
///
/// (150 commands with 8 and 11 threads under a cap of 13 GB.) Every coefficient is at least 0,
/// and the threads past the second count in a straight line, which the peaks of 8 and 11 threads
/// stand below: a context or a number of threads not measured is estimated above what the
/// measured ones show, and given fewer threads, never more.
pub const MEMORY_ONE: (f64, f64) = (0.29, 0.0376);
pub const MEMORY_SECOND: f64 = 0.000105;
pub const MEMORY_MORE: (f64, f64) = (0.101, 0.0000088);

/// What `verify` and what it runs hold to prove a crate with no bounded context, in GB, before
/// `MEMORY_MARGIN`, whatever its threads: on or above the peaks measured as those above on 28
/// November, the frame 0.53 GB with one thread and 0.71 GB with 11, `pair-values` 0.31 and 0.34 GB.
pub const MEMORY_OTHER: f64 = 0.75;

/// What `memory_needed` adds to the estimate: a run measured again held up to 3% more.
pub const MEMORY_MARGIN: f64 = 0.05;

/// What of the memory available `verify` fills at most with its estimate: the rest is room for a
/// context of another shape than the scale test's, and for what else runs.
pub const MEMORY_ROOM: f64 = 0.95;

/// The variable that sets the threads Verus proves with, whatever the size of the contexts.
pub const THREADS_VARIABLE: &str = "TRUSTBELT_VERIFY_THREADS";

/// The memory this process may still take, in bytes, and where it was read.
#[derive(Clone, Debug, PartialEq)]
pub struct Memory {
    pub bytes: u64,
    pub from: String,
}

const GB: f64 = 1024.0 * 1024.0 * 1024.0;

/// The memory available to this process: what the machine has available (`MemAvailable` of
/// `/proc/meminfo`), or less where a group of control of the process, or one above it, has a limit
/// (`memory.max` of cgroup v2) with less free under it, the files it holds counted free
/// (`file_cache`). `None` where neither can be read. What this process holds is already not free:
/// some 60 MB while Verus runs (`apart`).
pub fn memory_available() -> Option<Memory> {
    let machine = std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|text| {
            text.lines().find_map(|line| {
                let kb = line
                    .strip_prefix("MemAvailable:")?
                    .trim()
                    .strip_suffix("kB")?;
                kb.trim().parse::<u64>().ok()
            })
        })
        .map(|kb| Memory {
            bytes: kb * 1024,
            from: format!(
                "the {:.1} GB the machine has available",
                (kb * 1024) as f64 / GB
            ),
        });
    let group = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|text| {
            text.lines()
                .find_map(|line| line.strip_prefix("0::").map(str::to_string))
        });
    let mut limited: Option<Memory> = None;
    if let Some(group) = group {
        let mut path =
            std::path::PathBuf::from("/sys/fs/cgroup").join(group.trim_start_matches('/'));
        loop {
            let read = |name: &str| {
                std::fs::read_to_string(path.join(name))
                    .ok()
                    .and_then(|v| v.trim().parse::<u64>().ok())
            };
            if let (Some(max), Some(current)) = (read("memory.max"), read("memory.current")) {
                // What the group holds counts the files it read, which the kernel gives back
                // before it stops a process at the limit, as `MemAvailable` counts them free.
                let cached = std::fs::read_to_string(path.join("memory.stat"))
                    .map_or(0, |text| file_cache(&text));
                let free = max.saturating_sub(current.saturating_sub(cached));
                if limited.as_ref().is_none_or(|l| free < l.bytes) {
                    limited = Some(Memory {
                        bytes: free,
                        from: format!(
                            "the {:.1} GB free under the {:.1} GB limit of its group of control",
                            free as f64 / GB,
                            max as f64 / GB
                        ),
                    });
                }
            }
            if !path.pop() || path == std::path::Path::new("/sys/fs") {
                break;
            }
        }
    }
    match (machine, limited) {
        (Some(machine), Some(limited)) if limited.bytes < machine.bytes => Some(limited),
        (Some(machine), _) => Some(machine),
        (None, limited) => limited,
    }
}

/// The bytes of files a group of control holds that the kernel may give back, from its
/// `memory.stat`: `active_file` and `inactive_file`.
pub fn file_cache(stat: &str) -> u64 {
    stat.lines()
        .filter_map(|line| {
            let (name, bytes) = line.split_once(' ')?;
            match name {
                "active_file" | "inactive_file" => bytes.trim().parse::<u64>().ok(),
                _ => None,
            }
        })
        .sum()
}

/// What a crate is, as far as the memory Verus holds to prove it goes. `memory_needed` is the one
/// place a crate's memory is estimated: a crate of another kind is a variant here and an arm there.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Shape {
    /// A crate with a bounded context of this many commands.
    Context(usize),
    /// A crate with no bounded context: one of values a context shares, or the frame.
    Other,
    /// A crate of a tie: generic in what follows its left, so of about the same size whatever
    /// the contexts it ties.
    Tie,
    /// A crate of a `joins`, whose contexts hold this many commands together.
    Joined(usize),
}

impl Shape {
    /// The shape of a crate with `commands` commands in its bounded contexts.
    pub fn of(commands: usize) -> Shape {
        if commands == 0 {
            Shape::Other
        } else {
            Shape::Context(commands)
        }
    }

    /// The crate, for a person.
    fn described(self) -> String {
        match self {
            Shape::Context(commands) => format!("a context of {commands} commands"),
            Shape::Other => "a crate with no bounded context".to_string(),
            Shape::Tie => "a tie".to_string(),
            Shape::Joined(commands) => {
                format!("contexts joined, of {commands} commands together")
            }
        }
    }
}

/// What Verus holds, in GB, to prove the crate of a tie, whose proofs are generic in what follows
/// its left: measured on 28 November at about 0.35 GB for the tool hire's ties, and taken higher.
const MEMORY_TIE: f64 = 0.5;

/// What Verus holds, in GB, to prove the crate of a `joins`, by the commands of its contexts
/// together: the frame's theorems instantiated for the whole, a fixed part and one per command.
const MEMORY_JOINED: (f64, f64) = (0.3, 0.004);

/// What Verus needs, in GB, to prove a crate of `shape` with `threads` threads, `MEMORY_MARGIN`
/// included.
pub fn memory_needed(shape: Shape, threads: usize) -> f64 {
    let fitted = match shape {
        Shape::Context(commands) => {
            let c = commands as f64;
            let one = MEMORY_ONE.0 + MEMORY_ONE.1 * c;
            let second = if threads >= 2 {
                MEMORY_SECOND * c * c
            } else {
                0.0
            };
            let more = threads.saturating_sub(2) as f64 * (MEMORY_MORE.0 + MEMORY_MORE.1 * c * c);
            one + second + more
        }
        Shape::Other => MEMORY_OTHER,
        Shape::Tie => MEMORY_TIE,
        Shape::Joined(commands) => MEMORY_JOINED.0 + MEMORY_JOINED.1 * commands as f64,
    };
    fitted * (1.0 + MEMORY_MARGIN)
}

/// What the J largest of `shapes` need together with `threads` threads each.
fn needed_together(shapes: &[Shape], jobs: usize, threads: usize) -> f64 {
    let mut each: Vec<f64> = shapes.iter().map(|s| memory_needed(*s, threads)).collect();
    each.sort_by(|a, b| b.total_cmp(a));
    each.iter().take(jobs).sum()
}

/// How Verus is run: the crates cargo proves at once, the threads Verus proves each with (`None`:
/// Verus's own number), and why, for a person.
#[derive(Debug, Clone, PartialEq)]
pub struct Plan {
    pub jobs: usize,
    pub threads: Option<usize>,
    pub why: String,
}

impl Plan {
    /// The line `verify` prints before Verus runs.
    pub fn line(&self) -> String {
        match (self.threads, self.jobs) {
            (Some(threads), 1) => {
                format!("verify: Verus proves with {threads} threads: {}", self.why)
            }
            (Some(threads), jobs) => format!(
                "verify: Verus proves with {threads} threads in each of {jobs} crates at once: {}",
                self.why
            ),
            (None, _) => format!(
                "verify: Verus proves with its own number of threads: {}",
                self.why
            ),
        }
    }
}

/// The jobs and threads Verus proves `shapes` with, at most `at_once` crates at a time as their
/// dependencies allow, and why.
///
/// The jobs are as many as can be proved at once, up to one less than the cores, and the threads
/// of each the cores but one shared among them: many crates take many jobs, one large crate the
/// threads. Then the threads, and after them the jobs, are fewer until the estimates of the
/// largest crates proved at once (`memory_needed`) fit in `MEMORY_ROOM` of the memory available.
/// One job of one thread where none fits, and the line says so. `THREADS_VARIABLE` sets the
/// threads where it holds a number above 0, and the jobs follow it. Where the memory cannot be
/// read, one job and Verus's own number of threads.
pub fn plan_for(
    shapes: &[Shape],
    at_once: usize,
    set: Option<&str>,
    memory: Option<&Memory>,
    cores: usize,
) -> Result<Plan> {
    let most = cores.saturating_sub(1).max(1);
    let jobs_most = at_once.min(shapes.len()).min(most).max(1);
    // The crate that needs the most with `threads` threads.
    let largest = |threads: usize| {
        shapes
            .iter()
            .copied()
            .max_by(|a, b| memory_needed(*a, threads).total_cmp(&memory_needed(*b, threads)))
            .unwrap_or(Shape::Other)
    };
    let fits =
        |jobs: usize, threads: usize, room: f64| needed_together(shapes, jobs, threads) <= room;
    if let Some(set) = set {
        let threads = match set.trim().parse::<usize>() {
            Ok(threads) if threads > 0 => threads,
            _ => bail!("{THREADS_VARIABLE} is `{set}`: write a number of threads above 0"),
        };
        let jobs = memory.map_or(1, |memory| {
            let room = memory.bytes as f64 / GB * MEMORY_ROOM;
            (1..=jobs_most)
                .rev()
                .find(|&jobs| fits(jobs, threads, room))
                .unwrap_or(1)
        });
        return Ok(Plan {
            jobs,
            threads: Some(threads),
            why: format!("{THREADS_VARIABLE} sets it"),
        });
    }
    let Some(memory) = memory else {
        return Ok(Plan {
            jobs: 1,
            threads: None,
            why: format!(
                "the memory available cannot be read, so Verus takes its own number, one less \
                 than the cores, one crate at a time; {THREADS_VARIABLE} sets another"
            ),
        });
    };
    let room = memory.bytes as f64 / GB * MEMORY_ROOM;
    let chosen = (1..=jobs_most).rev().find_map(|jobs| {
        let share = most.div_ceil(jobs);
        (1..=share)
            .rev()
            .find(|&threads| fits(jobs, threads, room))
            .map(|threads| (jobs, threads))
    });
    let estimate = |largest: Shape| {
        format!(
            "{} needs some {:.1} GB with one thread, {:.1} GB with two",
            largest.described(),
            memory_needed(largest, 1),
            memory_needed(largest, 2)
        )
    };
    let Some((jobs, threads)) = chosen else {
        let largest = largest(1);
        let estimate = estimate(largest);
        return Ok(Plan {
            jobs: 1,
            threads: Some(1),
            why: format!(
                "{estimate}; not even one thread ({:.1} GB) fits in {:.0}% of {}, so Verus may \
                 run out of memory: free memory, or split the context into two that share values",
                memory_needed(largest, 1),
                MEMORY_ROOM * 100.0,
                memory.from
            ),
        });
    };
    let need = needed_together(shapes, jobs, threads);
    let estimate = estimate(largest(threads));
    let why = if jobs > 1 {
        format!(
            "{} crates to prove, {} at once at most as they depend on each other; the {jobs} \
             largest need some {need:.1} GB together with {threads} threads each, which fits in \
             {:.0}% of {}; {THREADS_VARIABLE} sets the threads",
            shapes.len(),
            at_once.max(1),
            MEMORY_ROOM * 100.0,
            memory.from
        )
    } else if threads == most {
        format!(
            "{estimate}; {threads} threads ({need:.1} GB), one for each core but one, fit in {}; \
             {THREADS_VARIABLE} sets another number",
            memory.from
        )
    } else {
        format!(
            "{estimate}; {threads} threads ({need:.1} GB) are the most that fit in {:.0}% of {}; \
             {THREADS_VARIABLE} sets another number",
            MEMORY_ROOM * 100.0,
            memory.from
        )
    };
    Ok(Plan {
        jobs,
        threads: Some(threads),
        why,
    })
}

/// Runs the rules before Verus, as the gate `rules` of `check` runs them and by the function it
/// calls: every rule of its kind on each crate to prove; on every other plain crate the rules a
/// proof depends on (`rules::PROOF_RULES`), since a block of a domain written there is never
/// proved; `declared` on every other crate the rules hold; and the rules of the workspace. With a
/// finding, `verify` refuses, as `check` stops at the gate: so `verify` alone passes no crate that
/// `check` refuses at its rules.
fn rules_hold(workspace: &Workspace, proved: &[&Package]) -> Result<bool> {
    let mut held = Vec::new();
    let mut others = Vec::new();
    for package in workspace.members() {
        let Some(kind) = workspace.kind(package) else {
            continue;
        };
        if proved.iter().any(|p| p.id == package.id) || kind == workspace::Kind::Plain {
            held.push((package, kind));
        } else {
            others.push((package, kind));
        }
    }
    let (whole, mut crates) = check::rules_findings(workspace, &held)?;
    for (package, _, findings) in &mut crates {
        if !proved.iter().any(|p| p.id == package.id) {
            findings.retain(|f| rules::PROOF_RULES.contains(&f.rule));
        }
    }
    for (package, kind) in others {
        let findings = rules::declared(package, kind)
            .into_iter()
            .map(|f| rules::Finding {
                path: f
                    .path
                    .strip_prefix(workspace.root())
                    .map_or(f.path.clone(), Into::into),
                ..f
            })
            .collect();
        crates.push((package, kind, findings));
    }
    let count = check::print_rules(&(whole, crates));
    if count > 0 {
        println!(
            "verify: refused: {count} findings of the rules; Verus runs once the rules hold, as \
             in `check`. Fix them (the page of each rule found, named above, shows what it \
             wants), then verify again"
        );
    }
    Ok(count == 0)
}

/// Proves the named crates, or every proved crate of the workspace when none is named: first the
/// rules (`rules_hold`), then Verus (`prove`).
pub fn verify(
    workspace: &Workspace,
    packages: &[String],
    explain: bool,
    again: bool,
) -> Result<bool> {
    let chosen = if packages.is_empty() {
        workspace.proved()
    } else {
        workspace.chosen(packages)?
    };
    let proved = proved_among(&chosen)?;
    workspace.refuse_unsafe_layout()?;
    workspace.refuse_other_macros()?;
    if !apart(|| rules_hold(workspace, &proved))? {
        return Ok(false);
    }
    prove(workspace, packages, explain, again)
}

/// Runs `work` on a thread of its own and waits for it. What the rules and the count of commands
/// read, the text of every file and of what each block becomes, is freed when they end, but the
/// allocator of the main thread keeps the pages and this process held them while Verus ran: at
/// 150 commands 0.8 GB, of which 40 MB was still in use (28 November). Freed on a thread that
/// has ended, they go back to the system, and the process holds 60 MB.
pub(crate) fn apart<T: Send>(work: impl FnOnce() -> Result<T> + Send) -> Result<T> {
    std::thread::scope(|scope| {
        scope
            .spawn(work)
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// What `cargo verus` is given before the crates, and after them but for the jobs and the
/// threads: what a record holds as the flags of its proof.
const BEFORE_CRATES: [&str; 4] = ["verus", "verify", "--fwd-verus-args-to", "roots"];
const AFTER_CRATES: [&str; 2] = ["--message-format=json", "--keep-going"];
const TO_VERUS: [&str; 2] = ["--", "--no-cheating"];

/// The flags of a proof, as a record holds them: `--explain` makes another proof, of conditions
/// written without their messages.
fn flags(explain: bool) -> Vec<String> {
    let mut flags: Vec<String> = BEFORE_CRATES
        .iter()
        .chain(AFTER_CRATES.iter())
        .chain(TO_VERUS.iter())
        .map(ToString::to_string)
        .collect();
    if explain {
        flags.push("--expand-errors".into());
        flags.push(format!("{}=1", trustbelt_dsl::EXPLAINING));
    }
    flags
}

/// The proved crates `chosen` and every proved crate of the workspace they depend on, each after
/// those it depends on.
fn with_upstream<'a>(workspace: &'a Workspace, chosen: &[&'a Package]) -> Vec<&'a Package> {
    fn visit<'a>(workspace: &'a Workspace, package: &'a Package, out: &mut Vec<&'a Package>) {
        if out.iter().any(|p| p.id == package.id) {
            return;
        }
        for up in upstream(workspace, package).into_iter().rev() {
            if workspace::proved(up) {
                visit(workspace, up, out);
            }
        }
        if !out.iter().any(|p| p.id == package.id) {
            out.push(package);
        }
    }
    let mut out = Vec::new();
    for package in chosen {
        visit(workspace, package, &mut out);
    }
    out
}

/// The most of `crates` cargo can prove at once: those of one rank, each crate ranked one above
/// the highest of `crates` it depends on.
fn at_once(workspace: &Workspace, crates: &[&Package]) -> usize {
    let mut rank: BTreeMap<&PackageId, usize> = BTreeMap::new();
    for package in crates {
        let below = upstream(workspace, package)
            .iter()
            .filter_map(|up| rank.get(&up.id).map(|r| r + 1))
            .max()
            .unwrap_or(0);
        rank.insert(&package.id, below);
    }
    let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
    for r in rank.values() {
        *counts.entry(*r).or_default() += 1;
    }
    counts.values().copied().max().unwrap_or(1)
}

/// One run of `cargo verus` on `roots`, read as it goes.
fn run_verus(
    tools: &Tools,
    root: &std::path::Path,
    roots: &[&Package],
    plan: &Plan,
    explain: bool,
    reading: &Reading,
) -> Result<(Tally, ExitStatus)> {
    let selection: Vec<&str> = roots.iter().flat_map(|p| ["-p", p.name.as_str()]).collect();
    // cargo-verus wants the packages before the options it passes to cargo untouched.
    let mut command = tools.cargo(root, &BEFORE_CRATES)?;
    let jobs = plan.jobs.to_string();
    command
        .args(&selection)
        .args(["--message-format=json", "--jobs", &jobs, "--keep-going"])
        .args(TO_VERUS);
    if let Some(threads) = plan.threads {
        command.args(["--num-threads", &threads.to_string()]);
    }
    // Verus does not open a condition that carries a message of the blocks, so with `--explain`
    // the blocks write their conditions bare (`trustbelt_dsl::EXPLAINING`).
    if explain {
        command.arg("--expand-errors");
        command.env(trustbelt_dsl::EXPLAINING, "1");
    }
    let mut child = command.stdout(Stdio::piped()).spawn()?;
    let tally = match child.stdout.take() {
        Some(stdout) => Tally::read(
            Message::parse_stream(BufReader::new(stdout)).map_while(Result::ok),
            true,
            reading,
        ),
        None => Tally::default(),
    };
    let status = child.wait()?;
    Ok((tally, status))
}

/// Removes what cargo built of `crates`, so that cargo-verus, which proves nothing again when it
/// thinks nothing changed, proves them.
fn clean(tools: &Tools, root: &std::path::Path, crates: &[&Package]) -> Result<()> {
    let selection: Vec<&str> = crates
        .iter()
        .flat_map(|p| ["-p", p.name.as_str()])
        .collect();
    let mut clean = tools.cargo(root, &["clean"])?;
    clean.args(&selection).stderr(Stdio::null());
    run::succeed(clean, "cargo clean")
}

/// The shape of each crate, from its commands.
fn shapes_of(workspace: &Workspace, crates: &[&Package]) -> Result<BTreeMap<PackageId, Shape>> {
    apart(|| {
        crates
            .iter()
            .map(|package| {
                let shape = match crate::document::tied_of(workspace, package)? {
                    Some(crate::document::Tied::Tie) => Shape::Tie,
                    Some(crate::document::Tied::Joins) => {
                        let mut commands = 0;
                        for context in workspace.domain_dependencies(package) {
                            if crate::document::tied_of(workspace, context)?.is_none() {
                                commands += crate::document::commands_of(workspace, context)?;
                            }
                        }
                        Shape::Joined(commands)
                    }
                    None => Shape::of(crate::document::commands_of(workspace, package)?),
                };
                Ok((package.id.clone(), shape))
            })
            .collect()
    })
}

/// The plan for proving `crates`, from their shapes and the memory free now.
fn plan_of(
    crates: &[&Package],
    shapes: &BTreeMap<PackageId, Shape>,
    at_once: usize,
) -> Result<Plan> {
    let shapes: Vec<Shape> = crates
        .iter()
        .map(|p| shapes.get(&p.id).copied().unwrap_or(Shape::Other))
        .collect();
    let set = std::env::var(THREADS_VARIABLE).ok();
    let cores = std::thread::available_parallelism().map_or(1, usize::from);
    plan_for(
        &shapes,
        at_once,
        set.as_deref(),
        memory_available().as_ref(),
        cores,
    )
}

/// Runs Verus on the named crates, or on every proved crate of the workspace when none is named,
/// once the rules hold: `verify` runs them first, and `check` at its gate `rules`. Every proved
/// crate of the workspace a named one depends on is proved with it where its record does not
/// stand, and said then. A crate whose record stands is said proved before; `again` proves every
/// crate from a clean state.
pub fn prove(
    workspace: &Workspace,
    packages: &[String],
    explain: bool,
    again: bool,
) -> Result<bool> {
    let chosen = if packages.is_empty() {
        workspace.proved()
    } else {
        workspace.chosen(packages)?
    };
    let named: BTreeSet<PackageId> = proved_among(&chosen)?
        .iter()
        .map(|p| p.id.clone())
        .collect();
    let proved = with_upstream(workspace, &proved_among(&chosen)?);
    let pins = &workspace.settings.verus;
    let platform = workspace::this_platform()?;
    let dir = workspace::verus_dir(&pins.release, platform)?;
    if !dir.join("cargo-verus").is_file() {
        bail!(
            "Verus {} is not installed in {}; run `trustbelt setup`",
            pins.release,
            dir.display()
        );
    }
    // Before anything of Verus runs: every file of it is the one `setup` recorded, from the
    // archive the workspace pins.
    let archive = pins.sha256(platform)?;
    record::check(&dir, archive).with_context(|| {
        format!(
            "verify: refused: Verus {} is not what was installed",
            pins.release
        )
    })?;
    let tools = Tools::new(Some(dir.clone()), &pins.toolchain)?;
    let root = workspace.root();
    let names = |crates: &[&Package]| {
        crates
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    };
    let asked: Vec<&Package> = proved
        .iter()
        .copied()
        .filter(|p| named.contains(&p.id))
        .collect();
    println!("verify: {}", names(&asked));

    // What the proofs are made with, and the records that stand.
    let verus = vec![
        pins.release.clone(),
        platform.to_string(),
        dir.display().to_string(),
        archive.to_string(),
        record::digest_of(&record::path_of(&dir))?,
    ];
    let flags = flags(explain);
    let made = Made::now(&tools, root, &verus, &pins.toolchain, &flags)?;
    let records = proved::dir_of(workspace);
    let seal = match Seal::of_this_machine() {
        Ok(seal) => Some(seal),
        Err(error) => {
            println!("verify: no proof is left standing or recorded: {error:#}");
            None
        }
    };
    let mut hashes = Hashes::default();
    let crates: Vec<Crate> = proved
        .iter()
        .map(|p| Crate::of(&workspace.metadata, p, &mut hashes))
        .collect();
    let mut standing: BTreeMap<String, Record> = BTreeMap::new();
    let mut why: BTreeMap<String, String> = BTreeMap::new();
    for krate in &crates {
        let name = krate.package.name.to_string();
        let Some(seal) = &seal else {
            why.insert(name, "no key seals a record on this machine".into());
            continue;
        };
        if again {
            why.insert(name, "`--again` proves every crate again".into());
            continue;
        }
        let keys = keys_of(&standing);
        match proved::standing(&records, seal, &made, krate, &keys, root, &mut hashes) {
            Ok(record) => {
                standing.insert(name, record);
            }
            Err(reason) => {
                why.insert(name, reason);
            }
        }
    }
    let to_prove: Vec<&Package> = proved
        .iter()
        .copied()
        .filter(|p| !standing.contains_key(p.name.as_str()))
        .collect();
    if to_prove.is_empty() {
        for package in &asked {
            let verified = standing
                .get(package.name.as_str())
                .map_or(0, |r| r.verified);
            println!("verify: {}", Verdict::Before(verified).line(&package.name));
        }
        println!(
            "verify: nothing a crate was proved from changed since its proof, so Verus did not \
             run; `--again` proves every crate again"
        );
        println!(
            "verify: {} of {} crates proved without error",
            asked.len(),
            asked.len()
        );
        return Ok(true);
    }
    for package in &to_prove {
        let reason = why.get(package.name.as_str()).map_or("", String::as_str);
        let below = if named.contains(&package.id) {
            ""
        } else {
            ", with the crates named, which depend on it"
        };
        println!("verify: {}: to prove{below}: {reason}", package.name);
    }
    for package in &to_prove {
        proved::remove(&records, &package.name)?;
    }
    clean(&tools, root, &to_prove)?;

    let verified_ids: BTreeSet<PackageId> = workspace
        .metadata
        .packages
        .iter()
        .filter(|p| workspace::proved(p))
        .map(|p| p.id.clone())
        .collect();
    let roots: BTreeSet<PackageId> = proved.iter().map(|p| p.id.clone()).collect();
    let requested: Vec<Requested> = proved
        .iter()
        .map(|p| {
            let upstream = upstream(workspace, p)
                .into_iter()
                .map(|up| (up.name.as_str(), &up.id))
                .collect();
            (p.name.as_str(), &p.id, upstream)
        })
        .collect();

    let shapes = shapes_of(workspace, &to_prove)?;
    let plan = plan_of(&to_prove, &shapes, at_once(workspace, &to_prove))?;
    println!("{}", plan.line());
    let reading = Reading {
        verified: &verified_ids,
        roots: &roots,
        alone: plan.jobs == 1,
    };
    let (tally, status) = run_verus(&tools, root, &proved, &plan, explain, &reading)?;
    let mut finished = vec![(tally.finished, status)];
    let mut built = tally.built.clone();
    let mut verdicts: Vec<Verdict> = tally
        .judge(&requested)
        .into_iter()
        .zip(&proved)
        .map(
            |(verdict, package)| match standing.get(package.name.as_str()) {
                Some(record) if !tally.rebuilt(&package.id) => Verdict::Before(record.verified),
                _ => verdict,
            },
        )
        .collect();

    // Crates that ended at once with another, whose lines cannot be told apart: proved again one
    // at a time, where a line belongs to the crate built after it, all of a group but its
    // largest, which takes the line of the group left.
    let unclear: BTreeSet<PackageId> = proved
        .iter()
        .zip(&verdicts)
        .filter(|(_, verdict)| **verdict == Verdict::Unclear)
        .map(|(package, _)| package.id.clone())
        .collect();
    let mut inferred: Vec<(PackageId, Vec<Counts>, Vec<PackageId>)> = Vec::new();
    for (members, lines) in &tally.groups {
        let whole = members.len() >= 2
            && members.iter().all(|id| unclear.contains(id))
            && lines.iter().all(|c| c.errors == 0 && c.verified > 0);
        if !whole {
            continue;
        }
        let largest = members
            .iter()
            .max_by(|a, b| {
                let size = |id: &PackageId| shapes.get(id).map_or(0.0, |s| memory_needed(*s, 1));
                size(a).total_cmp(&size(b))
            })
            .cloned();
        if let Some(largest) = largest {
            let others = members
                .iter()
                .filter(|id| **id != largest)
                .cloned()
                .collect();
            inferred.push((largest, lines.clone(), others));
        }
    }
    let mut again: Vec<&Package> = proved
        .iter()
        .copied()
        .filter(|p| unclear.contains(&p.id) && !inferred.iter().any(|(x, _, _)| *x == p.id))
        .collect();
    for round in 0..2 {
        if again.is_empty() {
            break;
        }
        println!(
            "verify: {} ended at once with another crate, and what Verus printed for each cannot \
             be told apart; proved again, one at a time",
            names(&again)
        );
        clean(&tools, root, &again)?;
        let alone = plan_of(&again, &shapes, 1)?;
        println!("{}", alone.line());
        let reading = Reading {
            alone: true,
            ..reading
        };
        let (next, status) = run_verus(&tools, root, &proved, &alone, explain, &reading)?;
        finished.push((next.finished, status));
        let judged = next.judge(&requested);
        for ((verdict, package), now) in verdicts.iter_mut().zip(&proved).zip(judged) {
            if again.iter().any(|p| p.id == package.id) || next.rebuilt(&package.id) {
                *verdict = now;
            }
        }
        for (id, artifacts) in next.built {
            built.insert(id, artifacts);
        }
        // The largest of a group takes the line left once the others have theirs; where the
        // others' lines are not the group's, it is proved again too.
        again.clear();
        for (largest, lines, others) in std::mem::take(&mut inferred) {
            let mut left = lines;
            let mut whole = true;
            for other in &others {
                let at = proved.iter().position(|p| p.id == *other);
                let found = at.and_then(|at| match verdicts[at] {
                    Verdict::Proved(verified) => left
                        .iter()
                        .position(|c| c.verified == verified && c.errors == 0),
                    _ => None,
                });
                match found {
                    Some(index) => {
                        left.remove(index);
                    }
                    None => whole = false,
                }
            }
            let Some(at) = proved.iter().position(|p| p.id == largest) else {
                continue;
            };
            match left.as_slice() {
                [only] if whole && verdicts[at] == Verdict::Unclear => {
                    verdicts[at] = Verdict::Proved(only.verified);
                }
                _ if verdicts[at] == Verdict::Unclear && round == 0 => again.push(proved[at]),
                _ => {}
            }
        }
    }
    // A crate not named is said when it was proved in this run, or failed.
    let shown: Vec<bool> = proved
        .iter()
        .zip(&verdicts)
        .map(|(p, verdict)| named.contains(&p.id) || !matches!(verdict, Verdict::Before(_)))
        .collect();
    for ((package, verdict), shown) in proved.iter().zip(&verdicts).zip(&shown) {
        if *shown {
            println!("verify: {}", verdict.line(&package.name));
        }
    }

    // The records: of a crate proved now, once every run ran to its end and nothing a proof is
    // made with changed while Verus ran; and none of a crate that failed.
    for (package, verdict) in proved.iter().zip(&verdicts) {
        if !verdict.ok() {
            proved::remove(&records, &package.name)?;
        }
    }
    let ended = finished
        .iter()
        .all(|(finished, status)| finished.is_some() && status.code().is_some());
    if let Some(seal) = &seal {
        let after = Made::now(&tools, root, &verus, &pins.toolchain, &flags)?;
        if !ended {
            println!("verify: cargo verus did not run to its end, so no proof is recorded");
        } else if let Some(changed) = made.differs(&after, root) {
            println!("verify: no proof is recorded: while Verus ran, {changed}");
        } else {
            let mut hashes = Hashes::default();
            let mut kept: BTreeMap<String, Record> = BTreeMap::new();
            for (krate, verdict) in crates.iter().zip(&verdicts) {
                let name = krate.package.name.to_string();
                let keys = keys_of(&kept);
                let record = match verdict {
                    Verdict::Proved(verified) => proved::take(
                        seal,
                        &made,
                        krate,
                        &keys,
                        &built,
                        *verified,
                        root,
                        &mut hashes,
                    ),
                    Verdict::Before(_) => {
                        proved::standing(&records, seal, &made, krate, &keys, root, &mut hashes)
                    }
                    _ => continue,
                };
                match record {
                    Ok(record) => {
                        if matches!(verdict, Verdict::Proved(_)) {
                            proved::write(&records, &record)?;
                        }
                        kept.insert(name, record);
                    }
                    Err(reason) => {
                        proved::remove(&records, &name)?;
                        println!(
                            "verify: {name}: proved, but no record of it stands, so it is proved \
                             again next time: {reason}"
                        );
                    }
                }
            }
        }
    }

    let said: Vec<&Verdict> = verdicts
        .iter()
        .zip(&shown)
        .filter(|(_, shown)| **shown)
        .map(|(verdict, _)| verdict)
        .collect();
    let proven = said.iter().filter(|v| v.ok()).count();
    let all = said.len();
    let whole = finished
        .iter()
        .all(|(finished, status)| status.success() && *finished == Some(true));
    if proven == all && verdicts.iter().all(Verdict::ok) && whole {
        println!("verify: {proven} of {proven} crates proved without error");
        Ok(true)
    } else {
        let build = match finished
            .iter()
            .find(|(finished, status)| !status.success() || *finished != Some(true))
        {
            Some((_, status)) => format!("; cargo verus ended with {status}"),
            None => String::new(),
        };
        println!("verify: FAILED: {proven} of {all} crates proved without error{build}");
        Ok(false)
    }
}

/// The keys of the records that stand, by crate.
fn keys_of(records: &BTreeMap<String, Record>) -> BTreeMap<String, String> {
    records
        .iter()
        .map(|(name, record)| (name.clone(), record.key.clone()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn artifact(id: &str) -> String {
        format!(
            r#"{{"reason":"compiler-artifact","package_id":"{id}","manifest_path":"/w/Cargo.toml","target":{{"kind":["lib"],"crate_types":["lib"],"name":"x","src_path":"/w/src/lib.rs","edition":"2024","doc":true,"doctest":true,"test":true}},"profile":{{"opt_level":"0","debuginfo":2,"debug_assertions":true,"overflow_checks":true,"test":false}},"features":[],"filenames":[],"executable":null,"fresh":false}}"#
        )
    }

    const VSTD: &str = "registry+https://github.com/rust-lang/crates.io-index#vstd@0.0.0";
    const FRAME: &str = "path+file:///w/crates/trustbelt-domain#0.0.1";
    const DESK: &str = "path+file:///w/desk#desk-domain@0.0.1";

    const DEPOT: &str = "path+file:///w/depot#depot-domain@0.0.1";

    fn id(repr: &str) -> PackageId {
        PackageId { repr: repr.into() }
    }

    /// The messages of a run of one job at a time, with every crate named here one Verus verifies
    /// and the frame, the desk and the depot asked for.
    fn tally(lines: &[String]) -> Tally {
        read(lines, true)
    }

    fn read(lines: &[String], alone: bool) -> Tally {
        let text = lines.join("\n");
        let verified: BTreeSet<PackageId> = [VSTD, FRAME, DESK, DEPOT].map(id).into();
        let roots: BTreeSet<PackageId> = [FRAME, DESK, DEPOT].map(id).into();
        Tally::read(
            Message::parse_stream(text.as_bytes()).map_while(Result::ok),
            false,
            &Reading {
                verified: &verified,
                roots: &roots,
                alone,
            },
        )
    }

    fn judge(tally: &Tally) -> Vec<(String, bool)> {
        let frame = id(FRAME);
        let desk = id(DESK);
        lines(
            tally,
            &[
                ("trustbelt-domain", &frame, Vec::new()),
                ("desk-domain", &desk, vec![("trustbelt-domain", &frame)]),
            ],
        )
    }

    fn lines(tally: &Tally, requested: &[Requested]) -> Vec<(String, bool)> {
        tally
            .judge(requested)
            .iter()
            .zip(requested)
            .map(|(verdict, (name, _, _))| (verdict.line(name), verdict.ok()))
            .collect()
    }

    /// The threads for one crate of `commands` commands, and why.
    fn threads_for(
        commands: usize,
        set: Option<&str>,
        memory: Option<&Memory>,
        cores: usize,
    ) -> Result<(Option<usize>, String)> {
        let plan = plan_for(&[Shape::of(commands)], 1, set, memory, cores)?;
        assert_eq!(plan.jobs, 1);
        Ok((plan.threads, plan.why))
    }

    /// The threads are the most whose estimate fits in the memory available, up to one less than
    /// the cores, at least one, and `TRUSTBELT_VERIFY_THREADS` sets any number.
    #[test]
    fn verus_is_given_the_threads_that_fit() -> Result<()> {
        // Plenty: one less than the cores.
        let (threads, why) = threads_for(30, None, Some(&gb(64.0)), 12)?;
        assert_eq!(threads, Some(11));
        assert!(why.contains("a context of 30 commands needs"), "{why}");
        // Less: the most that fit, in room.
        let (threads, _) = threads_for(150, None, Some(&gb(10.0)), 12)?;
        let threads = threads.expect("a number");
        assert!((1..11).contains(&threads), "{threads}");
        assert!(memory_needed(Shape::Context(150), threads) <= 10.0 * MEMORY_ROOM);
        assert!(memory_needed(Shape::Context(150), threads + 1) > 10.0 * MEMORY_ROOM);
        // None fits: one, and the line says what to do.
        let (threads, why) = threads_for(150, None, Some(&gb(1.0)), 12)?;
        assert_eq!(threads, Some(1));
        assert!(why.contains("not even one thread"), "{why}");
        // Unknown memory: Verus's own number.
        assert_eq!(threads_for(150, None, None, 12)?.0, None);
        // One core: one thread.
        assert_eq!(threads_for(10, None, Some(&gb(64.0)), 1)?.0, Some(1));
        assert_eq!(threads_for(500, Some("8"), Some(&gb(1.0)), 12)?.0, Some(8));
        assert!(threads_for(10, Some("0"), None, 12).is_err());
        assert!(threads_for(10, Some("many"), None, 12).is_err());
        Ok(())
    }

    /// The peaks `MEMORY_ONE`, `MEMORY_SECOND` and `MEMORY_MORE` were fitted to, in GB: commands,
    /// threads, the scope's `memory.peak` (28 November).
    const MEASURED: [(usize, usize, f64); 20] = [
        (30, 1, 1.41),
        (30, 2, 1.50),
        (30, 4, 1.71),
        (30, 6, 1.93),
        (30, 11, 2.31),
        (80, 1, 3.07),
        (80, 2, 3.78),
        (80, 4, 4.26),
        (80, 6, 4.55),
        (80, 8, 4.89),
        (80, 11, 5.34),
        (120, 11, 8.03),
        (150, 1, 5.37),
        (150, 2, 7.85),
        (150, 3, 8.18),
        (150, 4, 8.55),
        (150, 5, 9.04),
        (150, 6, 9.37),
        (150, 8, 9.67),
        (150, 11, 10.13),
    ];

    fn gb(n: f64) -> Memory {
        Memory {
            bytes: (n * GB) as u64,
            from: format!("{n} GB"),
        }
    }

    /// The estimate is on or above every peak it was fitted to before its margin, and the margin
    /// above it.
    #[test]
    fn the_estimate_is_above_every_measured_peak() {
        for (commands, threads, peak) in MEASURED {
            let fitted = memory_needed(Shape::Context(commands), threads) / (1.0 + MEMORY_MARGIN);
            assert!(
                fitted >= peak,
                "{commands} commands, {threads} threads: {fitted:.2} GB below {peak} GB"
            );
            assert!(
                fitted <= peak * 1.11,
                "{commands} commands, {threads} threads: {fitted:.2} GB, far above {peak} GB"
            );
        }
    }

    /// More commands or more threads are never estimated less.
    #[test]
    fn the_estimate_grows_with_the_commands_and_the_threads() {
        for commands in 0..=300 {
            for threads in 1..=64 {
                let here = memory_needed(Shape::Context(commands), threads);
                assert!(memory_needed(Shape::Context(commands + 1), threads) >= here);
                assert!(memory_needed(Shape::Context(commands), threads + 1) >= here);
            }
        }
    }

    /// Under a cap of 10 GB, of which the tool holds some 0.1 GB when it reads it: the most threads
    /// measured to stay under it, by the margin and the room; at 150 commands 4 threads, measured
    /// at 8.55 GB, where 5 held 9.04 GB.
    #[test]
    fn under_ten_gb_the_measured_threads_that_fit_are_chosen() -> Result<()> {
        let free = gb(9.9);
        for (commands, chosen) in [(30, 11), (80, 11), (120, 11), (150, 4)] {
            let (threads, why) = threads_for(commands, None, Some(&free), 12)?;
            assert_eq!(threads, Some(chosen), "{commands} commands: {why}");
            let measured = MEASURED
                .iter()
                .find(|(c, t, _)| *c == commands && *t == chosen)
                .map(|(_, _, peak)| *peak)
                .expect("the choice was measured");
            assert!(measured < 10.0 * 0.9, "{commands} commands: {measured} GB");
        }
        Ok(())
    }

    /// Uncapped, as on a machine of 24 GB with some 21 GB available, every context takes one
    /// thread for each core but one, measured at 10.13 GB with 150 commands; with little free,
    /// fewer, and one where none fits.
    #[test]
    fn with_more_or_less_free_the_threads_follow() -> Result<()> {
        for commands in [30, 80, 120, 150] {
            assert_eq!(
                threads_for(commands, None, Some(&gb(21.0)), 12)?.0,
                Some(11)
            );
        }
        assert_eq!(threads_for(30, None, Some(&gb(4.0)), 12)?.0, Some(11));
        assert_eq!(threads_for(80, None, Some(&gb(4.0)), 12)?.0, Some(1));
        assert_eq!(threads_for(80, None, Some(&gb(6.0)), 12)?.0, Some(11));
        let (threads, why) = threads_for(150, None, Some(&gb(6.0)), 12)?;
        assert_eq!(threads, Some(1));
        assert!(why.contains("not even one thread"), "{why}");
        Ok(())
    }

    /// The files a group of control holds are read from its `memory.stat`.
    #[test]
    fn the_files_a_group_holds_are_counted_free() {
        let stat = "anon 9000\nfile 300\nkernel 22\nactive_file 100\ninactive_file 150\n\
                    file_mapped 9\nshmem 0\n";
        assert_eq!(file_cache(stat), 250);
        assert_eq!(file_cache(""), 0);
    }

    /// The memory of this machine and of this process's group of control is read.
    #[test]
    fn the_memory_available_is_read() {
        if std::path::Path::new("/proc/meminfo").exists() {
            let memory = memory_available().expect("read on Linux");
            assert!(memory.bytes > 0, "{memory:?}");
        }
    }

    #[test]
    fn result_lines_are_read_exactly() {
        assert_eq!(
            result_line("verification results:: 54 verified, 0 errors"),
            Some(Counts {
                verified: 54,
                errors: 0
            })
        );
        assert_eq!(
            result_line("verification results:: 63 verified, 10 errors"),
            Some(Counts {
                verified: 63,
                errors: 10
            })
        );
        assert_eq!(
            result_line("verification results:: 3 verified, 1 error"),
            Some(Counts {
                verified: 3,
                errors: 1
            })
        );
        assert_eq!(result_line("verification results:: 54 verified"), None);
        assert_eq!(result_line("note: 0 errors"), None);
    }

    #[test]
    fn every_requested_crate_with_no_error_passes_and_vstd_is_not_counted() {
        let tally = tally(&[
            "verification results:: 2159 verified, 0 errors".into(),
            artifact(VSTD),
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            "verification results:: 64 verified, 0 errors".into(),
            artifact(DESK),
            r#"{"reason":"build-finished","success":true}"#.into(),
        ]);
        assert_eq!(tally.finished, Some(true));
        assert_eq!(
            judge(&tally),
            [
                ("trustbelt-domain: 54 verified, 0 errors".to_string(), true),
                ("desk-domain: 64 verified, 0 errors".to_string(), true),
            ]
        );
    }

    #[test]
    fn a_dependencys_clean_line_does_not_stand_for_a_crate_that_printed_nothing() {
        // The frame was fresh and printed nothing; the only clean lines belong to vstd and the
        // desk.
        let tally = tally(&[
            "verification results:: 2159 verified, 0 errors".into(),
            artifact(VSTD),
            artifact(FRAME),
            "verification results:: 64 verified, 0 errors".into(),
            artifact(DESK),
        ]);
        let verdicts = judge(&tally);
        assert_eq!(
            verdicts[0],
            (
                "trustbelt-domain: FAILED: no result: it did not build, or Verus did not prove it"
                    .to_string(),
                false
            )
        );
        assert!(verdicts[1].1);
    }

    #[test]
    fn ten_errors_are_not_zero_errors() {
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            "verification results:: 54 verified, 10 errors".into(),
            artifact(DESK),
        ]);
        assert_eq!(
            judge(&tally)[1],
            (
                "desk-domain: FAILED: 54 verified, 10 errors".to_string(),
                false
            )
        );
    }

    fn error(id: &str) -> String {
        format!(
            r#"{{"reason":"compiler-message","package_id":"{id}","manifest_path":"/w/Cargo.toml","target":{{"kind":["lib"],"crate_types":["lib"],"name":"x","src_path":"/w/src/lib.rs","edition":"2024","doc":true,"doctest":true,"test":true}},"message":{{"rendered":"error: postcondition not satisfied","$message_type":"diagnostic","children":[],"code":null,"level":"error","message":"postcondition not satisfied","spans":[]}}}}"#
        )
    }

    #[test]
    fn a_failed_proof_is_counted_for_the_crate_that_reported_it() {
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            error(DESK),
            "verification results:: 63 verified, 1 errors".into(),
            r#"{"reason":"build-finished","success":false}"#.into(),
        ]);
        assert_eq!(
            judge(&tally),
            [
                ("trustbelt-domain: 54 verified, 0 errors".to_string(), true),
                (
                    "desk-domain: FAILED: 63 verified, 1 errors".to_string(),
                    false
                ),
            ]
        );
    }

    /// Cargo goes on past a crate whose proof fails: a crate after it that does not depend on it
    /// has its verdict, and one that does is said not tried, because of which.
    #[test]
    fn a_failed_proof_leaves_every_other_crate_its_verdict() {
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            error(DESK),
            "verification results:: 63 verified, 1 errors".into(),
            "verification results:: 40 verified, 0 errors".into(),
            artifact(DEPOT),
            r#"{"reason":"build-finished","success":false}"#.into(),
        ]);
        let frame = id(FRAME);
        let desk = id(DESK);
        let depot = id(DEPOT);
        let report = id("path+file:///w/report#desk-report@0.0.1");
        let verdicts = lines(
            &tally,
            &[
                ("desk-domain", &desk, vec![("trustbelt-domain", &frame)]),
                ("depot-domain", &depot, vec![("trustbelt-domain", &frame)]),
                (
                    "desk-report",
                    &report,
                    vec![("desk-domain", &desk), ("trustbelt-domain", &frame)],
                ),
            ],
        );
        assert_eq!(
            verdicts,
            [
                (
                    "desk-domain: FAILED: 63 verified, 1 errors".to_string(),
                    false
                ),
                ("depot-domain: 40 verified, 0 errors".to_string(), true),
                (
                    "desk-report: FAILED: not tried: it depends on `desk-domain`, which failed"
                        .to_string(),
                    false
                ),
            ]
        );
    }

    /// A crate declared proved that proves nothing is no proved crate.
    #[test]
    fn nothing_verified_is_a_failure() {
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            "verification results:: 0 verified, 0 errors".into(),
            artifact(DESK),
            r#"{"reason":"build-finished","success":true}"#.into(),
        ]);
        let verdicts = judge(&tally);
        assert!(verdicts[0].1);
        assert_eq!(
            verdicts[1],
            (
                "desk-domain: FAILED: 0 verified, 0 errors: a crate declared proved \
                 (`[package.metadata.verus] verify = true`) has nothing to prove; write its \
                 blocks inside `verus! { ... }`, or, if it is a plain crate, delete `verify = \
                 true`"
                    .to_string(),
                false
            )
        );
    }

    #[test]
    fn a_workspace_with_nothing_to_prove_is_told_so() {
        assert_eq!(
            nothing_to_prove(&[]),
            "no crate to prove: no crate of this workspace sets [package.metadata.verus] verify \
             = true, and a workspace of TrustBelt proves at least its domain"
        );
        assert_eq!(
            nothing_to_prove(&["trustbelt"]),
            "no crate to prove: none of trustbelt sets [package.metadata.verus] verify = true"
        );
    }

    #[test]
    fn a_crate_that_never_built_has_no_result() {
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            r#"{"reason":"build-finished","success":false}"#.into(),
        ]);
        assert_eq!(tally.finished, Some(false));
        assert!(!judge(&tally)[1].1);
    }

    fn fresh(id: &str) -> String {
        artifact(id).replace(r#""fresh":false"#, r#""fresh":true"#)
    }

    fn line(verified: u64) -> String {
        format!("verification results:: {verified} verified, 0 errors")
    }

    /// With several jobs, a line belongs to the crate built after it while no other line waits,
    /// and a crate found fresh takes none.
    #[test]
    fn with_several_jobs_a_line_waiting_alone_belongs_to_the_crate_built_after_it() {
        let tally = read(
            &[
                line(54),
                artifact(FRAME),
                fresh(DEPOT),
                line(64),
                artifact(DESK),
                r#"{"reason":"build-finished","success":true}"#.into(),
            ],
            false,
        );
        assert!(tally.unclear.is_empty() && tally.groups.is_empty() && !tally.lost);
        assert_eq!(
            judge(&tally),
            [
                ("trustbelt-domain: 54 verified, 0 errors".to_string(), true),
                ("desk-domain: 64 verified, 0 errors".to_string(), true),
            ]
        );
        assert!(!tally.rebuilt(&id(DEPOT)) && tally.rebuilt(&id(DESK)));
    }

    /// Two crates that end at once leave two lines waiting: the lines are theirs, but which is
    /// whose is not known, unless they are equal.
    #[test]
    fn two_crates_that_end_at_once_are_unclear_unless_their_lines_are_equal() {
        let tally = read(
            &[
                line(54),
                artifact(FRAME),
                line(64),
                line(40),
                artifact(DESK),
                artifact(DEPOT),
            ],
            false,
        );
        assert_eq!(tally.unclear, [id(DESK), id(DEPOT)].into());
        assert_eq!(
            tally.groups,
            [(
                vec![id(DESK), id(DEPOT)],
                vec![
                    Counts {
                        verified: 64,
                        errors: 0
                    },
                    Counts {
                        verified: 40,
                        errors: 0
                    }
                ]
            )]
        );
        let verdicts = tally.judge(&[
            ("trustbelt-domain", &id(FRAME), Vec::new()),
            ("desk-domain", &id(DESK), Vec::new()),
        ]);
        assert_eq!(verdicts, [Verdict::Proved(54), Verdict::Unclear]);

        let tally = read(
            &[line(64), line(64), artifact(DESK), artifact(DEPOT)],
            false,
        );
        assert!(tally.unclear.is_empty(), "{:?}", tally.unclear);
        assert_eq!(
            tally.results[&id(DEPOT)],
            [Counts {
                verified: 64,
                errors: 0
            }]
        );
    }

    /// A crate asked for that is built with no line waiting took no line of its own: another
    /// took it, or it printed none. No line of the run is then known to be whose, and every crate
    /// asked for and built is unclear; so too when a line is left at the end.
    #[test]
    fn a_line_lost_makes_every_crate_built_unclear() {
        let tally = read(
            &[
                line(54),
                artifact(FRAME),
                artifact(DESK),
                line(40),
                artifact(DEPOT),
            ],
            false,
        );
        assert!(tally.lost);
        assert_eq!(tally.unclear, [id(FRAME), id(DESK), id(DEPOT)].into());
        assert!(tally.groups.is_empty());

        let tally = read(&[line(54), artifact(FRAME), line(64)], false);
        assert!(tally.lost);
        assert_eq!(tally.unclear, [id(FRAME)].into());
        // One job at a time, a crate that printed nothing has no result, and nothing is unclear.
        let tally = read(&[line(54), artifact(FRAME), artifact(DESK)], true);
        assert!(!tally.lost && tally.unclear.is_empty());
        assert!(!judge(&tally)[1].1);
    }

    /// Many crates take many jobs, one large crate the threads; memory takes threads first, then
    /// jobs; a crate with no bounded context is estimated alike whatever its threads.
    #[test]
    fn the_jobs_and_threads_fit_the_crates_and_the_memory() -> Result<()> {
        let plenty = gb(64.0);
        let many = plan_for(&[Shape::Other; 7], 7, None, Some(&plenty), 12)?;
        assert_eq!((many.jobs, many.threads), (7, Some(2)), "{}", many.why);
        assert!(
            many.line()
                .contains("with 2 threads in each of 7 crates at once")
        );
        let one = plan_for(&[Shape::Context(150)], 1, None, Some(&plenty), 12)?;
        assert_eq!((one.jobs, one.threads), (1, Some(11)), "{}", one.why);
        // As many at once as the crates' dependencies allow, and no more.
        let chained = plan_for(&[Shape::Other; 7], 1, None, Some(&plenty), 12)?;
        assert_eq!((chained.jobs, chained.threads), (1, Some(11)));
        // Under 10 GB four contexts of 150 commands cannot be proved at once: one, with the
        // threads one alone is given.
        let tight = gb(10.0);
        let large = plan_for(&[Shape::Context(150); 4], 4, None, Some(&tight), 12)?;
        assert_eq!((large.jobs, large.threads), (1, Some(4)), "{}", large.why);
        // Four of 80: as many as fit, each with the most threads that fit beside the others.
        let middle = plan_for(&[Shape::Context(80); 4], 4, None, Some(&tight), 12)?;
        let (jobs, threads) = (middle.jobs, middle.threads.unwrap_or(0));
        assert!(jobs > 1 && needed_together(&[Shape::Context(80); 4], jobs, threads) <= 9.5);
        assert!(needed_together(&[Shape::Context(80); 4], jobs + 1, 1) > 9.5);
        // The threads set: the jobs follow the memory.
        let set = plan_for(&[Shape::Context(80); 4], 4, Some("8"), Some(&tight), 12)?;
        assert_eq!(set.threads, Some(8));
        assert!(needed_together(&[Shape::Context(80); 4], set.jobs, 8) <= 9.5);
        // Unknown memory: one job, Verus's own threads.
        let unknown = plan_for(&[Shape::Other; 7], 7, None, None, 12)?;
        assert_eq!((unknown.jobs, unknown.threads), (1, None));
        assert_eq!(
            memory_needed(Shape::Other, 1),
            memory_needed(Shape::Other, 11)
        );
        assert_eq!(Shape::of(0), Shape::Other);
        Ok(())
    }
}
