//! `trustbelt verify`: Verus with `--no-cheating` on the proved crates, from a clean state.
//!
//! Verus prints one result line for each crate it proves, `verification results:: N verified,
//! M errors`, as plain text among cargo's JSON messages and without the crate's name. Cargo runs
//! one job at a time (`--jobs 1`), so a result line belongs to the next crate cargo reports
//! built. A crate whose proof fails is never reported built: its line, which counts errors,
//! belongs to the crate whose errors came just before it. A line of a dependency such as `vstd`
//! is therefore not counted for a requested crate, and a requested crate that printed no line has
//! no result and fails. So does one that reports `0 verified`: a crate declared proved with
//! nothing to prove. Cargo goes on past a crate that fails (`--keep-going`), so every crate that
//! does not depend on it gets its verdict, and one that does is said not tried, because of which.

use anyhow::{Context, Result, bail};
use cargo_metadata::diagnostic::DiagnosticLevel;
use cargo_metadata::{Message, Package, PackageId};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufReader;
use std::process::Stdio;

use crate::check;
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

/// The result lines of a run, by the crate each belongs to, the crates that gave an error, and
/// whether cargo finished well.
#[derive(Debug, Default)]
pub struct Tally {
    pub results: BTreeMap<PackageId, Vec<Counts>>,
    pub failed: BTreeSet<PackageId>,
    pub finished: Option<bool>,
}

/// A crate to judge: its name, its package, and the crates of the workspace it depends on,
/// directly or through another, nearest first.
pub type Requested<'a> = (&'a str, &'a PackageId, Vec<(&'a str, &'a PackageId)>);

impl Tally {
    /// Reads the messages of a run, printing what is meant for a person as it goes.
    pub fn read(messages: impl IntoIterator<Item = Message>, echo: bool) -> Tally {
        let mut tally = Tally::default();
        let mut pending: Vec<Counts> = Vec::new();
        let mut speaking: Option<PackageId> = None;
        let mut erring: Option<PackageId> = None;
        for message in messages {
            match message {
                Message::TextLine(line) => match result_line(&line) {
                    // The line of a crate whose proof failed, which cargo never reports built.
                    Some(counts) if counts.errors > 0 && erring.is_some() => {
                        if let Some(id) = erring.take() {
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
                        tally.failed.insert(message.package_id.clone());
                        erring = Some(message.package_id.clone());
                    }
                    speaking = Some(message.package_id);
                }
                Message::CompilerArtifact(artifact) => {
                    let lines = std::mem::take(&mut pending);
                    tally
                        .results
                        .entry(artifact.package_id)
                        .or_default()
                        .extend(lines);
                }
                Message::BuildFinished(finished) => tally.finished = Some(finished.success),
                _ => {}
            }
        }
        if let Some(id) = speaking
            && !pending.is_empty()
        {
            tally.results.entry(id).or_default().extend(pending);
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

    /// One verdict for each requested crate: its counts, or why it failed.
    pub fn judge(&self, requested: &[Requested]) -> Vec<(String, bool)> {
        requested
            .iter()
            .map(
                |(name, id, upstream)| match self.results.get(*id).map(Vec::as_slice) {
                    None | Some([]) => match upstream.iter().find(|(_, up)| self.failed(up)) {
                        Some((failed, _)) => (
                            format!(
                                "{name}: FAILED: not tried: it depends on `{failed}`, which failed"
                            ),
                            false,
                        ),
                        None => (
                            format!(
                                "{name}: FAILED: no result: it did not build, or Verus did not \
                             prove it"
                            ),
                            false,
                        ),
                    },
                    Some(all) => {
                        let verified: u64 = all.iter().map(|c| c.verified).sum();
                        let errors: u64 = all.iter().map(|c| c.errors).sum();
                        let counts = format!("{verified} verified, {errors} errors");
                        match (verified, errors) {
                            (_, 1..) => (format!("{name}: FAILED: {counts}"), false),
                            (0, 0) => (
                                format!(
                                    "{name}: FAILED: {counts}: a crate declared proved \
                                 (`[package.metadata.verus] verify = true`) has nothing to \
                                 prove; write its blocks inside `verus! {{ ... }}`, or, if it is \
                                 a plain crate, delete `verify = true`"
                                ),
                                false,
                            ),
                            (1.., 0) => (format!("{name}: {counts}"), true),
                        }
                    }
                },
            )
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

/// The threads Verus proves a context with, by its size: over 80 commands 4, over 120 commands 2;
/// a smaller one with Verus's own number, one for each core. Verus prepares and keeps, for each
/// module it is proving at once, state that grows with the whole crate, so its memory grows with
/// its threads times the size of the context: measured on 26 November, a context of 120 commands
/// peaked at 6.8 GB with 4 threads and passed 8 GB with 11, one of 150 at 7.7 GB with 2 and past
/// 8 GB with 4 (`docs/domain.md`, "How large a context can be").
pub const THREADS_BY_SIZE: [(usize, usize); 2] = [(120, 2), (80, 4)];

/// The variable that sets the threads Verus proves with, whatever the size of the contexts.
pub const THREADS_VARIABLE: &str = "TRUSTBELT_VERIFY_THREADS";

/// The threads Verus proves with, where the tool chooses them, and why: `THREADS_VARIABLE` where
/// it holds a number above 0; else those of `THREADS_BY_SIZE` for the largest context; none
/// otherwise, and Verus takes one for each core.
pub fn threads_for(largest: usize, set: Option<&str>) -> Result<Option<(usize, String)>> {
    if let Some(set) = set {
        return match set.trim().parse::<usize>() {
            Ok(threads) if threads > 0 => {
                Ok(Some((threads, format!("{THREADS_VARIABLE} sets it"))))
            }
            _ => bail!("{THREADS_VARIABLE} is `{set}`: write a number of threads above 0"),
        };
    }
    Ok(THREADS_BY_SIZE
        .iter()
        .find(|(over, _)| largest > *over)
        .map(|(over, threads)| {
            (
                *threads,
                format!(
                    "the largest bounded context holds {largest} commands, over {over}, and each \
                     thread of Verus needs memory that grows with it; {THREADS_VARIABLE} sets \
                     another number"
                ),
            )
        }))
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
pub fn verify(workspace: &Workspace, packages: &[String], explain: bool) -> Result<bool> {
    let chosen = if packages.is_empty() {
        workspace.proved()
    } else {
        workspace.chosen(packages)?
    };
    let proved = proved_among(&chosen)?;
    workspace.refuse_unsafe_layout()?;
    workspace.refuse_other_macros()?;
    if !rules_hold(workspace, &proved)? {
        return Ok(false);
    }
    prove(workspace, packages, explain)
}

/// Runs Verus on the named crates, or on every proved crate of the workspace when none is named,
/// once the rules hold: `verify` runs them first, and `check` at its gate `rules`.
pub fn prove(workspace: &Workspace, packages: &[String], explain: bool) -> Result<bool> {
    let chosen = if packages.is_empty() {
        workspace.proved()
    } else {
        workspace.chosen(packages)?
    };
    let proved = proved_among(&chosen)?;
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
    record::check(&dir, pins.sha256(platform)?).with_context(|| {
        format!(
            "verify: refused: Verus {} is not what was installed",
            pins.release
        )
    })?;
    let tools = Tools::new(Some(dir), &pins.toolchain)?;
    let root = workspace.root();
    let selection: Vec<&str> = proved
        .iter()
        .flat_map(|p| ["-p", p.name.as_str()])
        .collect();
    println!(
        "verify: {}",
        proved
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>()
            .join(" ")
    );

    // cargo-verus proves nothing again when it thinks nothing changed, and then prints nothing.
    let mut clean = tools.cargo(root, &["clean"])?;
    clean.args(&selection).stderr(Stdio::null());
    run::succeed(clean, "cargo clean")?;

    // cargo-verus wants the packages before the options it passes to cargo untouched.
    let mut command = tools.cargo(root, &["verus", "verify", "--fwd-verus-args-to", "roots"])?;
    command.args(&selection).args([
        "--message-format=json",
        "--jobs",
        "1",
        "--keep-going",
        "--",
        "--no-cheating",
    ]);
    let mut largest = 0;
    for package in &proved {
        largest = largest.max(crate::document::commands_of(workspace, package)?);
    }
    let set = std::env::var(THREADS_VARIABLE).ok();
    if let Some((threads, why)) = threads_for(largest, set.as_deref())? {
        println!("verify: Verus proves with {threads} threads: {why}");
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
        ),
        None => Tally::default(),
    };
    let status = child.wait()?;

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
    let verdicts = tally.judge(&requested);
    for (line, _) in &verdicts {
        println!("verify: {line}");
    }
    let proven = verdicts.iter().filter(|(_, ok)| *ok).count();
    let whole = status.success() && tally.finished == Some(true);
    if proven == verdicts.len() && whole {
        println!("verify: {proven} of {proven} crates proved without error");
        Ok(true)
    } else {
        let build = if whole {
            String::new()
        } else {
            format!("; cargo verus ended with {status}")
        };
        println!(
            "verify: FAILED: {proven} of {} crates proved without error{build}",
            verdicts.len()
        );
        Ok(false)
    }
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

    fn tally(lines: &[String]) -> Tally {
        let text = lines.join("\n");
        Tally::read(
            Message::parse_stream(text.as_bytes()).map_while(Result::ok),
            false,
        )
    }

    fn judge(tally: &Tally) -> Vec<(String, bool)> {
        let frame = PackageId { repr: FRAME.into() };
        let desk = PackageId { repr: DESK.into() };
        tally.judge(&[
            ("trustbelt-domain", &frame, Vec::new()),
            ("desk-domain", &desk, vec![("trustbelt-domain", &frame)]),
        ])
    }

    /// A context of more than 80 commands is proved with 4 threads, of more than 120 with 2, a
    /// smaller one with Verus's own number, and `TRUSTBELT_VERIFY_THREADS` sets any number.
    #[test]
    fn a_large_context_is_proved_with_fewer_threads() -> Result<()> {
        assert_eq!(threads_for(80, None)?, None);
        let (threads, why) = threads_for(81, None)?.expect("a large context");
        assert_eq!(threads, 4);
        assert!(why.contains("holds 81 commands, over 80"), "{why}");
        assert_eq!(threads_for(120, None)?.map(|(t, _)| t), Some(4));
        assert_eq!(threads_for(150, None)?.map(|(t, _)| t), Some(2));
        assert_eq!(threads_for(500, Some("8"))?.map(|(t, _)| t), Some(8));
        assert!(threads_for(10, Some("0")).is_err());
        assert!(threads_for(10, Some("many")).is_err());
        Ok(())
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
        const DEPOT: &str = "path+file:///w/depot#depot-domain@0.0.1";
        let tally = tally(&[
            "verification results:: 54 verified, 0 errors".into(),
            artifact(FRAME),
            error(DESK),
            "verification results:: 63 verified, 1 errors".into(),
            "verification results:: 40 verified, 0 errors".into(),
            artifact(DEPOT),
            r#"{"reason":"build-finished","success":false}"#.into(),
        ]);
        let frame = PackageId { repr: FRAME.into() };
        let desk = PackageId { repr: DESK.into() };
        let depot = PackageId { repr: DEPOT.into() };
        let report = PackageId {
            repr: "path+file:///w/report#desk-report@0.0.1".into(),
        };
        let verdicts = tally.judge(&[
            ("desk-domain", &desk, vec![("trustbelt-domain", &frame)]),
            ("depot-domain", &depot, vec![("trustbelt-domain", &frame)]),
            (
                "desk-report",
                &report,
                vec![("desk-domain", &desk), ("trustbelt-domain", &frame)],
            ),
        ]);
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
}
