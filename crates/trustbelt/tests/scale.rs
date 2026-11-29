//! How the gates grow with the size of a bounded context. A generator writes a domain crate of
//! `10 × G` commands, the lender's shape repeated `G` times, into a scratch copy of the
//! repository, and `trustbelt check -p scale-domain` is run on it and timed gate by gate. What was
//! found is in `docs/domain.md`, "How large a context can be".
//!
//! Each group of ten commands is three aggregates, each with its part of the one bounded context
//! `Office`, in a module of its own:
//!
//! | Aggregate | States | Commands | Policies |
//! |---|---|---|---|
//! | `Case<g>`, a process | six, five with an invariant | `OpenCase<g>` (with a fact over every case), `CheckCase<g>` (a bounded loop, as the lender's KYC), `DecideCase<g>`, `WithdrawCase<g>` | `outside` mostly; an approval starts its task `now` |
//! | `Task<g>` | three | `StartTask<g>` (internal), `ProgressTask<g>`, `FinishTask<g>` | a finished task enters its record `now` |
//! | `Record<g>` | three | `EnterRecord<g>` (internal), `AmendRecord<g>`, `ArchiveRecord<g>` | `nothing` or `outside` |
//!
//! Two invariants across the aggregates of each group: only an approved case has a task, and a
//! record stands exactly where a task is finished (broken between the steps of a finish, as the
//! lender's receivable is). Six of the eight external commands are proved in one step, by the
//! block; the two that issue a command at once are proved by hand, both of the shape of the shop's payment. Nine
//! scenarios a group: one history from `initial` that walks every external command and every row
//! of `policies` that issues something. The generated crate is written without its imports,
//! which `trustbelt fmt` writes, as for an author.
//!
//! The tests need the pinned Verus from `trustbelt setup` and build a copy of the repository
//! from nothing, so they are ignored by the gate `test`; run the first two with
//!
//! ```sh
//! cargo test -p trustbelt --test scale a_generated -- --ignored --nocapture
//! TRUSTBELT_SCALE=10,20,30,100 cargo test -p trustbelt --test scale measure -- --exact --ignored --nocapture
//! ```
//!
//! The first takes about three minutes; the second, at these sizes, about thirty, and prints a row
//! of the table for each size.
//!
//! A third, `measure_tables`, grows a context by its tables alone: each table holds an aggregate
//! of its own with its own commands, in one file, `plain` (two states, one command) or `listed`
//! (three states, two commands, and a table that lists its keys), each shown by a scenario:
//!
//! ```sh
//! TRUSTBELT_TABLES=17,30,50,100 TRUSTBELT_SHAPE=listed cargo test -p trustbelt --test scale measure_tables -- --ignored --nocapture
//! ```
//!
//! With `TRUSTBELT_SCALE_COPY=<dir>`, each makes its copy there and keeps it, with its build, for
//! the next run. A fourth, `generate_only`, writes the crate of `TRUSTBELT_SCALE` commands (or of
//! `TRUSTBELT_TABLES` tables) into that copy and proves nothing, for a measurement that runs
//! `trustbelt verify -p scale-domain` or Verus by hand under a cap of memory, as the table of
//! `docs/domain.md` was measured:
//!
//! ```sh
//! TRUSTBELT_SCALE_COPY=<dir> TRUSTBELT_SCALE=150 cargo test -p trustbelt --test scale generate_only -- --exact --ignored
//! cd <dir> && systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 cargo run -p trustbelt -- verify -p scale-domain
//! ```
//!
//! A fifth, `generate_tied_only`, writes a tied domain in the grammar of several contexts, whose
//! ties cost what a real domain's would. Three of the groups above make a bounded context written
//! in parts, each context its own crate; the first group of each context after the first also
//! holds an inbox for each owner (`Inbox<g>` by `OwnerId`: staff open it, `CreateInbox<g>`, and
//! `Deliver<g>` hands it a note), so a context counts 30 or 32 commands. A hub, `Registry`, holds
//! the owners, whom staff register, suspend and take back, and opens its table and a question,
//! `spec_in_good_standing`. Each context is tied to the next and to the hub, the last to the hub
//! alone, and its tie states:
//!
//! - a fact of each `OpenCase<g>`, asking the hub's question (`facts: .. and tied`), and of the
//!   last group's also whether the owner's inbox in the next context stands open, read by key;
//! - a policy: the record entered in its last group hands its note `now` to the owner's inbox in
//!   the next context, an entry that context opens `where` that inbox stands open, which only the
//!   invariants across justify;
//! - invariants across that read the far side by key: the owner of each case and task of its last
//!   group has that inbox open, and the owner of each case of each group is registered with the
//!   hub, which `SuspendOwner` must be shown to keep.
//!
//! All are joined, the hub last, with one theorem of the whole, written by hand: the owner of a
//! task running in the first context has their inbox in the second open. `TRUSTBELT_TIED`
//! contexts, 9 for 289 commands, 32 for 1,025:
//!
//! ```sh
//! TRUSTBELT_SCALE_COPY=<dir> TRUSTBELT_TIED=32 cargo test -p trustbelt --test scale generate_tied_only -- --exact --ignored
//! cd <dir> && rm -rf target/trustbelt/proved && systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 trustbelt verify -p tied-values -p hub -p part-01 .. -p whole
//! ```
//!
//! Measured so on 29 November, on 12 cores shared with another run of Verus, the tool built in the
//! dev profile, from no record (the frame proved too) with the build kept, and from nothing (no
//! build either); the memory is the scope's anonymous memory at its peak (its `memory.peak`, which
//! counts the files cached, stood at 8.7 GB for 289 commands and at the limit for 1,025), and
//! nothing was killed:
//!
//! | commands | contexts | crates, the frame among them | from no record | from nothing | memory | jobs × threads | verified |
//! |---|---|---|---|---|---|---|---|
//! | 289 | 9 and the hub | 22 | 125 s | 150 s | 8.2 GB | 5 × 3 | 1,290 and 1,365 a context, 74 to 76 a tie (51 the last), 25 the whole |
//! | 1,025 | 32 and the hub | 68 | 502 s | 488 s | 8.3 GB | 5 × 3 | the same; the whole 25 |
//!
//! Of the 502 s the rules take 36, the contexts and ties 346, and the joined crate 113, alone at
//! the end; it takes 12 s at 289 commands. A line changed in one context proves that context, its
//! two ties and the whole again: 49 s at 289 commands, 182 s at 1,025; with nothing changed
//! `verify` takes 11 s and 40 s, its rules.
//!
//! Before the ties cost what a real domain's would (each context's first group a tally of notes
//! entered `where true`, an invariant across of one tally, no question, no theorem), the same
//! runs from no record measured:
//!
//! | commands | contexts | crates | wall | memory | jobs × threads | verified |
//! |---|---|---|---|---|---|---|
//! | 299 | 9 and the hub | 22 | 115 to 132 s | 8.4 GB | 5 × 3 | 1,370 and 1,411 a context, 68 to 71 a tie, 24 the whole |
//! | 1,025 | 31 and the hub | 66 | 465 s | 8.5 GB | 5 × 3 | the same; the whole 24 |
//!
//! The tests read the repository this crate is developed in, so they are left out of the
//! published package.

use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// What a run of the tool printed, each line with the time since the start at which it came.
type Printed = Vec<(Duration, String)>;

/// Where the generated crate stands in the copy, and its name.
const CRATE: &str = "scale/domain";
const PACKAGE: &str = "scale-domain";

/// The commands of one group.
const PER_GROUP: usize = 10;

/// Where the tests work: a copy of the repository with the generated crate a member of its
/// workspace. Under the target directory, since the copy builds the workspace, and removed after;
/// or, where `TRUSTBELT_SCALE_COPY` names a directory, there, kept with its build for the next run
/// (made there when it does not hold a copy yet).
enum Copy {
    Scratch(tempfile::TempDir),
    Kept(PathBuf),
}

impl Copy {
    fn path(&self) -> &Path {
        match self {
            Copy::Scratch(dir) => dir.path(),
            Copy::Kept(dir) => dir,
        }
    }
}

fn scratch_copy() -> Result<Copy> {
    if let Some(dir) = std::env::var_os("TRUSTBELT_SCALE_COPY") {
        let dir = PathBuf::from(dir);
        if !dir.join(CRATE).exists() {
            std::fs::create_dir_all(&dir)?;
            copy_into(&dir)?;
            std::fs::create_dir_all(dir.join(CRATE))?;
        }
        return Ok(Copy::Kept(dir));
    }
    let to = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR"))?;
    copy_into(to.path())?;
    Ok(Copy::Scratch(to))
}

/// The repository, copied into `to`, with the generated crate a member of its workspace.
fn copy_into(to: &Path) -> Result<()> {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let skipped = ["target", ".git", ".verus"];
    let walk = walkdir::WalkDir::new(&from)
        .into_iter()
        .filter_entry(|e| !skipped.iter().any(|s| e.file_name() == *s));
    for entry in walk {
        let entry = entry?;
        let target = to.join(entry.path().strip_prefix(&from)?);
        if entry.file_type().is_dir() {
            std::fs::create_dir_all(&target)?;
        } else if entry.file_type().is_file() {
            std::fs::copy(entry.path(), &target)?;
        }
    }
    let manifest = to.join("Cargo.toml");
    let text = std::fs::read_to_string(&manifest)?;
    let members = "members = [";
    let added = text.replacen(members, &format!("{members}\"{CRATE}\", "), 1);
    if added == text {
        return Err("the root manifest has no `members = [`".into());
    }
    std::fs::write(&manifest, added)?;
    Ok(())
}

/// The generated crate of `groups` groups, written into `dir` (the crate's directory), replacing
/// whatever stood there.
fn generate(dir: &Path, groups: usize) -> Result<()> {
    if dir.exists() {
        std::fs::remove_dir_all(dir)?;
    }
    let src = dir.join("src");
    std::fs::create_dir_all(&src)?;
    std::fs::write(dir.join("Cargo.toml"), MANIFEST)?;
    std::fs::write(src.join("values.rs"), VALUES)?;

    let mut lib = String::from(
        "//! A generated domain: an office whose cases are opened, checked, decided and worked \
         on, in\n//! groups of ten commands, each group the lender's shape again. Written by \
         `crates/trustbelt/tests/scale.rs`\n//! to measure how the gates grow; never edited by \
         hand.\n\npub mod context;\n",
    );
    let mut tables = String::new();
    let mut parts = String::new();
    for g in 1..=groups {
        lib.push_str(&format!("pub mod group{g};\n"));
        tables.push_str(&format!(
            "        cases{g}:   Case{g} by CaseId,\n        tasks{g}:   Task{g} by CaseId,\n        \
             records{g}: Record{g} by CaseId,\n"
        ));
        parts.push_str(&format!(
            "        crate::group{g}::case::cases{g},\n        crate::group{g}::task::tasks{g},\n        \
             crate::group{g}::record::records{g},\n"
        ));
        let group = src.join(format!("group{g}"));
        // Each proof by hand reads the arms of its own chain alone, as `docs/proofs.md` tells an
        // author to; with `TRUSTBELT_SCALE_EVERY_ARM` set, it reads every arm of `step`, to
        // measure what that costs.
        let hidden_step = if std::env::var_os("TRUSTBELT_SCALE_EVERY_ARM").is_some() {
            ""
        } else {
            "    hide(<Office as BoundedContext>::step);\n    broadcast use group_context;\n"
        };
        std::fs::create_dir_all(&group)?;
        // The templates write `verus_by_hand!` for `verus!`, so that verusfmt, which reads
        // every `verus!` in a file, string or not, leaves this file's text alone.
        let at = |template: &str| {
            template
                .replace('@', &g.to_string())
                .replace("verus_by_hand!", "verus!")
                .replace("HIDDEN_STEP\n", hidden_step)
        };
        std::fs::write(group.join("mod.rs"), at(GROUP))?;
        std::fs::write(group.join("case.rs"), at(CASE))?;
        std::fs::write(group.join("task.rs"), at(TASK))?;
        std::fs::write(group.join("record.rs"), at(RECORD))?;
        std::fs::write(group.join("scenarios.rs"), at(SCENARIOS))?;
    }
    lib.push_str("pub mod values;\n");
    std::fs::write(src.join("lib.rs"), lib)?;
    let context = CONTEXT
        .replace("TABLES\n", &tables)
        .replace("PARTS\n", &parts);
    std::fs::write(src.join("context.rs"), context)?;
    Ok(())
}

/// The tool in `dir` with these arguments: its exit code and what it printed, each line with the
/// time since the start at which it came.
fn trustbelt(dir: &Path, args: &[&str]) -> Result<(Option<i32>, Printed)> {
    let start = Instant::now();
    let mut child = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(dir)
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?;
    let mut lines = Vec::new();
    if let Some(stdout) = child.stdout.take() {
        for line in BufReader::new(stdout).lines() {
            let line = line?;
            // What `expand` prints is counted, not read.
            if args.first() != Some(&"expand") {
                println!("{line}");
            }
            lines.push((start.elapsed(), line));
        }
    }
    Ok((child.wait()?.code(), lines))
}

/// What a passing `trustbelt check` printed, or an error with all of it.
fn passed(what: &str, (code, lines): (Option<i32>, Printed)) -> Result<Printed> {
    if code == Some(0) {
        Ok(lines)
    } else {
        let printed: Vec<&str> = lines.iter().map(|(_, line)| line.as_str()).collect();
        Err(format!("{what} failed ({code:?}):\n{}", printed.join("\n")).into())
    }
}

/// Writes the crate of `groups` groups into the copy, its imports and its document, as an author
/// does, and runs `trustbelt check -p scale-domain`: what it printed, with the times, and whether
/// every gate passed. A check that fails before its last gate, `verify`, is an error: the crate
/// the generator writes is then wrong, not too large.
fn check(copy: &Path, groups: usize) -> Result<(Printed, bool)> {
    generate(&copy.join(CRATE), groups)?;
    forget(copy)?;
    passed("trustbelt fmt", trustbelt(copy, &["fmt"])?)?;
    passed(
        "trustbelt document --write",
        trustbelt(copy, &["document", "-p", PACKAGE, "--write"])?,
    )?;
    let (code, lines) = trustbelt(copy, &["check", "-p", PACKAGE])?;
    let said = |what: &str| lines.iter().any(|(_, line)| line.starts_with(what));
    if code == Some(0) && said("check: all 6 gates passed") {
        Ok((lines, true))
    } else if said("check: FAILED at verify") {
        Ok((lines, false))
    } else {
        passed("trustbelt check", (code, lines)).map(|lines| (lines, false))
    }
}

/// Removes the record of the generated crate's proof, so that the run measured proves it, and it
/// alone: the frame below it stands as proved before.
fn forget(copy: &Path) -> Result<()> {
    let record = copy
        .join("target/trustbelt/proved")
        .join(format!("{PACKAGE}.json"));
    match std::fs::remove_file(record) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error.into()),
        _ => Ok(()),
    }
}

/// A generated context of thirty commands passes every gate, Verus included: three groups, over
/// the twenty at which Verus's resource limit stood before each proof read its own command alone.
#[test]
#[ignore = "builds a copy of the repository and runs Verus: minutes"]
fn a_generated_context_of_thirty_commands_passes_check() -> Result<()> {
    let copy = scratch_copy()?;
    let (_, passed) = check(copy.path(), 3)?;
    assert!(
        passed,
        "Verus did not prove the generated context of thirty commands"
    );
    Ok(())
}

/// For each size `TRUSTBELT_SCALE` names in commands (`10,30,100`, multiples of ten), what
/// "How large a context can be" records: lines of source and of the expansion, the verified
/// count, the time of each gate of `check` and of `verify` alone, the peak memory of `verify`,
/// and the size of the document. The copy is built once, with the smallest size, before any is
/// measured, so that no row counts the build of what the crate depends on.
#[test]
#[ignore = "builds a copy of the repository and runs Verus on large contexts: an hour or more"]
fn measure() -> Result<()> {
    let sizes: Vec<usize> = std::env::var("TRUSTBELT_SCALE")
        .unwrap_or_else(|_| "10".to_string())
        .split(',')
        .map(|size| size.trim().parse::<usize>())
        .collect::<std::result::Result<_, _>>()?;
    if sizes.iter().any(|size| *size == 0 || size % PER_GROUP != 0) {
        return Err(format!("TRUSTBELT_SCALE takes multiples of {PER_GROUP}").into());
    }
    let copy = scratch_copy()?;
    let dir = copy.path();
    let (_, warm) = check(dir, 1)?;
    if !warm {
        return Err("Verus did not prove the generated context of ten commands".into());
    }
    let mut rows = Vec::new();
    for size in sizes {
        let groups = size / PER_GROUP;
        let (lines, _) = check(dir, groups)?;
        let gates = gate_times(&lines)?;
        let verified = lines
            .iter()
            .find_map(|(_, line)| line.strip_prefix(&format!("verify: {PACKAGE}: ")))
            .ok_or("check printed no verified count")?
            .to_string();
        let source = lines_of(&dir.join(CRATE).join("src"), "rs")?;
        let expanded = passed(
            "trustbelt expand",
            trustbelt(dir, &["expand", "-p", PACKAGE])?,
        )?;
        let document = lines_of(&dir.join(CRATE), "md")?;
        let largest = largest_diagram(&dir.join(CRATE))?;
        let (verify, memory) = verify_alone(dir)?;
        let failed = if verified.starts_with("FAILED") {
            format!(" ({})", failed_functions(dir)?.join(", "))
        } else {
            String::new()
        };
        let row = format!(
            "| {size} | {} | {} | {verified}{failed} | {} | {} | {} | {} MB | {} lines, {} kB; largest diagram {} characters |",
            source.0,
            expanded.len(),
            gates
                .iter()
                .map(|(name, time)| format!("{name} {}", seconds(*time)))
                .collect::<Vec<_>>()
                .join(", "),
            seconds(gates.iter().map(|(_, time)| *time).sum()),
            seconds(verify),
            memory / 1024,
            document.0,
            document.1 / 1024,
            largest,
        );
        println!("scale: {row}");
        rows.push(row);
    }
    println!(
        "scale: | commands | source lines | expansion lines | verified | gates | check | verify \
         alone | verify peak memory | document |"
    );
    for row in rows {
        println!("scale: {row}");
    }
    Ok(())
}

/// Writes the crate of `TRUSTBELT_SCALE` commands (one size, a multiple of ten), or, where
/// `TRUSTBELT_TABLES` names a number, of so many tables in the shape `TRUSTBELT_SHAPE` names, into
/// the copy that `TRUSTBELT_SCALE_COPY` names, with its imports and its document, and proves
/// nothing: for running Verus on it by hand, with its own options, when a measurement needs more
/// than `measure` prints.
#[test]
#[ignore = "writes a generated crate into a kept copy of the repository"]
fn generate_only() -> Result<()> {
    if std::env::var_os("TRUSTBELT_SCALE_COPY").is_none() {
        return Err("TRUSTBELT_SCALE_COPY names the copy to write into".into());
    }
    let copy = scratch_copy()?;
    let dir = copy.path();
    if let Ok(tables) = std::env::var("TRUSTBELT_TABLES") {
        let shape = match std::env::var("TRUSTBELT_SHAPE").as_deref() {
            Ok("plain") | Err(_) => Shape::Plain,
            Ok("listed") => Shape::Listed,
            Ok(other) => {
                return Err(
                    format!("TRUSTBELT_SHAPE is `plain` or `listed`, not `{other}`").into(),
                );
            }
        };
        generate_tables(&dir.join(CRATE), tables.trim().parse()?, shape)?;
    } else {
        let size: usize = std::env::var("TRUSTBELT_SCALE")?.trim().parse()?;
        if size == 0 || !size.is_multiple_of(PER_GROUP) {
            return Err(format!("TRUSTBELT_SCALE takes a multiple of {PER_GROUP}").into());
        }
        generate(&dir.join(CRATE), size / PER_GROUP)?;
    }
    passed("trustbelt fmt", trustbelt(dir, &["fmt"])?)?;
    passed(
        "trustbelt document --write",
        trustbelt(dir, &["document", "-p", PACKAGE, "--write"])?,
    )?;
    Ok(())
}

/// The shape of each table of a context generated by number of tables.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    /// An aggregate of two states, created by one command and changed by none.
    Plain,
    /// An aggregate of three states, created by one command and changed by another, in a table
    /// that lists its keys (`listed in`).
    Listed,
}

/// The crate of a context of `tables` tables, each in `shape` and on commands of its own, in
/// one file, written into `dir` (the crate's directory), replacing whatever stood there. A
/// scenario shows each external command; nothing issues a command at once (a placed item is
/// told outside, since a context that asks nothing of the outside does not build yet), so that what is
/// measured is how a context grows by its tables alone.
fn generate_tables(dir: &Path, tables: usize, shape: Shape) -> Result<()> {
    if dir.exists() {
        std::fs::remove_dir_all(dir)?;
    }
    let src = dir.join("src");
    std::fs::create_dir_all(&src)?;
    std::fs::write(dir.join("Cargo.toml"), MANIFEST)?;
    let mut lib = String::from(
        "//! A generated domain: a store of many kinds of item, each kind in a table of its \
         own. Written by\n//! `crates/trustbelt/tests/scale.rs` to measure how the gates grow \
         with the tables; never edited by\n//! hand.\n\n\
         use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};\n\n",
    );
    lib.push_str(TABLES_VALUES);
    let mut head = String::new();
    let mut commands = String::new();
    let mut waiting = String::new();
    let mut policies = String::new();
    for t in 1..=tables {
        let at = |template: &str| template.replace('@', &t.to_string());
        match shape {
            Shape::Plain => {
                lib.push_str(&at(PLAIN_ITEM));
                head.push_str(&at("        items@: Item@ by ItemId,\n"));
                commands.push_str(&at(
                    "        external Place@(id) creates items@, sent by Keeper, facts: none, shown by placing_@;\n",
                ));
                policies.push_str(&at(
                    "        Item@(id) {\n            Place@::Placed => outside Tell(id);\n        }\n",
                ));
            }
            Shape::Listed => {
                lib.push_str(&at(LISTED_ITEM));
                head.push_str(&at("        items@: Item@ by ItemId, listed in placed@,\n"));
                commands.push_str(&at(
                    "        external Place@(id) creates items@, sent by Keeper, facts: none, shown by placing_@;\n        \
                     external Ship@(id) on items@, sent by Keeper, facts: none, shown by shipping_@;\n",
                ));
                waiting.push_str(&at(
                    "        Item@(id) {\n            Placed => nothing;\n        }\n",
                ));
                policies.push_str(&at(
                    "        Item@(id) {\n            Place@::Placed => outside Tell(id);\n            Ship@::Shipped => nothing;\n        }\n",
                ));
            }
        }
    }
    let waiting = if waiting.is_empty() {
        "    waiting: none,\n".to_string()
    } else {
        format!("    waiting {{\n{waiting}    }}\n")
    };
    lib.push_str(&format!(
        "bounded_context! {{\n    /// The store: every item of every kind, by its number.\n    Store {{\n{head}    }}\n\n    \
         actors {{\n        /// Whoever keeps the store.\n        Keeper,\n    }}\n\n    \
         commands {{\n{commands}    }}\n\n    \
         requests {{\n        /// Say that an item is placed.\n        Tell(ItemId), answered by nothing;\n    }}\n\n{waiting}\n    \
         policies {{\n{policies}    }}\n\n    invariants: none,\n}}\n"
    ));
    for t in 1..=tables {
        let at = |template: &str| template.replace('@', &t.to_string());
        lib.push_str(&at(match shape {
            Shape::Plain => PLAIN_SCENARIOS,
            Shape::Listed => LISTED_SCENARIOS,
        }));
    }
    std::fs::write(src.join("lib.rs"), lib)?;
    Ok(())
}

/// For each number of tables `TRUSTBELT_TABLES` names (`17,30,50,100`), in the shape
/// `TRUSTBELT_SHAPE` names (`plain`, the default, or `listed`): the verified count, the time of
/// `verify` alone and its peak memory, and the functions Verus did not prove.
#[test]
#[ignore = "builds a copy of the repository and runs Verus on large contexts: minutes to an hour"]
fn measure_tables() -> Result<()> {
    let sizes: Vec<usize> = std::env::var("TRUSTBELT_TABLES")
        .unwrap_or_else(|_| "17".to_string())
        .split(',')
        .map(|size| size.trim().parse::<usize>())
        .collect::<std::result::Result<_, _>>()?;
    let shape = match std::env::var("TRUSTBELT_SHAPE").as_deref() {
        Ok("plain") | Err(_) => Shape::Plain,
        Ok("listed") => Shape::Listed,
        Ok(other) => {
            return Err(format!("TRUSTBELT_SHAPE is `plain` or `listed`, not `{other}`").into());
        }
    };
    let copy = scratch_copy()?;
    let dir = copy.path();
    let mut rows = Vec::new();
    for size in sizes {
        generate_tables(&dir.join(CRATE), size, shape)?;
        forget(dir)?;
        passed("trustbelt fmt", trustbelt(dir, &["fmt"])?)?;
        passed(
            "trustbelt document --write",
            trustbelt(dir, &["document", "-p", PACKAGE, "--write"])?,
        )?;
        let (code, lines) = trustbelt(dir, &["check", "-p", PACKAGE])?;
        let verified = lines
            .iter()
            .find_map(|(_, line)| line.strip_prefix(&format!("verify: {PACKAGE}: ")))
            .map(str::to_string);
        let Some(verified) = verified else {
            passed("trustbelt check", (code, lines))?;
            return Err("check printed no verified count".into());
        };
        let (verify, memory) = verify_alone(dir)?;
        let failed = if verified.starts_with("FAILED") {
            format!(" ({})", failed_functions(dir)?.join(", "))
        } else {
            String::new()
        };
        let row = format!(
            "| {size} | {shape:?} | {verified}{failed} | {} | {} MB |",
            seconds(verify),
            memory / 1024,
        );
        println!("scale: {row}");
        rows.push(row);
    }
    println!("scale: | tables | shape | verified | verify alone | verify peak memory |");
    for row in rows {
        println!("scale: {row}");
    }
    Ok(())
}

const TABLES_VALUES: &str = r#"value_objects! {
    /// The number of an item.
    ItemId(u64);

    /// How many of an item.
    Quantity(u16) {
        const NONE = 0;
        fn at_least_one(self) -> bool { self >= 1 }
    }
}

"#;

const PLAIN_ITEM: &str = r#"aggregate! {
    /// An item of kind @: placed once, with how many of it.
    Item@ {
        /// Not placed yet: the item before its first event.
        NotPlaced,
        /// Placed, with at least one of it. Nothing more happens to it.
        Placed { quantity: Quantity }
            invariant quantity.at_least_one()
            refuses { quantity: Quantity::NONE },
    }
    handles: Place@,
    initial: NotPlaced,
    terminal: Placed,
    steps left {
        NotPlaced => 1,
    }
    may become {
        NotPlaced => itself | Placed,
    }
}

command! {
    /// Place an item of kind @, with how many of it.
    Place@ { quantity: Quantity } creates Item@;

    events {
        /// The item is placed.
        Placed { quantity: Quantity }: NotPlaced => Placed { quantity },
    }
    errors {
        /// An item is placed with at least one of it.
        NoQuantity,
    }

    decide {
        NotPlaced =>
            if command.quantity.at_least_one() { Placed { quantity: command.quantity } }
            else { reject NoQuantity },
    }

    examples {
        Placed:            given NotPlaced, when Place@ { quantity: Quantity(1) };
        reject NoQuantity: given NotPlaced, when Place@ { quantity: Quantity::NONE };
    }
}

"#;

const LISTED_ITEM: &str = r#"aggregate! {
    /// An item of kind @: placed once, with how many of it, then shipped.
    Item@ {
        /// Not placed yet: the item before its first event.
        NotPlaced,
        /// Placed, with at least one of it, and waiting to be shipped.
        Placed { quantity: Quantity }
            invariant quantity.at_least_one()
            refuses { quantity: Quantity::NONE },
        /// Shipped. Nothing more happens to it.
        Shipped,
    }
    handles: Place@, Ship@,
    initial: NotPlaced,
    terminal: Shipped,
    steps left {
        NotPlaced => 2,
        Placed => 1,
    }
    may become {
        NotPlaced => itself | Placed | Shipped,
        Placed => itself | Shipped,
    }
}

command! {
    /// Place an item of kind @, with how many of it.
    Place@ { quantity: Quantity } creates Item@;

    events {
        /// The item is placed.
        Placed { quantity: Quantity }: NotPlaced => Placed { quantity },
    }
    errors {
        /// An item is placed with at least one of it.
        NoQuantity,
    }

    decide {
        NotPlaced =>
            if command.quantity.at_least_one() { Placed { quantity: command.quantity } }
            else { reject NoQuantity },
    }

    examples {
        Placed:            given NotPlaced, when Place@ { quantity: Quantity(1) };
        reject NoQuantity: given NotPlaced, when Place@ { quantity: Quantity::NONE };
    }
}

command! {
    /// Ship a placed item of kind @.
    Ship@ changes Item@;

    events {
        /// The item is shipped.
        Shipped: Placed => Shipped,
    }
    errors: none,

    decide {
        Placed => Shipped,
        Shipped => nothing,
    }

    examples {
        Shipped: given Placed { quantity: Quantity(1) }, when Ship@;
    }
}

"#;

const PLAIN_SCENARIOS: &str = r#"
scenario! {
    /// The keeper places an item of kind @.
    placing_@ {
        given:   initial,
        when:    Keeper sends Place@(ItemId(1)) { quantity: Quantity(1) },
        then:    Store { items@: { ItemId(1) => Item@::Placed { quantity: Quantity(1) } } },
        events:  [Item@(ItemId(1)): Place@::Placed { quantity: Quantity(1) }],
        outside: [Tell(ItemId(1))],
        reply:   Done,
    }
}
"#;

const LISTED_SCENARIOS: &str = r#"
scenario! {
    /// The keeper places an item of kind @.
    placing_@ {
        given:   initial,
        when:    Keeper sends Place@(ItemId(1)) { quantity: Quantity(1) },
        then:    Store { items@: { ItemId(1) => Item@::Placed { quantity: Quantity(1) } }, placed@: [ItemId(1)] },
        events:  [Item@(ItemId(1)): Place@::Placed { quantity: Quantity(1) }],
        outside: [Tell(ItemId(1))],
        reply:   Done,
    }
}

scenario! {
    /// The keeper ships the item of kind @ they placed.
    shipping_@ {
        given:   after placing_@,
        when:    Keeper sends Ship@(ItemId(1)),
        then:    Store { items@: { ItemId(1) => Item@::Shipped } },
        events:  [Item@(ItemId(1)): Ship@::Shipped],
        outside: [],
        reply:   Done,
    }
}
"#;

/// The time each gate of a check took, from the line that starts it to the line that starts the
/// next, or to the end.
fn gate_times(lines: &[(Duration, String)]) -> Result<Vec<(String, Duration)>> {
    let mut starts: Vec<(String, Duration)> = Vec::new();
    for (at, line) in lines {
        if let Some(rest) = line.strip_prefix("check: [")
            && let Some((_, rest)) = rest.split_once("] ")
            && let Some((name, _)) = rest.split_once(':')
        {
            starts.push((name.to_string(), *at));
        }
    }
    let end = lines.last().ok_or("check printed nothing")?.0;
    let mut times = Vec::new();
    for (index, (name, start)) in starts.iter().enumerate() {
        let next = starts.get(index + 1).map_or(end, |(_, at)| *at);
        times.push((name.clone(), next - *start));
    }
    if times.len() != 6 {
        return Err(format!("check printed {} gates, not six", times.len()).into());
    }
    Ok(times)
}

/// `trustbelt verify -p scale-domain` under `/usr/bin/time -v`, passing or not: its wall time,
/// and the peak memory of the largest process it waited for, Verus or Z3, in kB.
fn verify_alone(dir: &Path) -> Result<(Duration, u64)> {
    forget(dir)?;
    let start = Instant::now();
    let output = Command::new("/usr/bin/time")
        .current_dir(dir)
        .arg("-v")
        .arg(env!("CARGO_BIN_EXE_trustbelt"))
        .args(["verify", "-p", PACKAGE])
        .output()?;
    let elapsed = start.elapsed();
    let printed = String::from_utf8_lossy(&output.stderr);
    let memory = printed
        .lines()
        .find_map(|line| {
            line.trim()
                .strip_prefix("Maximum resident set size (kbytes): ")
        })
        .ok_or_else(|| format!("/usr/bin/time printed no peak memory:\n{printed}"))?
        .parse()?;
    Ok((elapsed, memory))
}

/// The functions Verus did not prove, by its own report, each by its last name, those of the
/// groups once with how many (`--output-json`): `cargo verus` run as
/// `trustbelt verify` runs it, from the pinned Verus that `trustbelt setup` installed.
fn failed_functions(dir: &Path) -> Result<Vec<String>> {
    let manifest = std::fs::read_to_string(dir.join("Cargo.toml"))?;
    let pin = |key: &str| {
        manifest
            .lines()
            .find_map(|line| line.trim().strip_prefix(&format!("{key} = \"")))
            .and_then(|rest| rest.strip_suffix('"'))
            .map(str::to_string)
            .ok_or_else(|| format!("the root manifest pins no `{key}`"))
    };
    let (release, toolchain) = (pin("release")?, pin("toolchain")?);
    let home = std::env::var_os("TRUSTBELT_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::home_dir().map(|home| home.join(".trustbelt")))
        .ok_or("no home directory")?;
    let verus = std::fs::read_dir(home.join("verus").join(release))?
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .find(|path| path.is_dir())
        .ok_or("Verus is not installed: run `trustbelt setup`")?;
    let path = std::env::join_paths(std::iter::once(verus).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))?;
    let cargo = |args: &[&str]| {
        let mut command = Command::new("cargo");
        command
            .current_dir(dir)
            .env("PATH", &path)
            .env("RUSTUP_TOOLCHAIN", &toolchain)
            .args(args)
            .stderr(Stdio::null());
        command
    };
    cargo(&["clean", "-p", PACKAGE]).status()?;
    let output = cargo(&[
        "verus",
        "verify",
        "-p",
        PACKAGE,
        "--fwd-verus-args-to",
        "roots",
        "--",
        "--no-cheating",
        "--time-expanded",
        "--output-json",
    ])
    .output()?;
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    // Each name with the number of its group written `<g>`, and how many groups failed it.
    let mut failed: Vec<(String, usize)> = Vec::new();
    for module in report["times-ms"]["smt"]["smt-run-module-times"]
        .as_array()
        .ok_or("Verus reported no times of its modules")?
    {
        for function in module["function-breakdown"]
            .as_array()
            .into_iter()
            .flatten()
        {
            if function["success"] == serde_json::Value::Bool(false) {
                let name = function["function"].as_str().unwrap_or("?");
                let name = name.rsplit("::").next().unwrap_or(name);
                let mut general = String::new();
                for c in name.chars() {
                    if !c.is_ascii_digit() {
                        general.push(c);
                    } else if !general.ends_with("<g>") {
                        general.push_str("<g>");
                    }
                }
                match failed.iter_mut().find(|(seen, _)| *seen == general) {
                    Some((_, count)) => *count += 1,
                    None => failed.push((general, 1)),
                }
            }
        }
    }
    failed.sort();
    Ok(failed
        .into_iter()
        .map(|(name, count)| match count {
            1 => format!("`{name}`"),
            _ => format!("`{name}` ×{count}"),
        })
        .collect())
}

/// The lines and the bytes of every file under `dir` with this extension.
fn lines_of(dir: &Path, extension: &str) -> Result<(usize, usize)> {
    let mut lines = 0;
    let mut bytes = 0;
    for entry in walkdir::WalkDir::new(dir) {
        let entry = entry?;
        if entry.path().extension().is_some_and(|e| e == extension) {
            let text = std::fs::read_to_string(entry.path())?;
            lines += text.lines().count();
            bytes += text.len();
        }
    }
    Ok((lines, bytes))
}

/// The characters of the largest Mermaid diagram of the document under `dir`. Mermaid refuses to
/// draw one of more than 50,000 by default (`maxTextSize`).
fn largest_diagram(dir: &Path) -> Result<usize> {
    let mut largest = 0;
    for entry in walkdir::WalkDir::new(dir) {
        let entry = entry?;
        if entry.path().extension().is_none_or(|e| e != "md") {
            continue;
        }
        let text = std::fs::read_to_string(entry.path())?;
        let mut inside: Option<usize> = None;
        for line in text.lines() {
            match inside {
                None if line.starts_with("```mermaid") => inside = Some(0),
                Some(size) if line.starts_with("```") => {
                    largest = largest.max(size);
                    inside = None;
                }
                Some(size) => inside = Some(size + line.chars().count() + 1),
                None => {}
            }
        }
    }
    Ok(largest)
}

fn seconds(time: Duration) -> String {
    let whole = time.as_secs();
    if whole >= 60 {
        format!("{}m{:02}s", whole / 60, whole % 60)
    } else {
        format!("{:.1}s", time.as_secs_f64())
    }
}

const MANIFEST: &str = r#"[package]
name = "scale-domain"
description = "A generated domain, to measure how the gates grow with the size of a context"
version.workspace = true
edition.workspace = true
publish.workspace = true

[dependencies]
vstd.workspace = true
trustbelt-domain.workspace = true
trustbelt-macros = { path = "../../crates/trustbelt-macros" }

[package.metadata.verus]
verify = true

[lints]
workspace = true
"#;

const VALUES: &str = r#"//! Values: identifiers, money, attempts and steps, and what the office tells an owner.

use trustbelt_macros::value_objects;

value_objects! {
    /// The number of a case. Its task and its record are kept under the same number.
    CaseId(u64);

    /// Who owns a case: the number they signed in under.
    OwnerId(u64);

    /// A member of staff: the number they signed in under.
    StaffId(u64);

    /// An amount of money, in cents.
    Amount(u64) {
        /// Some money, not nothing.
        fn positive(self) -> bool { self > 0 }
        fn is_nothing(self) -> bool { self == 0 }
    }

    /// How many more times a case may be checked.
    Attempts(u8) {
        /// How many checks a case is given before it is declined. The bound is what makes the
        /// loop of checks end.
        const ALLOWED = 3;
        fn at_least_one(self) -> bool { self >= 1 }
        fn more_than_one(self) -> bool { self > 1 }
        fn one_fewer(self) -> Attempts { if self > 0 { self - 1 } else { self } }
        fn count(self) -> nat { self }
    }

    /// How many steps of a task are done.
    Steps(u8) {
        const NONE = 0;
        /// How many steps a task has.
        const ALL = 3;
        /// One step more, or as many as there are where all are done.
        fn one_more(self) -> Steps { if self < ALL { self + 1 } else { self } }
    }

    /// What a check of a case found.
    Finding {
        /// Nothing stands in the way.
        Clear,
        /// The check could not tell; it may be made again.
        Unclear,
        /// Something stands in the way.
        Failed,
    }

    /// Fact: whether the owner already has a case being checked.
    OwnerCases { HasNone, HasOne }

    /// What a member of staff decides.
    Decision { Approve, Decline }

    /// What the office tells the owner of a case.
    Notice { Received, CheckAgain, Approved, Withdrawn, Done, Amended }
}
"#;

const CONTEXT: &str = r#"//! The office: its tables and its actors. Its commands, requests, what its
//! states wait for, its policies and its invariants are written in parts, one beside each
//! aggregate.

use trustbelt_macros::bounded_context;

bounded_context! {
    /// The office: in each group, every case, task and record, by the number of the case.
    Office {
TABLES
    }

    parts:
PARTS

    actors {
        /// A signed-in owner of cases: the person they are signed in as.
        Owner(OwnerId),
        /// A signed-in member of staff: the member they are signed in as.
        Staff(StaffId),
        /// The office's own system, which records what a check found.
        System,
    }
}
"#;

const GROUP: &str = r#"//! Group @: a case, the task an approved case is worked in, and the record a finished task
//! leaves, each with its part of the office.

pub mod case;
pub mod record;
pub mod scenarios;
pub mod task;
"#;

const CASE: &str = r#"//! A case of group @: an owner opens it, the system checks it, staff decide it, and the owner
//! may withdraw it while it waits; and, in `verus!`, the proof by hand of `DecideCase@`, which
//! starts a task at once.

#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command};
use vstd::prelude::*;

aggregate! {
    /// A case: an owner asks for an amount, the case is checked within three attempts, and staff
    /// approve or decline it. Once opened it keeps its owner and its amount.
    Case@ {
        /// Nobody opened it yet: the case before its first event.
        NotOpened,
        /// Waiting for a check, with an attempt left. It asks for some money.
        Checking { owner: OwnerId, amount: Amount, attempts: Attempts }
            invariant amount.positive() && attempts.at_least_one()
            // A case with no attempt left that still waits for a check.
            refuses { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(0) },
        /// Checked, and waiting for staff to decide.
        Deciding { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
        /// Approved: its task is started.
        Approved { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
        /// Declined, by a check or by staff.
        Declined { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
        /// Withdrawn by its owner while it waited.
        Withdrawn { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
    }
    handles: OpenCase@, CheckCase@, DecideCase@, WithdrawCase@,
    initial: NotOpened,
    terminal: Approved | Declined | Withdrawn,
    steps left {
        // Each check counts an attempt down, so the loop of checks is bounded.
        NotOpened => Attempts::ALLOWED.count() + 2,
        Checking(case) => case.attempts.count() + 1,
        Deciding => 1,
    }
    may become {
        // Once opened, a case keeps its owner and its amount, and never returns to a state it
        // left.
        NotOpened => itself | Checking | Deciding | Approved | Declined | Withdrawn,
        Checking(before) | Deciding(before) => itself(after): after.owner == before.owner && after.amount == before.amount,
        Checking(before) => Deciding(after): after.owner == before.owner && after.amount == before.amount,
        Checking(before) | Deciding(before) => Approved(after): after.owner == before.owner && after.amount == before.amount,
        Checking(before) | Deciding(before) => Declined(after): after.owner == before.owner && after.amount == before.amount,
        Checking(before) | Deciding(before) => Withdrawn(after): after.owner == before.owner && after.amount == before.amount,
    }
}

command! {
    /// An owner opens a case for an amount, carrying whether they already have a case being
    /// checked; the unit of work checks the fact against every case of the group.
    OpenCase@ { owner: OwnerId, amount: Amount, owner_cases: OwnerCases from facts } creates Case@;

    events {
        /// The case is opened, and waits for its first check.
        Opened { owner: OwnerId, amount: Amount }:
            NotOpened => Checking { owner, amount, attempts: Attempts::ALLOWED },
    }
    errors {
        /// A case asks for some money.
        NothingAsked,
        /// An owner has one case checked at a time.
        OwnerHasOne,
    }

    decide {
        NotOpened =>
            if command.amount.is_nothing() { reject NothingAsked }
            else if command.owner_cases == OwnerCases::HasOne { reject OwnerHasOne }
            else { Opened { owner: command.owner, amount: command.amount } },
    }

    examples {
        Opened:               given NotOpened, when OpenCase@ { owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasNone };
        reject NothingAsked:  given NotOpened, when OpenCase@ { owner: OwnerId(1), amount: Amount(0), owner_cases: OwnerCases::HasNone };
        reject OwnerHasOne:   given NotOpened, when OpenCase@ { owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasOne };
    }
}

command! {
    /// What a check of the case found.
    CheckCase@ { finding: Finding } changes Case@;

    events {
        /// Nothing stands in the way: staff are asked to decide.
        Cleared:         Checking(case) => Deciding { owner: case.owner, amount: case.amount },
        /// The check could not tell and attempts remain: it is made again.
        CheckedAgain:    Checking(case) => Checking { owner: case.owner, amount: case.amount, attempts: case.attempts.one_fewer() },
        /// The check failed, or could not tell on the last attempt.
        DeclinedOnCheck: Checking(case) => Declined { owner: case.owner, amount: case.amount },
    }
    errors {
        /// Only a case that waits for a check is checked.
        NotChecking,
    }

    decide {
        Checking(case) =>
            if command.finding == Finding::Clear { Cleared }
            else if command.finding == Finding::Unclear && case.attempts.more_than_one() { CheckedAgain }
            else { DeclinedOnCheck },
        Deciding | Approved | Declined | Withdrawn => reject NotChecking,
    }

    examples {
        Cleared:            given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) }, when CheckCase@ { finding: Finding::Clear };
        CheckedAgain:       given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) }, when CheckCase@ { finding: Finding::Unclear };
        DeclinedOnCheck:    given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(1) }, when CheckCase@ { finding: Finding::Unclear };
        reject NotChecking: given Deciding { owner: OwnerId(1), amount: Amount(500) }, when CheckCase@ { finding: Finding::Clear };
    }
}

command! {
    /// A member of staff decides a checked case. `by` is who decides, whom the permit holds to the
    /// actor who sends it.
    DecideCase@ { by: StaffId, decision: Decision } changes Case@;

    events {
        /// The case is approved, and its task started at once for its owner and amount.
        Approved { by: StaffId, owner: OwnerId, amount: Amount }: Deciding(case) => Approved { owner: case.owner, amount: case.amount },
        /// The case is declined.
        Declined { by: StaffId }: Deciding(case) => Declined { owner: case.owner, amount: case.amount },
    }
    errors {
        /// Only a checked case is decided.
        NotDeciding,
    }

    decide {
        Deciding(case) =>
            if command.decision == Decision::Approve { Approved { by: command.by, owner: case.owner, amount: case.amount } }
            else { Declined { by: command.by } },
        Checking | Approved | Declined | Withdrawn => reject NotDeciding,
    }

    examples {
        Approved:           given Deciding { owner: OwnerId(1), amount: Amount(500) }, when DecideCase@ { by: StaffId(2), decision: Decision::Approve };
        Declined:           given Deciding { owner: OwnerId(1), amount: Amount(500) }, when DecideCase@ { by: StaffId(2), decision: Decision::Decline };
        reject NotDeciding: given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) }, when DecideCase@ { by: StaffId(2), decision: Decision::Approve };
    }
}

command! {
    /// The owner withdraws a case that waits. `by` is who withdraws it.
    WithdrawCase@ { by: OwnerId } changes Case@;

    events {
        /// The case is withdrawn.
        Withdrawn: Checking(case) | Deciding(case) => Withdrawn { owner: case.owner, amount: case.amount },
    }
    errors {
        /// Only the owner withdraws a case.
        NotTheOwner,
        /// Only a case that waits is withdrawn.
        NotWaiting,
    }

    decide {
        Checking(case) | Deciding(case) =>
            if command.by != case.owner { reject NotTheOwner } else { Withdrawn },
        Approved | Declined | Withdrawn => reject NotWaiting,
    }

    examples {
        Withdrawn: given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) }, when WithdrawCase@ { by: OwnerId(1) };
        Withdrawn: given Deciding { owner: OwnerId(1), amount: Amount(500) }, when WithdrawCase@ { by: OwnerId(1) };
        reject NotTheOwner:      given Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) }, when WithdrawCase@ { by: OwnerId(2) };
        reject NotWaiting:       given Approved { owner: OwnerId(1), amount: Amount(500) }, when WithdrawCase@ { by: OwnerId(1) };
    }
}

bounded_context! {
    /// What the office does with a case of group @: an owner opens it, the system checks it,
    /// staff decide it, and the owner may withdraw it while it waits.
    part cases@ of Office;

    commands {
        /// Whether the owner has a case being checked, as the command says: the fact walks every
        /// case of the group.
        external OpenCase@(id) creates cases@, sent by Owner(command.owner),
            facts: (command.owner_cases == OwnerCases::HasOne) == cases@.any(|case| match case {
                Checking(held) => held.owner == command.owner,
                NotOpened | Deciding | Approved | Declined | Withdrawn => false,
            }),
            shown by opening_case@_asks_for_a_check;
        external CheckCase@(id) on cases@, sent by System, facts: none,
            shown by a_clear_check_of_case@_asks_staff;
        external DecideCase@(id) on cases@, sent by Staff(command.by), facts: none,
            proved by lemma_deciding_case@_keeps_the_invariants,
            shown by approving_case@_starts_its_task;
        external WithdrawCase@(id) on cases@, sent by Owner(command.by), facts: none,
            shown by withdrawing_case@_tells_its_owner;
    }

    requests {
        /// Ask for a check of the case.
        AskCheck@(CaseId), answered by CheckCase@;
        /// Put the case in the queue of staff.
        AskDecision@(CaseId), answered by DecideCase@;
        /// Tell the owner of a case.
        TellOwner@(CaseId, Notice), answered by nothing;
    }

    waiting {
        Case@(id) {
            /// The case waits for its check.
            Checking => Check@(id: CaseId), asked by AskCheck@(id);
            /// The case waits for staff to decide.
            Deciding => Decision@(id: CaseId), asked by AskDecision@(id);
        }
    }

    policies {
        Case@(id) {
            OpenCase@::Opened => outside AskCheck@(id), outside TellOwner@(id, Notice::Received);
            CheckCase@::Cleared => outside AskDecision@(id);
            CheckCase@::CheckedAgain => outside AskCheck@(id), outside TellOwner@(id, Notice::CheckAgain);
            CheckCase@::DeclinedOnCheck => nothing;
            // An approved case starts its task at once, kept under the case's number.
            DecideCase@::Approved { owner, amount } =>
                now StartTask@(id) { owner, amount },
                outside TellOwner@(id, Notice::Approved);
            DecideCase@::Declined => nothing;
            WithdrawCase@::Withdrawn => outside TellOwner@(id, Notice::Withdrawn);
        }
    }
}

verus_by_hand! {

/// Deciding a case keeps the invariants, once its chain is carried out: an approved case starts
/// its task in the same unit of work. No task stood under the case before, since only an approved
/// case has one.
pub proof fn lemma_deciding_case@_keeps_the_invariants(
    office: Office,
    id: CaseId,
    command: DecideCase@,
)
    requires
        office.sound(),
    ensures
        carried(office, Routed::External(External::DecideCase@(id, command))) matches Ok(done)
            ==> done.context.sound(),
        office.step(Routed::External(External::DecideCase@(id, command))) is Ok ==> carried(
            office,
            Routed::External(External::DecideCase@(id, command)),
        ) is Ok,
{
HIDDEN_STEP
    let routed = Routed::<External, Internal>::External(External::DecideCase@(id, command));
    lemma_handled_in::<CaseId, DecideCase@, DomainEvent>(office.cases@, id, command);
    if office.cases@.contains_key(id) && office.cases@[id] is Deciding && command.decision is Approve {
        let case = office.cases@[id]->Deciding_0;
        let approved = office.step(routed)->Ok_0.0;
        let starting = StartTask@ { owner: case.owner, amount: case.amount };
        let start = Internal::StartTask@(id, starting);
        lemma_created_in::<CaseId, StartTask@, DomainEvent>(approved.tasks@, id, starting);
        lemma_quiet_command::<Office>(approved, Routed::Internal(start));
        lemma_one_command_follows::<Office>(office, routed, start);
    } else {
        lemma_quiet_command::<Office>(office, routed);
    }
}

} // verus!
"#;

const TASK: &str = r#"//! The task of an approved case of group @: started when the case is approved, worked on step by
//! step and finished by staff; the invariants of the group across its aggregates; and, in
//! `verus!`, the proof by hand of `FinishTask@`, which enters a record at once.

#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command};
use vstd::prelude::*;

aggregate! {
    /// The task an approved case is worked in: it keeps the case's owner and amount, and counts
    /// the steps done.
    Task@ {
        /// Not started yet: the task before its first event.
        NotStarted,
        /// Being worked on: no more steps are done than a task has.
        Running { owner: OwnerId, amount: Amount, steps: Steps }
            invariant amount.positive() && steps <= Steps::ALL
            // A task with more steps done than it has.
            refuses { owner: OwnerId(1), amount: Amount(500), steps: Steps(9) },
        /// Finished.
        Finished { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
    }
    handles: StartTask@, ProgressTask@, FinishTask@,
    initial: NotStarted,
    terminal: none,
    may become {
        NotStarted => itself | Running | Finished,
        // A started task keeps its owner and amount, and no step done is undone.
        Running(before) => itself(after):
            after.owner == before.owner && after.amount == before.amount && before.steps <= after.steps,
        Running(before) => Finished(after): after.owner == before.owner && after.amount == before.amount,
        Finished(before) => itself(after): after.owner == before.owner && after.amount == before.amount,
    }
}

command! {
    /// Starts the task of an approved case. Only the policy of an approved case issues it, in the
    /// same unit of work, so it carries no fact.
    StartTask@ { owner: OwnerId, amount: Amount } creates Task@;

    events {
        /// The task is started, with none of its steps done.
        Started { owner: OwnerId, amount: Amount }: NotStarted => Running { owner, amount, steps: Steps::NONE },
    }
    errors {
        /// A task of nothing is no task.
        NothingToDo,
    }

    decide {
        NotStarted =>
            if command.amount.is_nothing() { reject NothingToDo }
            else { Started { owner: command.owner, amount: command.amount } },
    }

    examples {
        Started:               given NotStarted, when StartTask@ { owner: OwnerId(1), amount: Amount(500) };
        reject NothingToDo:    given NotStarted, when StartTask@ { owner: OwnerId(1), amount: Amount(0) };
    }
}

command! {
    /// A member of staff does one more step of a running task. `by` is who does it.
    ProgressTask@ { by: StaffId } changes Task@;

    events {
        /// One more step of the task is done.
        Progressed { by: StaffId }: Running(task) => Running { owner: task.owner, amount: task.amount, steps: task.steps.one_more() },
    }
    errors {
        /// Only a running task is worked on.
        NotRunning,
        /// A task whose steps are all done is finished, not worked on.
        AllStepsDone,
    }

    decide {
        Running(task) =>
            if task.steps < Steps::ALL { Progressed { by: command.by } } else { reject AllStepsDone },
        Finished => reject NotRunning,
    }

    examples {
        Progressed:          given Running { owner: OwnerId(1), amount: Amount(500), steps: Steps(0) }, when ProgressTask@ { by: StaffId(2) };
        reject NotRunning:   given Finished { owner: OwnerId(1), amount: Amount(500) }, when ProgressTask@ { by: StaffId(2) };
        reject AllStepsDone: given Running { owner: OwnerId(1), amount: Amount(500), steps: Steps(3) }, when ProgressTask@ { by: StaffId(2) };
    }
}

command! {
    /// A member of staff finishes a running task, which enters its record at once. `by` is who
    /// finishes it.
    FinishTask@ { by: StaffId } changes Task@;

    events {
        /// The task is finished; its record is entered for its owner and amount.
        Finished { by: StaffId, owner: OwnerId, amount: Amount }: Running(task) => Finished { owner: task.owner, amount: task.amount },
    }
    errors {
        /// Only a running task is finished.
        NotRunning,
    }

    decide {
        Running(task) => Finished { by: command.by, owner: task.owner, amount: task.amount },
        Finished => reject NotRunning,
    }

    examples {
        Finished:          given Running { owner: OwnerId(1), amount: Amount(500), steps: Steps(1) }, when FinishTask@ { by: StaffId(2) };
        reject NotRunning: given Finished { owner: OwnerId(1), amount: Amount(500) }, when FinishTask@ { by: StaffId(2) };
    }
}

bounded_context! {
    /// What the office does with the task of a case of group @: an approved case starts it, staff
    /// work on it and finish it, and a finished task enters its record at once.
    part tasks@ of Office;

    commands {
        internal StartTask@(id) creates tasks@;
        external ProgressTask@(id) on tasks@, sent by Staff(command.by), facts: none,
            shown by task@_progresses_and_waits_for_staff;
        external FinishTask@(id) on tasks@, sent by Staff(command.by), facts: none,
            proved by lemma_finishing_task@_keeps_the_invariants,
            shown by finishing_task@_enters_its_record;
    }

    requests {
        /// Put the task in the queue of staff.
        AskWork@(CaseId), answered by ProgressTask@ | FinishTask@;
    }

    waiting {
        Task@(id) {
            /// A running task waits for staff to work on it.
            Running => Work@(id: CaseId), asked by AskWork@(id);
            Finished => nothing;
        }
    }

    policies {
        Task@(id) {
            StartTask@::Started => outside AskWork@(id);
            ProgressTask@::Progressed => outside AskWork@(id);
            // A finished task enters its record at once, kept under the case's number.
            FinishTask@::Finished { owner, amount } =>
                now EnterRecord@(id) { owner, amount },
                outside TellOwner@(id, Notice::Done);
        }
    }

    invariants {
        /// Only an approved case has a task: staff work on nothing that was not approved.
        tasks@_follow_approved_cases: forall |id: CaseId| #![trigger tasks@.has(id)]
            tasks@.has(id) ==> cases@.has(id) && cases@.at(id) is Approved
            // A task with no case behind it.
            refuses {
                tasks@: { CaseId(1) => Task@::Running { owner: OwnerId(1), amount: Amount(500), steps: Steps(0) } },
                rest: empty,
            },
        /// A finished task, and only a finished task, has its record. Between the step that
        /// finishes a task and the step that enters its record this is broken; after the command
        /// it holds again.
        records@_follow_finished_tasks: forall |id: CaseId| #![trigger records@.has(id)]
            records@.has(id) <==> (tasks@.has(id) && tasks@.at(id) is Finished)
            // A finished task with no record.
            refuses {
                cases@: { CaseId(1) => Case@::Approved { owner: OwnerId(1), amount: Amount(500) } },
                tasks@: { CaseId(1) => Task@::Finished { owner: OwnerId(1), amount: Amount(500) } },
                rest: empty,
            },
    }
}

verus_by_hand! {

/// Finishing a task keeps the invariants, once its chain is carried out: the task is finished and
/// its record entered in the same unit of work. No record stood under the task before, since only
/// a finished task has one.
pub proof fn lemma_finishing_task@_keeps_the_invariants(
    office: Office,
    id: CaseId,
    command: FinishTask@,
)
    requires
        office.sound(),
    ensures
        carried(office, Routed::External(External::FinishTask@(id, command))) matches Ok(done)
            ==> done.context.sound(),
        office.step(Routed::External(External::FinishTask@(id, command))) is Ok ==> carried(
            office,
            Routed::External(External::FinishTask@(id, command)),
        ) is Ok,
{
HIDDEN_STEP
    let routed = Routed::<External, Internal>::External(External::FinishTask@(id, command));
    lemma_handled_in::<CaseId, FinishTask@, DomainEvent>(office.tasks@, id, command);
    if office.tasks@.contains_key(id) && office.tasks@[id] is Running {
        let task = office.tasks@[id]->Running_0;
        let finished = office.step(routed)->Ok_0.0;
        let entering = EnterRecord@ { owner: task.owner, amount: task.amount };
        let enter = Internal::EnterRecord@(id, entering);
        lemma_created_in::<CaseId, EnterRecord@, DomainEvent>(finished.records@, id, entering);
        lemma_quiet_command::<Office>(finished, Routed::Internal(enter));
        lemma_one_command_follows::<Office>(office, routed, enter);
    } else {
        lemma_quiet_command::<Office>(office, routed);
    }
}

} // verus!
"#;

const RECORD: &str = r#"//! The record a finished task of group @ leaves: entered when the task is finished, amended and
//! archived by staff.

use trustbelt_macros::{aggregate, bounded_context, command};

aggregate! {
    /// The record of a finished task: its owner and the amount entered, which staff may amend
    /// until it is archived.
    Record@ {
        /// Not entered yet: the record before its first event.
        NotEntered,
        /// Entered, and open to amendment. It records some money.
        Entered { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
        /// Archived as it last stood.
        Archived { owner: OwnerId, amount: Amount }
            invariant amount.positive()
            refuses { owner: OwnerId(1), amount: Amount(0) },
    }
    handles: EnterRecord@, AmendRecord@, ArchiveRecord@,
    initial: NotEntered,
    terminal: none,
    may become {
        NotEntered => itself | Entered | Archived,
        // A record keeps its owner; its amount may be amended until it is archived, and not after.
        Entered(before) => itself(after): after.owner == before.owner,
        Entered(before) => Archived(after): after.owner == before.owner,
        Archived(before) => itself(after): after.owner == before.owner && after.amount == before.amount,
    }
}

command! {
    /// Enters the record of a finished task. Only the policy of a finished task issues it, in the
    /// same unit of work, so it carries no fact.
    EnterRecord@ { owner: OwnerId, amount: Amount } creates Record@;

    events {
        /// The record is entered.
        Entered { owner: OwnerId, amount: Amount }: NotEntered => Entered { owner, amount },
    }
    errors {
        /// A record of nothing is no record.
        NothingToEnter,
    }

    decide {
        NotEntered =>
            if command.amount.is_nothing() { reject NothingToEnter }
            else { Entered { owner: command.owner, amount: command.amount } },
    }

    examples {
        Entered:               given NotEntered, when EnterRecord@ { owner: OwnerId(1), amount: Amount(500) };
        reject NothingToEnter: given NotEntered, when EnterRecord@ { owner: OwnerId(1), amount: Amount(0) };
    }
}

command! {
    /// A member of staff amends the amount of a record. `by` is who amends it.
    AmendRecord@ { by: StaffId, amount: Amount } changes Record@;

    events {
        /// The record now holds the amount given.
        Amended { by: StaffId, amount: Amount }: Entered(record) => Entered { owner: record.owner, amount },
    }
    errors {
        /// Only an entered record is amended.
        NotOpenToChange,
        /// A record is amended to some money.
        NothingAmended,
    }

    decide {
        Entered =>
            if command.amount.is_nothing() { reject NothingAmended }
            else { Amended { by: command.by, amount: command.amount } },
        Archived => reject NotOpenToChange,
    }

    examples {
        Amended:                given Entered { owner: OwnerId(1), amount: Amount(500) }, when AmendRecord@ { by: StaffId(2), amount: Amount(450) };
        reject NotOpenToChange: given Archived { owner: OwnerId(1), amount: Amount(500) }, when AmendRecord@ { by: StaffId(2), amount: Amount(450) };
        reject NothingAmended:  given Entered { owner: OwnerId(1), amount: Amount(500) }, when AmendRecord@ { by: StaffId(2), amount: Amount(0) };
    }
}

command! {
    /// A member of staff archives a record. `by` is who archives it.
    ArchiveRecord@ { by: StaffId } changes Record@;

    events {
        /// The record is archived as it stands.
        Archived { by: StaffId }: Entered(record) => Archived { owner: record.owner, amount: record.amount },
    }
    errors {
        /// Only an entered record is archived.
        NotOpenToChange,
    }

    decide {
        Entered => Archived { by: command.by },
        Archived => reject NotOpenToChange,
    }

    examples {
        Archived:               given Entered { owner: OwnerId(1), amount: Amount(500) }, when ArchiveRecord@ { by: StaffId(2) };
        reject NotOpenToChange: given Archived { owner: OwnerId(1), amount: Amount(500) }, when ArchiveRecord@ { by: StaffId(2) };
    }
}

bounded_context! {
    /// What the office does with the record of a finished task of group @: a finished task
    /// enters it, and staff amend it and archive it.
    part records@ of Office;

    commands {
        internal EnterRecord@(id) creates records@;
        external AmendRecord@(id) on records@, sent by Staff(command.by), facts: none,
            shown by amending_record@_tells_its_owner;
        external ArchiveRecord@(id) on records@, sent by Staff(command.by), facts: none,
            shown by archiving_record@;
    }

    waiting {
        Record@(id) {
            Entered | Archived => nothing;
        }
    }

    policies {
        Record@(id) {
            EnterRecord@::Entered => nothing;
            AmendRecord@::Amended => outside TellOwner@(id, Notice::Amended);
            ArchiveRecord@::Archived => nothing;
        }
    }
}
"#;

const SCENARIOS: &str = r#"//! The scenarios of group @, proved on concrete values: one history of a case, from the office
//! before anything happened to its record archived, and a withdrawal.

use trustbelt_macros::scenario;

scenario! {
    /// An owner opens a case of five hundred: it waits for its check, which is asked for, and the
    /// owner is told.
    opening_case@_asks_for_a_check {
        given: initial,
        when: Owner(OwnerId(1)) sends OpenCase@(CaseId(7)) { owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasNone },
        then: Office {
            cases@: { CaseId(7) => Case@::Checking { owner: OwnerId(1), amount: Amount(500), attempts: Attempts(3) } },
        },
        events: [Case@(CaseId(7)): OpenCase@::Opened { owner: OwnerId(1), amount: Amount(500) }],
        outside: [AskCheck@(CaseId(7)), TellOwner@(CaseId(7), Notice::Received)],
        reply: Waiting(Check@(CaseId(7))),
    }
}

scenario! {
    /// The first check cannot tell: it is asked for again, with two attempts left.
    an_unclear_check_of_case@_asks_again {
        given: after opening_case@_asks_for_a_check,
        when: System sends CheckCase@(CaseId(7)) { finding: Finding::Unclear },
        then: Office {
            cases@: { CaseId(7) => Case@::Checking { attempts: Attempts(2), ..before } },
        },
        events: [Case@(CaseId(7)): CheckCase@::CheckedAgain],
        outside: [AskCheck@(CaseId(7)), TellOwner@(CaseId(7), Notice::CheckAgain)],
        reply: Waiting(Check@(CaseId(7))),
    }
}

scenario! {
    /// The second check is clear: staff are asked to decide.
    a_clear_check_of_case@_asks_staff {
        given: after an_unclear_check_of_case@_asks_again,
        when: System sends CheckCase@(CaseId(7)) { finding: Finding::Clear },
        then: Office {
            cases@: { CaseId(7) => Case@::Deciding { owner: OwnerId(1), amount: Amount(500) } },
        },
        events: [Case@(CaseId(7)): CheckCase@::Cleared],
        outside: [AskDecision@(CaseId(7))],
        reply: Waiting(Decision@(CaseId(7))),
    }
}

scenario! {
    /// Staff approve the case: its task is started in the same unit of work, and the owner is
    /// told.
    approving_case@_starts_its_task {
        given: after a_clear_check_of_case@_asks_staff,
        when: Staff(StaffId(2)) sends DecideCase@(CaseId(7)) { by: StaffId(2), decision: Decision::Approve },
        then: Office {
            cases@: { CaseId(7) => Case@::Approved { owner: OwnerId(1), amount: Amount(500) } },
            tasks@: { CaseId(7) => Task@::Running { owner: OwnerId(1), amount: Amount(500), steps: Steps(0) } },
        },
        events: [
            Case@(CaseId(7)): DecideCase@::Approved { by: StaffId(2), owner: OwnerId(1), amount: Amount(500) },
            Task@(CaseId(7)): StartTask@::Started { owner: OwnerId(1), amount: Amount(500) },
        ],
        outside: [AskWork@(CaseId(7)), TellOwner@(CaseId(7), Notice::Approved)],
        reply: Done,
    }
}

scenario! {
    /// Staff do a step of the task, which waits for them again.
    task@_progresses_and_waits_for_staff {
        given: after approving_case@_starts_its_task,
        when: Staff(StaffId(2)) sends ProgressTask@(CaseId(7)) { by: StaffId(2) },
        then: Office {
            tasks@: { CaseId(7) => Task@::Running { steps: Steps(1), ..before } },
        },
        events: [Task@(CaseId(7)): ProgressTask@::Progressed { by: StaffId(2) }],
        outside: [AskWork@(CaseId(7))],
        reply: Waiting(Work@(CaseId(7))),
    }
}

scenario! {
    /// Staff finish the task: its record is entered in the same unit of work, and the owner is
    /// told.
    finishing_task@_enters_its_record {
        given: after task@_progresses_and_waits_for_staff,
        when: Staff(StaffId(2)) sends FinishTask@(CaseId(7)) { by: StaffId(2) },
        then: Office {
            tasks@: { CaseId(7) => Task@::Finished { owner: OwnerId(1), amount: Amount(500) } },
            records@: { CaseId(7) => Record@::Entered { owner: OwnerId(1), amount: Amount(500) } },
        },
        events: [
            Task@(CaseId(7)): FinishTask@::Finished { by: StaffId(2), owner: OwnerId(1), amount: Amount(500) },
            Record@(CaseId(7)): EnterRecord@::Entered { owner: OwnerId(1), amount: Amount(500) },
        ],
        outside: [TellOwner@(CaseId(7), Notice::Done)],
        reply: Done,
    }
}

scenario! {
    /// Staff amend the record to four hundred and fifty, and the owner is told.
    amending_record@_tells_its_owner {
        given: after finishing_task@_enters_its_record,
        when: Staff(StaffId(2)) sends AmendRecord@(CaseId(7)) { by: StaffId(2), amount: Amount(450) },
        then: Office {
            records@: { CaseId(7) => Record@::Entered { amount: Amount(450), ..before } },
        },
        events: [Record@(CaseId(7)): AmendRecord@::Amended { by: StaffId(2), amount: Amount(450) }],
        outside: [TellOwner@(CaseId(7), Notice::Amended)],
        reply: Done,
    }
}

scenario! {
    /// Staff archive the record as it stands.
    archiving_record@ {
        given: after amending_record@_tells_its_owner,
        when: Staff(StaffId(2)) sends ArchiveRecord@(CaseId(7)) { by: StaffId(2) },
        then: Office {
            records@: { CaseId(7) => Record@::Archived { owner: OwnerId(1), amount: Amount(450) } },
        },
        events: [Record@(CaseId(7)): ArchiveRecord@::Archived { by: StaffId(2) }],
        outside: [],
        reply: Done,
    }
}

scenario! {
    /// The owner withdraws the case while it waits for its check, and is told.
    withdrawing_case@_tells_its_owner {
        given: after opening_case@_asks_for_a_check,
        when: Owner(OwnerId(1)) sends WithdrawCase@(CaseId(7)) { by: OwnerId(1) },
        then: Office {
            cases@: { CaseId(7) => Case@::Withdrawn { owner: OwnerId(1), amount: Amount(500) } },
        },
        events: [Case@(CaseId(7)): WithdrawCase@::Withdrawn],
        outside: [TellOwner@(CaseId(7), Notice::Withdrawn)],
        reply: Done,
    }
}
"#;

// ---------------------------------------------------------------------------------------------
// A tied domain: the groups above, three to a bounded context, each context its own crate written
// in parts, tied to the next and to a hub, and all joined.

/// Where the crates of the tied domain stand in the copy.
const TIED: &str = "scale/tied";

/// The groups of one context of the tied domain.
const TIED_GROUPS: usize = 3;

/// The repository copied into `to`, its workspace not yet holding the tied crates, which
/// `generate_tied` adds.
fn tied_copy() -> Result<Copy> {
    if let Some(dir) = std::env::var_os("TRUSTBELT_SCALE_COPY") {
        let dir = PathBuf::from(dir);
        if !dir.join("Cargo.toml").exists() {
            std::fs::create_dir_all(&dir)?;
            copy_repository(&dir)?;
        }
        return Ok(Copy::Kept(dir));
    }
    let to = tempfile::tempdir_in(env!("CARGO_TARGET_TMPDIR"))?;
    copy_repository(to.path())?;
    Ok(Copy::Scratch(to))
}

/// The repository, copied into `to` as it stands.
fn copy_repository(to: &Path) -> Result<()> {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let skipped = ["target", ".git", ".verus"];
    let walk = walkdir::WalkDir::new(&from)
        .into_iter()
        .filter_entry(|e| !skipped.iter().any(|s| e.file_name() == *s));
    for entry in walk {
        let entry = entry?;
        let target = to.join(entry.path().strip_prefix(&from)?);
        if entry.file_type().is_dir() {
            std::fs::create_dir_all(&target)?;
        } else if entry.file_type().is_file() {
            std::fs::copy(entry.path(), &target)?;
        }
    }
    Ok(())
}

/// The name of a context of the tied domain, and of its crate: `Part3`, `part-03`.
fn part_name(k: usize) -> (String, String) {
    (format!("Part{k}"), format!("part-{k:02}"))
}

/// The groups of context `k`, counted from one across the domain.
fn groups_of(k: usize) -> std::ops::RangeInclusive<usize> {
    let first = (k - 1) * TIED_GROUPS + 1;
    first..=first + TIED_GROUPS - 1
}

/// A manifest of a crate of the tied domain that depends on these crates of it.
fn tied_manifest(name: &str, about: &str, depends: &[String]) -> String {
    let mut deps = String::new();
    for depend in depends {
        deps.push_str(&format!("{depend} = {{ path = \"../{depend}\" }}\n"));
    }
    format!(
        "[package]\nname = \"{name}\"\ndescription = \"{about}\"\nversion.workspace = true\n\
         edition.workspace = true\npublish.workspace = true\n\n[dependencies]\nvstd.workspace = \
         true\ntrustbelt-domain.workspace = true\ntrustbelt-macros = {{ path = \
         \"../../../crates/trustbelt-macros\" }}\n{deps}\n[package.metadata.verus]\nverify = \
         true\n\n[lints]\nworkspace = true\n"
    )
}

/// Replaces `from` by `to` in `text`, which must hold it.
fn swap(text: &str, from: &str, to: &str) -> Result<String> {
    if !text.contains(from) {
        return Err(format!(
            "the template holds no `{}`",
            from.lines().next().unwrap_or(from)
        )
        .into());
    }
    Ok(text.replacen(from, to, 1))
}

/// The values of the tied domain, which each file imports by name.
const TIED_VALUES: [&str; 13] = [
    "Amount",
    "Attempts",
    "CaseId",
    "Decision",
    "Finding",
    "Handed",
    "Notes",
    "Notice",
    "OwnerCases",
    "OwnerId",
    "Standing",
    "StaffId",
    "Steps",
];

/// A text with `use tied_values::*;` written as the import of each value it names; none where it
/// names none. Which of them only what the plain build erases names, `ghost_values` finds.
fn explicit_values(text: &str) -> String {
    explicit_values_with(text, "")
}

/// `explicit_values` of a text whose names stand in `also` too: the parts of a context, whose
/// text is read in the file of the block that declares it.
fn explicit_values_with(text: &str, also: &str) -> String {
    let marker = "use tied_values::*;\n";
    let Some(at) = text.find(marker) else {
        return text.to_string();
    };
    let rest = format!("{}{}{also}", &text[..at], &text[at + marker.len()..]);
    let words: std::collections::BTreeSet<&str> = rest
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .collect();
    let named: Vec<&str> = TIED_VALUES
        .iter()
        .copied()
        .filter(|value| words.contains(value))
        .collect();
    let import = match named.as_slice() {
        [] => String::new(),
        [one] => format!("use tied_values::{one};\n"),
        many => format!("use tied_values::{{{}}};\n", many.join(", ")),
    };
    let mut out = text[..at].to_string();
    if import.is_empty() && out.ends_with("#[cfg(verus_only)]\n") {
        out.truncate(out.len() - "#[cfg(verus_only)]\n".len());
    }
    out.push_str(&import);
    out.push_str(&text[at + marker.len()..]);
    out
}

/// Each value a file of the tied domain imports that only what the plain build erases names (an
/// example, a proof), moved under `#[cfg(verus_only)]`: read from what the plain build of each
/// crate says is imported and unused, until it says nothing.
fn ghost_values(dir: &Path, crates: &[String]) -> Result<()> {
    for _ in 0..crates.len() + 2 {
        let mut args = vec!["build".to_string(), "--message-format=short".to_string()];
        for krate in crates {
            args.push("-p".to_string());
            args.push(krate.clone());
        }
        let output = Command::new(env!("CARGO"))
            .current_dir(dir)
            .args(&args)
            .output()?;
        let said = String::from_utf8_lossy(&output.stderr).into_owned();
        let mut moved = false;
        for line in said.lines() {
            let Some((place, message)) = line.split_once(": error: unused import") else {
                continue;
            };
            let file = dir.join(place.split(':').next().unwrap_or(place));
            let names: Vec<String> = message
                .split('`')
                .skip(1)
                .step_by(2)
                .map(str::to_string)
                .filter(|name| TIED_VALUES.contains(&name.as_str()))
                .collect();
            if names.is_empty() {
                continue;
            }
            let text = std::fs::read_to_string(&file)?;
            // The import of the values the plain build keeps: not under `#[cfg(verus_only)]`.
            let mut from = 0;
            let mut found = None;
            while let Some(at) = text[from..].find("use tied_values::") {
                let at = from + at;
                if !text[..at].ends_with("#[cfg(verus_only)]\n") {
                    found = Some(at);
                    break;
                }
                from = at + 1;
            }
            let Some(at) = found else { continue };
            let Some(end) = text[at..].find(';').map(|e| at + e + 1) else {
                continue;
            };
            let statement = &text[at..end];
            let kept: Vec<&str> = TIED_VALUES
                .iter()
                .copied()
                .filter(|v| {
                    statement
                        .split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(|w| w == *v)
                        && !names.iter().any(|n| n == v)
                })
                .collect();
            let ghost = names.join(", ");
            let mut replaced = match kept.as_slice() {
                [] => String::new(),
                [one] => format!("use tied_values::{one};\n"),
                many => format!("use tied_values::{{{}}};\n", many.join(", ")),
            };
            replaced.push_str("#[cfg(verus_only)]\n");
            replaced.push_str(&if names.len() == 1 {
                format!("use tied_values::{ghost};")
            } else {
                format!("use tied_values::{{{ghost}}};")
            });
            std::fs::write(&file, format!("{}{replaced}{}", &text[..at], &text[end..]))?;
            moved = true;
        }
        if !moved {
            return Ok(());
        }
    }
    Ok(())
}

/// The tied domain of `contexts` contexts written into the copy at `dir`, its crates the members
/// of its workspace beside the repository's own: the values, the hub, each context, its tie, and
/// the crate that joins them. Returns the crates, in the order they depend on each other.
fn generate_tied(dir: &Path, contexts: usize) -> Result<Vec<String>> {
    let root = dir.join(TIED);
    if root.exists() {
        std::fs::remove_dir_all(&root)?;
    }
    let write = |path: PathBuf, text: String| -> Result<()> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, explicit_values(&text))?;
        Ok(())
    };
    let mut crates = vec!["tied-values".to_string(), "hub".to_string()];
    // The values, with whether an owner is in good standing, whether their inbox stands open, and
    // the notes handed over.
    let values = swap(
        VALUES,
        "    /// What a member of staff decides.",
        "    /// Fact: whether the owner of a case is in good standing with the office.\n    \
         Standing { Active, NotActive }\n\n    /// Fact: whether the inbox of the owner of a case \
         stands open in the part after, which\n    /// the record of the case is handed to.\n    \
         Handed { Open, Closed }\n\n    /// How many notes were handed to a group by the \
         group before.\n    Notes(u64) {\n        const NONE = 0;\n        const MOST = \
         1000000;\n        /// One note more, or as many as are counted.\n        fn one_more(self) \
         -> Notes { if self < MOST { self + 1 } else { self } }\n        /// Some note was handed \
         over.\n        fn handed(self) -> bool { self > NONE }\n    }\n\n    /// What a member of \
         staff decides.",
    )?;
    write(
        root.join("tied-values/Cargo.toml"),
        tied_manifest(
            "tied-values",
            "The values every context of the tied domain shares",
            &[],
        ),
    )?;
    write(root.join("tied-values/src/lib.rs"), values)?;
    write(
        root.join("hub/Cargo.toml"),
        tied_manifest(
            "hub",
            "The hub of the tied domain: the owners",
            &["tied-values".to_string()],
        ),
    )?;
    write(root.join("hub/src/lib.rs"), HUB.to_string())?;
    for k in 1..=contexts {
        let (context, krate) = part_name(k);
        crates.push(krate.clone());
        let groups: Vec<usize> = groups_of(k).collect();
        let first = groups[0];
        let last = groups[groups.len() - 1];
        let src = root.join(&krate).join("src");
        let mut lib = format!(
            "//! Part {k} of a generated tied domain: groups {first} to {last}, one bounded context \
             written in parts.\n//! Written by `crates/trustbelt/tests/scale.rs`; never edited by \
             hand.\n\npub mod context;\npub use context::{context};\n"
        );
        let mut tables = String::new();
        let mut parts = String::new();
        let mut part_texts = String::new();
        for &g in &groups {
            let has_inbox = k > 1 && g == first;
            let hands_on = k < contexts && g == last;
            lib.push_str(&format!("pub mod group{g};\n"));
            tables.push_str(&format!(
                "        cases{g}:   Case{g} by CaseId,\n        tasks{g}:   Task{g} by CaseId,\n        \
                 records{g}: Record{g} by CaseId,\n"
            ));
            parts.push_str(&format!(
                "        crate::group{g}::case::cases{g},\n        crate::group{g}::task::tasks{g},\n        \
                 crate::group{g}::record::records{g},\n"
            ));
            if has_inbox {
                tables.push_str(&format!("        inbox{g}:   Inbox{g} by OwnerId,\n"));
                parts.push_str(&format!("        crate::group{g}::inbox::inbox{g},\n"));
            }
            for (name, text) in group_files(g, &context, has_inbox, hands_on)? {
                if let Some(at) = text.find("bounded_context! {") {
                    let end = text[at..].find("\n}\n").map_or(text.len(), |e| at + e);
                    part_texts.push_str(&text[at..end]);
                }
                write(src.join(format!("group{g}/{name}.rs")), text)?;
            }
        }
        let open = if k == 1 {
            "    open: nothing,\n".to_string()
        } else {
            format!(
                "    open {{\n        tables: inbox{first},\n        questions: none,\n        entries {{\n            \
                 /// Hands a note of a record of the part before to the inbox of its owner, which \
                 stands\n            /// open.\n            Deliver{first}(id) where match \
                 inbox{first}.get(id) {{\n                Some(Open) => true,\n                \
                 Some(NotOpened) | None => false,\n            }};\n        }}\n        stage: after \
                 opening_inbox{first},\n        stands: match inbox{first}.get(OwnerId(1)) {{\n            \
                 Some(Open) => true,\n            Some(NotOpened) | None => false,\n        }},\n    }}\n"
            )
        };
        let context_file = format!(
            "//! The office of part {k}: its tables, its actors, and what it opens to the context \
             tied to it. Its\n//! commands, requests, what its states wait for, its policies and \
             its invariants are written in\n//! parts, one beside each aggregate.\n\nuse \
             tied_values::*;\nuse trustbelt_macros::bounded_context;\n\nbounded_context! {{\n    \
             /// The office of part {k}: in each of its groups, every case, task and record, by the \
             number\n    /// of the case, and in its first the inbox of each owner.\n    {context} \
             {{\n{tables}    }}\n\n    parts:\n{parts}\n    actors {{\n        /// A signed-in owner \
             of cases: the person they are signed in as.\n        Owner(OwnerId),\n        /// A \
             signed-in member of staff: the member they are signed in as.\n        Staff(StaffId),\n        \
             /// The office's own system, which records what a check found.\n        System,\n    \
             }}\n\n{open}}}\n"
        );
        std::fs::create_dir_all(&src)?;
        std::fs::write(
            src.join("context.rs"),
            explicit_values_with(&context_file, &part_texts),
        )?;
        write(src.join("lib.rs"), lib)?;
        write(
            root.join(&krate).join("Cargo.toml"),
            tied_manifest(
                &krate,
                &format!("Part {k} of the tied domain"),
                &["tied-values".to_string()],
            ),
        )?;
    }
    // Each tie: of each context to the next and to the hub, or to the hub alone for the last.
    for k in 1..=contexts {
        let (context, krate) = part_name(k);
        let tie_crate = format!("tie-{k:02}");
        crates.push(tie_crate.clone());
        let groups: Vec<usize> = groups_of(k).collect();
        let last = groups[groups.len() - 1];
        let snake = krate.replace('-', "_");
        let next_first = groups_of(k + 1).next().unwrap_or(1);
        let open_inbox = |owner: &str| {
            format!(
                "inbox{next_first}.has({owner}) && match inbox{next_first}.at({owner}) {{ Open => \
                 true, NotOpened => false }}"
            )
        };
        let mut facts = String::new();
        let mut invariants = String::new();
        let mut ghosts = Vec::new();
        for &g in &groups {
            if k < contexts && g == last {
                facts.push_str(&format!(
                    "        /// Whether the owner opening a case of group {g} is in good standing, \
                     and whether their\n        /// inbox in the part after stands open, as the \
                     command says: the first asks the\n        /// question the registry opens, the \
                     second reads the inbox by its key.\n        OpenCase{g}(id): \
                     ((command.standing == Standing::Active) == spec_in_good_standing(owners, \
                     command.owner))\n            && ((command.handed == Handed::Open) == match \
                     inbox{next_first}.get(command.owner) {{\n                Some(Open) => true,\n                \
                     Some(NotOpened) | None => false,\n            }});\n"
                ));
            } else {
                facts.push_str(&format!(
                    "        /// Whether the owner opening a case of group {g} is in good standing, \
                     as the command says:\n        /// the fact asks the question the registry \
                     opens.\n        OpenCase{g}(id): (command.standing == Standing::Active) == \
                     spec_in_good_standing(owners, command.owner);\n"
                ));
            }
            let registered = |owner: &str| {
                format!(
                    "owners.has({owner}) && match owners.at({owner}) {{ Active | Suspended => true, \
                     NotRegistered => false }}"
                )
            };
            invariants.push_str(&format!(
                "        /// The owner of every case of group {g} is registered with the office, \
                 suspended or not.\n        cases{g}_have_registered_owners: forall |id: CaseId| \
                 #![trigger cases{g}.has(id)]\n            cases{g}.has(id) ==> match cases{g}.at(id) \
                 {{\n                Checking(case) => {},\n                Deciding(case) => {},\n                \
                 Approved(case) => {},\n                Declined(case) => {},\n                \
                 Withdrawn(case) => {},\n                NotOpened => true,\n            }}\n            \
                 // A case whose owner the office does not know.\n            refuses {{\n                \
                 cases{g}: {{ CaseId(1) => Case{g}::Checking {{ owner: OwnerId(1), amount: \
                 Amount(500), attempts: Attempts(3) }} }},\n                rest: empty,\n            \
                 }},\n",
                registered("case.owner"),
                registered("case.owner"),
                registered("case.owner"),
                registered("case.owner"),
                registered("case.owner"),
            ));
            ghosts.push(format!("Case{g}"));
        }
        let mut depends = vec!["tied-values".to_string(), "hub".to_string(), krate.clone()];
        let mut uses = vec![
            "use hub::Registry;".to_string(),
            format!("use {snake}::{context};"),
            "use tied_values::*;".to_string(),
            "use trustbelt_macros::bounded_context;".to_string(),
        ];
        let (to, policies) = if k < contexts {
            let (next, next_crate) = part_name(k + 1);
            depends.push(next_crate.clone());
            uses.push(format!("use {}::{next};", next_crate.replace('-', "_")));
            invariants.push_str(&format!(
                "        /// The owner of every case of group {last} waiting or approved has their \
                 inbox in part {} open,\n        /// which the record of the case will be handed \
                 to.\n        cases{last}_have_their_inbox_open: forall |id: CaseId| #![trigger \
                 cases{last}.has(id)]\n            cases{last}.has(id) ==> match cases{last}.at(id) \
                 {{\n                Checking(case) => {},\n                Deciding(case) => {},\n                \
                 Approved(case) => {},\n                NotOpened | Declined | Withdrawn => true,\n            \
                 }}\n            // A case whose owner has no inbox open.\n            refuses {{\n                \
                 cases{last}: {{ CaseId(1) => Case{last}::Checking {{ owner: OwnerId(1), amount: \
                 Amount(500), attempts: Attempts(3) }} }},\n                rest: empty,\n            \
                 }},\n        /// The owner of every task of group {last} has their inbox in part {} \
                 open, which the\n        /// record the task enters is handed to.\n        \
                 tasks{last}_have_their_inbox_open: forall |id: CaseId| #![trigger \
                 tasks{last}.has(id)]\n            tasks{last}.has(id) ==> match tasks{last}.at(id) \
                 {{\n                Running(task) => {},\n                Finished(task) => {},\n                \
                 NotStarted => true,\n            }}\n            // A task whose owner has no inbox \
                 open.\n            refuses {{\n                tasks{last}: {{ CaseId(1) => \
                 Task{last}::Running {{ owner: OwnerId(1), amount: Amount(500), steps: Steps(0) }} \
                 }},\n                rest: empty,\n            }},\n",
                k + 1,
                open_inbox("case.owner"),
                open_inbox("case.owner"),
                open_inbox("case.owner"),
                k + 1,
                open_inbox("task.owner"),
                open_inbox("task.owner"),
            ));
            ghosts.push(format!("Task{last}"));
            (
                format!("{next}, Registry"),
                format!(
                    "    policies {{\n        Record{last}(id) {{\n            \
                     EnterRecord{last}::Entered {{ owner }} => now Deliver{next_first}(owner) {{ \
                     case: id }};\n        }}\n    }}\n"
                ),
            )
        } else {
            ("Registry".to_string(), "    policies: none,\n".to_string())
        };
        for name in &ghosts {
            let module = if name.starts_with("Task") {
                "task"
            } else {
                "case"
            };
            let group = name.trim_start_matches(|c: char| c.is_alphabetic());
            let state = if module == "task" {
                format!("RunningTask{group}")
            } else {
                format!("CheckingCase{group}")
            };
            uses.push(format!(
                "#[cfg(verus_only)]\nuse {snake}::group{group}::{module}::{{{state}, {name}}};"
            ));
        }
        uses.sort_by_key(|line| line.trim_start_matches("#[cfg(verus_only)]\n").to_string());
        let about = if k < contexts {
            format!(
                "//! The tie of part {k}: the standing of the owner of each case it opens, which \
                 the hub holds, and\n//! the inbox open in part {} of the owner of each case of \
                 its last group, which the record\n//! of the case is handed to.\n",
                k + 1
            )
        } else {
            format!(
                "//! The tie of part {k}: the standing of the owner of each case it opens, which \
                 the hub holds.\n"
            )
        };
        let lib = format!(
            "{about}\n{}\n\nbounded_context! {{\n    /// What ties part {k} to the contexts after \
             it.\n    tie of {context} to {to};\n\n    facts {{\n{facts}    }}\n\n{policies}\n    \
             invariants {{\n{invariants}    }}\n\n    proofs: none,\n}}\n",
            uses.join("\n")
        );
        write(root.join(&tie_crate).join("src/lib.rs"), lib)?;
        write(
            root.join(&tie_crate).join("Cargo.toml"),
            tied_manifest(
                &tie_crate,
                &format!("The tie of part {k} of the tied domain"),
                &depends,
            ),
        )?;
    }
    // The whole: each context tied by its tie, the hub last, and one theorem of what two ties
    // give together.
    let mut rows = String::new();
    let mut uses = vec![
        "use hub::Registry;".to_string(),
        "use trustbelt_macros::bounded_context;".to_string(),
        "#[cfg(verus_only)]\nuse tied_values::CaseId;".to_string(),
        "#[cfg(verus_only)]\nuse trustbelt_domain::context::BoundedContext;".to_string(),
        "use vstd::prelude::*;".to_string(),
    ];
    let mut depends = vec!["hub".to_string(), "tied-values".to_string()];
    for k in 1..=contexts {
        let (context, krate) = part_name(k);
        rows.push_str(&format!("        {context} tied by {context}Tie,\n"));
        uses.push(format!("use {}::{context};", krate.replace('-', "_")));
        uses.push(format!("use tie_{k:02}::{context}Tie;"));
        depends.push(krate);
        depends.push(format!("tie-{k:02}"));
    }
    uses.sort_by_key(|line| line.trim_start_matches("#[cfg(verus_only)]\n").to_string());
    let last = groups_of(1).last().unwrap_or(1);
    let next_first = groups_of(2).next().unwrap_or(1);
    let whole = format!(
        "//! The tied domain as one bounded context: {contexts} contexts of some {} commands each \
         and the hub,\n//! joined in order, each tied to the next and to the hub; and a theorem of \
         the whole, by hand.\n\n{}\n\nbounded_context! {{\n    /// The office: every part, and the \
         registry of owners, as one bounded context.\n    Office joins {{\n{rows}        \
         Registry,\n    }}\n    theorems {{\n        \
         lemma_every_task_of_the_first_part_has_its_inbox_open,\n    }}\n}}\n\nverus! {{\n\n\
         /// What the tie of the first part says of the whole: the owner of every task running in \
         its last\n/// group has their inbox in the second part open, so that the record the \
         task enters is handed\n/// to it.\npub proof fn \
         lemma_every_task_of_the_first_part_has_its_inbox_open(whole: Office, id: CaseId)\n    \
         requires\n        whole.sound(),\n        whole.left.tasks{last}.contains_key(id),\n        \
         whole.left.tasks{last}[id] is Running,\n    ensures\n        \
         whole.right.left.inbox{next_first}.contains_key(whole.left.tasks{last}[id]->Running_0.owner),\n        \
         whole.right.left.inbox{next_first}[whole.left.tasks{last}[id]->Running_0.owner] is \
         Open,\n{{\n}}\n\n}} // verus!\n",
        TIED_GROUPS * PER_GROUP,
        uses.join("\n")
    );
    write(root.join("whole/src/lib.rs"), whole)?;
    write(
        root.join("whole/Cargo.toml"),
        tied_manifest("whole", "The tied domain as one bounded context", &depends),
    )?;
    crates.push("whole".to_string());
    // The workspace holds them, beside the repository's own crates.
    let manifest = dir.join("Cargo.toml");
    let text = std::fs::read_to_string(&manifest)?;
    let kept: String = text
        .lines()
        .map(|line| {
            if line.starts_with("members = [") {
                let mut members: Vec<String> = line
                    .trim_start_matches("members = [")
                    .trim_end_matches(']')
                    .split(", ")
                    .map(str::to_string)
                    .filter(|m| !m.starts_with(&format!("\"{TIED}/")))
                    .collect();
                members.extend(crates.iter().map(|c| format!("\"{TIED}/{c}\"")));
                format!("members = [{}]", members.join(", "))
            } else {
                line.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(&manifest, format!("{kept}\n"))?;
    Ok(crates)
}

/// The files of group `g` of a context of the tied domain: the scale generator's, with the
/// standing of the owner a fact the tie states; where the group is the first of a context after
/// the first, the inboxes of the owners, which the records of the context before hand their notes
/// to; and where the group is the last of a context before the last, whether the inbox of the
/// owner opening a case stands open there, another fact the tie states.
fn group_files(
    g: usize,
    context: &str,
    has_inbox: bool,
    hands_on: bool,
) -> Result<Vec<(&'static str, String)>> {
    let mut case = CASE.to_string();
    let (fields, sent) = if hands_on {
        (
            "owner_cases: OwnerCases from facts, standing: Standing from facts, handed: Handed from facts }",
            ", standing: Standing::Active, handed: Handed::Open }",
        )
    } else {
        (
            "owner_cases: OwnerCases from facts, standing: Standing from facts }",
            ", standing: Standing::Active }",
        )
    };
    case = swap(&case, "owner_cases: OwnerCases from facts }", fields)?;
    let mut errors = "        /// An owner has one case checked at a time.\n        OwnerHasOne,\n        /// Only an owner in good standing opens a case.\n        OwnerNotActive,\n".to_string();
    let mut rejects = "            else if command.owner_cases == OwnerCases::HasOne { reject OwnerHasOne }\n            else if command.standing == Standing::NotActive { reject OwnerNotActive }\n".to_string();
    if hands_on {
        errors.push_str(
            "        /// A case is opened only for an owner whose inbox the record of the case is \
             handed to\n        /// stands open.\n        InboxClosed,\n",
        );
        rejects.push_str(
            "            else if command.handed == Handed::Closed { reject InboxClosed }\n",
        );
    }
    case = swap(
        &case,
        "        /// An owner has one case checked at a time.\n        OwnerHasOne,\n",
        &errors,
    )?;
    case = swap(
        &case,
        "            else if command.owner_cases == OwnerCases::HasOne { reject OwnerHasOne }\n",
        &rejects,
    )?;
    case = case.replace(
        "owner_cases: OwnerCases::HasNone }",
        &format!("owner_cases: OwnerCases::HasNone{sent}"),
    );
    case = case.replace(
        "owner_cases: OwnerCases::HasOne }",
        &format!("owner_cases: OwnerCases::HasOne{sent}"),
    );
    let mut refused = "        reject OwnerNotActive: given NotOpened, when OpenCase@ { owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasNone, standing: Standing::NotActive".to_string();
    refused.push_str(if hands_on {
        ", handed: Handed::Open };\n"
    } else {
        " };\n"
    });
    if hands_on {
        refused.push_str("        reject InboxClosed:    given NotOpened, when OpenCase@ { owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasNone, standing: Standing::Active, handed: Handed::Closed };\n");
    }
    let held = format!(
        "        reject OwnerHasOne:   given NotOpened, when OpenCase@ {{ owner: OwnerId(1), amount: Amount(500), owner_cases: OwnerCases::HasOne{sent};\n"
    );
    case = swap(&case, &held, &format!("{held}{refused}"))?;
    case = swap(
        &case,
        "        /// Whether the owner has a case being checked, as the command says: the fact walks every\n        /// case of the group.\n",
        if hands_on {
            "        /// Whether the owner has a case being checked, as the command says: the fact walks every\n        /// case of the group; whether the owner is in good standing, and whether their inbox in the\n        /// part after stands open, which the tie states.\n"
        } else {
            "        /// Whether the owner has a case being checked, as the command says: the fact walks every\n        /// case of the group; and whether the owner is in good standing, which the tie states.\n"
        },
    )?;
    case = swap(
        &case,
        "                NotOpened | Deciding | Approved | Declined | Withdrawn => false,\n            }),\n            shown by",
        "                NotOpened | Deciding | Approved | Declined | Withdrawn => false,\n            }) and tied,\n            shown by",
    )?;
    let scenarios = SCENARIOS.replace(
        "owner_cases: OwnerCases::HasNone }",
        &format!("owner_cases: OwnerCases::HasNone{sent}"),
    );
    let values = "use tied_values::*;\n";
    let with_values = |text: &str| -> String {
        text.replacen(
            "use trustbelt_macros::",
            &format!("{values}use trustbelt_macros::"),
            1,
        )
    };
    let at = |text: &str| -> String {
        let hidden =
            "    hide(<Office as BoundedContext>::step);\n    broadcast use group_context;\n";
        text.replace("HIDDEN_STEP\n", hidden)
            .replace("verus_by_hand!", "verus!")
            .replace('@', &g.to_string())
            .replace("Office", context)
    };
    let mut module = GROUP.to_string();
    let mut files = vec![
        ("case", at(&with_values(&case))),
        ("task", at(&with_values(TASK))),
        ("record", at(&with_values(RECORD))),
        // A scenario is proved and erased from the plain build, and the values with it.
        (
            "scenarios",
            at(&scenarios.replacen(
                "use trustbelt_macros::",
                "#[cfg(verus_only)]\nuse tied_values::*;\nuse trustbelt_macros::",
                1,
            )),
        ),
    ];
    if has_inbox {
        module = swap(
            &module,
            "pub mod case;\n",
            "pub mod case;\npub mod inbox;\n",
        )?;
        files.push(("inbox", at(&with_values(INBOX))));
    }
    files.push(("mod", at(&module)));
    Ok(files)
}

/// The inbox of each owner in group @: staff open it, and each record entered for the owner in
/// the context before hands it a note, an entry its context opens where the inbox stands open.
const INBOX: &str = r#"//! The inboxes of group @, one an owner: staff open it, and each record entered for its owner
//! in the part before hands it a note in the same unit of work.

use trustbelt_macros::{aggregate, bounded_context, command, scenario};

aggregate! {
    /// The inbox of an owner in group @: opened by staff, and counting the notes handed to it.
    Inbox@ {
        /// Not opened yet: the inbox before its first event.
        NotOpened,
        /// Open, with the notes handed to it.
        Open { notes: Notes }
            invariant notes <= Notes::MOST
            // More notes than are counted.
            refuses { notes: Notes(2000000) },
    }
    handles: CreateInbox@, Deliver@,
    initial: NotOpened,
    terminal: none,
    may become {
        NotOpened => itself | Open,
        // An open inbox stays open, and no note handed to it is taken back.
        Open(before) => itself(after): before.notes <= after.notes,
    }
}

command! {
    /// A member of staff opens the inbox of an owner. `by` is who opens it.
    CreateInbox@ { by: StaffId } creates Inbox@;

    events {
        /// The inbox is created open, with no note yet.
        Created { by: StaffId }: NotOpened => Open { notes: Notes::NONE },
    }
    errors: none,

    decide {
        NotOpened => Created { by: command.by },
    }

    examples {
        Created: given NotOpened, when CreateInbox@ { by: StaffId(2) };
    }
}

command! {
    /// Hands the inbox of an owner the note of a record entered for them in the part before: of
    /// which case. Only the policy of that record issues it, in the same unit of work, and only
    /// where the inbox stands open.
    Deliver@ { case: CaseId } changes Inbox@;

    events {
        /// The note is handed over: one more.
        Delivered { case: CaseId }: Open(inbox) => Open { notes: inbox.notes.one_more() },
    }
    errors: none,

    decide {
        Open => Delivered { case: command.case },
    }

    examples {
        Delivered: given Open { notes: Notes(0) }, when Deliver@ { case: CaseId(7) };
    }
}

bounded_context! {
    /// What the office does with the inboxes of group @: staff open them, and the records entered
    /// in the part before hand them their notes at once.
    part inbox@ of Office;

    commands {
        external CreateInbox@(id) creates inbox@, sent by Staff(command.by), facts: none,
            shown by opening_inbox@;
        internal Deliver@(id) on inbox@;
    }

    waiting {
        Inbox@(id) {
            Open => nothing;
        }
    }

    policies {
        Inbox@(id) {
            CreateInbox@::Created => nothing;
            Deliver@::Delivered => nothing;
        }
    }
}

scenario! {
    /// Staff open the inbox of owner one.
    opening_inbox@ {
        given: initial,
        when: Staff(StaffId(2)) sends CreateInbox@(OwnerId(1)) { by: StaffId(2) },
        then: Office {
            inbox@: { OwnerId(1) => Inbox@::Open { notes: Notes(0) } },
        },
        events: [Inbox@(OwnerId(1)): CreateInbox@::Created { by: StaffId(2) }],
        outside: [],
        reply: Done,
    }
}
"#;

/// The hub of the tied domain: the owners the office knows, whom staff register, suspend and
/// take back, and what it opens to the contexts tied to it: its table of owners, and the question
/// whether an owner is in good standing, which every context's fact asks.
const HUB: &str = r#"//! The hub of the tied domain: the owners the office knows, whom staff register, suspend and
//! take back. Every other context states a fact of this table through its tie, asking the question
//! the registry opens: an owner in good standing opens cases.

use tied_values::*;
use trustbelt_domain::table::Table;
use trustbelt_macros::{aggregate, bounded_context, command, scenario};
use vstd::prelude::*;

aggregate! {
    /// An owner of cases, as the office knows them: registered by staff, who may suspend them and
    /// take them back.
    Owner {
        /// Not registered: the office knows nothing of this owner.
        NotRegistered,
        /// Registered and in good standing: may open cases.
        Active { by: StaffId },
        /// Suspended by staff: opens no case until taken back.
        Suspended { by: StaffId },
    }
    handles: RegisterOwner, SuspendOwner, ReinstateOwner,
    initial: NotRegistered,
    terminal: none,
    may become {
        NotRegistered => itself | Active | Suspended,
        Active => itself | Suspended,
        Suspended => itself | Active,
    }
}

command! {
    /// A member of staff registers an owner. `by` is who registers them.
    RegisterOwner { by: StaffId } creates Owner;

    events {
        /// The owner is registered, in good standing.
        Registered { by: StaffId }: NotRegistered => Active { by },
    }
    errors: none,

    decide {
        NotRegistered => Registered { by: command.by },
    }

    examples {
        Registered: given NotRegistered, when RegisterOwner { by: StaffId(2) };
    }
}

command! {
    /// A member of staff suspends an owner in good standing. `by` is who suspends them.
    SuspendOwner { by: StaffId } changes Owner;

    events {
        /// The owner is suspended.
        Suspended { by: StaffId }: Active => Suspended { by },
    }
    errors {
        /// Only an owner in good standing is suspended.
        NotInGoodStanding,
    }

    decide {
        Active => Suspended { by: command.by },
        Suspended => reject NotInGoodStanding,
    }

    examples {
        Suspended:                given Active { by: StaffId(2) }, when SuspendOwner { by: StaffId(2) };
        reject NotInGoodStanding: given Suspended { by: StaffId(2) }, when SuspendOwner { by: StaffId(2) };
    }
}

command! {
    /// A member of staff takes a suspended owner back. `by` is who takes them back.
    ReinstateOwner { by: StaffId } changes Owner;

    events {
        /// The owner is in good standing again.
        Reinstated { by: StaffId }: Suspended => Active { by },
    }
    errors {
        /// Only a suspended owner is taken back.
        NotSuspended,
    }

    decide {
        Suspended => Reinstated { by: command.by },
        Active => reject NotSuspended,
    }

    examples {
        Reinstated:          given Suspended { by: StaffId(2) }, when ReinstateOwner { by: StaffId(2) };
        reject NotSuspended: given Active { by: StaffId(2) }, when ReinstateOwner { by: StaffId(2) };
    }
}

bounded_context! {
    /// The registry: every owner the office knows, by their number.
    Registry {
        owners: Owner by OwnerId,
    }

    actors {
        /// A signed-in member of staff: the member they are signed in as.
        Staff(StaffId),
    }

    commands {
        external RegisterOwner(id) creates owners, sent by Staff(command.by), facts: none,
            shown by registering_an_owner;
        external SuspendOwner(id) on owners, sent by Staff(command.by), facts: none,
            shown by suspending_an_owner;
        external ReinstateOwner(id) on owners, sent by Staff(command.by), facts: none,
            shown by taking_an_owner_back;
    }

    requests {
        /// Tell an owner where they stand with the office.
        TellStanding(OwnerId), answered by nothing;
    }

    waiting {
        Owner(id) {
            Active | Suspended => nothing;
        }
    }

    policies {
        Owner(id) {
            RegisterOwner::Registered => outside TellStanding(id);
            SuspendOwner::Suspended => outside TellStanding(id);
            ReinstateOwner::Reinstated => outside TellStanding(id);
        }
    }

    invariants: none,

    open {
        tables: owners,
        questions {
            /// Whether an owner is registered and in good standing.
            spec_in_good_standing(owners, owner: OwnerId);
        }
        entries: none,
        stage: after registering_an_owner,
        stands: match owners.get(OwnerId(1)) {
            Some(Active) => true,
            Some(NotRegistered) | Some(Suspended) | None => false,
        },
    }
}

scenario! {
    /// Staff register owner one, who is told.
    registering_an_owner {
        given: initial,
        when: Staff(StaffId(2)) sends RegisterOwner(OwnerId(1)) { by: StaffId(2) },
        then: Registry {
            owners: { OwnerId(1) => Owner::Active { by: StaffId(2) } },
        },
        events: [Owner(OwnerId(1)): RegisterOwner::Registered { by: StaffId(2) }],
        outside: [TellStanding(OwnerId(1))],
        reply: Done,
    }
}

scenario! {
    /// Staff suspend owner one, who is told.
    suspending_an_owner {
        given: after registering_an_owner,
        when: Staff(StaffId(2)) sends SuspendOwner(OwnerId(1)) { by: StaffId(2) },
        then: Registry {
            owners: { OwnerId(1) => Owner::Suspended { by: StaffId(2) } },
        },
        events: [Owner(OwnerId(1)): SuspendOwner::Suspended { by: StaffId(2) }],
        outside: [TellStanding(OwnerId(1))],
        reply: Done,
    }
}

scenario! {
    /// Staff take owner one back, who is told.
    taking_an_owner_back {
        given: after suspending_an_owner,
        when: Staff(StaffId(2)) sends ReinstateOwner(OwnerId(1)) { by: StaffId(2) },
        then: Registry {
            owners: { OwnerId(1) => Owner::Active { by: StaffId(2) } },
        },
        events: [Owner(OwnerId(1)): ReinstateOwner::Reinstated { by: StaffId(2) }],
        outside: [TellStanding(OwnerId(1))],
        reply: Done,
    }
}

verus! {

/// Whether `owner` is in good standing: stored among `owners`, and active.
pub open spec fn spec_in_good_standing(owners: Map<OwnerId, Owner>, owner: OwnerId) -> bool {
    owners.contains_key(owner) && owners[owner] is Active
}

/// The code of `spec_in_good_standing`, over the owners held in memory, which the port that holds
/// the owners in memory answers the question with.
pub fn in_good_standing(owners: &Table<OwnerId, Owner>, owner: OwnerId) -> (out: bool)
    ensures
        out == spec_in_good_standing(owners@, owner),
{
    match owners.get(&owner) {
        Some(found) => match *found {
            Owner::NotRegistered => false,
            Owner::Active(_) => true,
            Owner::Suspended(_) => false,
        },
        None => false,
    }
}

} // verus!
"#;

/// Writes the tied domain of `TRUSTBELT_TIED` contexts (9 for 289 commands, 32 for 1,025) into
/// the copy `TRUSTBELT_SCALE_COPY` names, with its imports and its documents, and
/// proves nothing: for `trustbelt verify` under a cap of memory, as its header says.
#[test]
#[ignore = "writes a generated tied domain into a kept copy of the repository"]
fn generate_tied_only() -> Result<()> {
    if std::env::var_os("TRUSTBELT_SCALE_COPY").is_none() {
        return Err("TRUSTBELT_SCALE_COPY names the copy to write into".into());
    }
    let contexts: usize = std::env::var("TRUSTBELT_TIED")?.trim().parse()?;
    if contexts < 2 {
        return Err("TRUSTBELT_TIED takes two contexts or more".into());
    }
    let copy = tied_copy()?;
    let dir = copy.path();
    let crates = generate_tied(dir, contexts)?;
    passed("trustbelt fmt", trustbelt(dir, &["fmt"])?)?;
    ghost_values(dir, &crates)?;
    passed("trustbelt fmt", trustbelt(dir, &["fmt"])?)?;
    for krate in &crates {
        passed(
            "trustbelt document --write",
            trustbelt(dir, &["document", "-p", krate, "--write"])?,
        )?;
    }
    Ok(())
}
