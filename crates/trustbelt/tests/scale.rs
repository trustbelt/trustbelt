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
//! ``` The tests read the repository this crate is developed in, so they are left out
//! of the published package.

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
