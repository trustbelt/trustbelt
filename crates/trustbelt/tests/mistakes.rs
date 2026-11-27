//! The matrix of an author's mistakes through the binary: each row of the table
//! (`tests/matrix/mod.rs`) a gate other than `rules` stops, and the first row of each rule, is
//! made in a copy of the repository, the document is written again (as the gate `document` asks
//! of an author before anything after it speaks), `trustbelt check -p <example>` is run, and the
//! copy is put back; its first message is the one the table says, at its line, and the one
//! `tests/mistakes.txt` keeps whole. The rows the gate `rules` stops are all read in-process too
//! (`known_tests` in `src/rules.rs`). The rows the rules or the format stop need nothing built, and
//! are spread over copies of their own; those the compiler or Verus stops share a warm copy that
//! builds (`tests/copies/mod.rs`), and those Verus stops are made several at a time, in batches
//! whose messages do not hide each other, so that Verus runs a few times only. The test needs the
//! pinned Verus from `trustbelt setup`, and reads the repository this crate is developed in, so it
//! is left out of the published package.

mod copies;
mod matrix;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use copies::repository;
use matrix::{Gate, LATER, MISTAKES, Mistake, Taught, line_of, spaced};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// What a run of the tool may change besides the edits, and is put back after each mistake: the
/// lock file, and the document of each example, its index and every file in `DOMAIN/`.
const WRITTEN: [&str; 4] = [
    "Cargo.lock",
    "example/shop/domain/DOMAIN.md",
    "example/grammar/domain/DOMAIN.md",
    "example/lender/domain/DOMAIN.md",
];

/// The directories of the examples' documents that hold the file of each aggregate.
const AGGREGATES: [&str; 3] = [
    "example/shop/domain/DOMAIN",
    "example/grammar/domain/DOMAIN",
    "example/lender/domain/DOMAIN",
];

/// Every file of the directories of `AGGREGATES` in `copy`.
fn aggregate_files(copy: &Path) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    for dir in AGGREGATES {
        for entry in std::fs::read_dir(copy.join(dir))? {
            files.push(entry?.path());
        }
    }
    Ok(files)
}

/// How many copies of their own the rows the rules or the format stop are spread over.
const WORKERS: usize = 3;

/// Rules that hold for a domain crate and that no mistake of an author reaches: they read what a
/// block becomes, which the author does not write (the rule `blocks` refuses it written by hand).
const UNREACHED: &[&str] = &["unstated"];

/// `trustbelt` in `dir` with these arguments: what it printed, its standard output first.
fn trustbelt(dir: &Path, args: &[&str]) -> Result<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(dir)
        .args(args)
        .output()?;
    Ok(format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    ))
}

/// One message the tool printed: how it begins, the file and line it stands at, and its text.
#[derive(Debug, Clone)]
struct Message {
    by: String,
    file: String,
    line: usize,
    text: String,
}

/// The findings the gate `rules` printed, in order.
fn findings(printed: &str) -> Vec<Message> {
    let mut found: Vec<Message> = Vec::new();
    let start = printed
        .lines()
        .position(|line| line.starts_with("check: [2/6] rules"));
    for line in printed.lines().skip(start.map_or(usize::MAX, |s| s + 1)) {
        if line.starts_with("check: ") {
            break;
        }
        if line.starts_with("rules: ") {
            continue;
        }
        let parsed = line.split_once(": ").and_then(|(rule, rest)| {
            let (file, rest) = rest.split_once(':')?;
            let (number, text) = rest.split_once(": ")?;
            let rule_ok = !rule.is_empty() && rule.chars().all(|c| c.is_ascii_lowercase());
            let number: usize = number.parse().ok()?;
            rule_ok.then(|| Message {
                by: rule.to_string(),
                file: file.to_string(),
                line: number,
                text: text.to_string(),
            })
        });
        match (parsed, found.last_mut()) {
            (Some(message), _) => found.push(message),
            (None, Some(last)) => {
                last.text.push('\n');
                last.text.push_str(line);
            }
            (None, None) => {}
        }
    }
    found
}

/// The errors the compiler, Verus or rustfmt printed, in order: each from its first line to the
/// blank line after it, at the first place it points to, relative to the copy.
fn errors(printed: &str, copy: &Path) -> Vec<Message> {
    let prefix = format!("{}/", copy.display());
    let lines: Vec<&str> = printed.lines().collect();
    let mut found = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let error = line.starts_with("error")
            && !line.starts_with("error: could not compile")
            && !line.starts_with("error: aborting");
        if !error {
            continue;
        }
        let mut text = line.to_string();
        let mut place: Option<(String, usize)> = None;
        for next in lines.iter().skip(index + 1) {
            if next.trim().is_empty() {
                break;
            }
            text.push('\n');
            text.push_str(next);
            if place.is_none()
                && let Some(at) = next.trim().strip_prefix("--> ")
            {
                let at = at.strip_prefix(&prefix).unwrap_or(at);
                let mut parts = at.split(':');
                if let (Some(file), Some(number)) = (parts.next(), parts.next()) {
                    place = number.parse().ok().map(|n| (file.to_string(), n));
                }
            }
        }
        let (file, number) = place.unwrap_or_default();
        found.push(Message {
            by: line.split(':').next().unwrap_or_default().to_string(),
            file,
            line: number,
            text,
        });
    }
    found
}

/// What the gate `format` printed in the tool's words, in order, before rustfmt speaks: a file
/// that does not parse, `unparsed: <file>:<line>: ..`, and the imports of a domain crate, `fmt:
/// <file>:<line>: ..`.
fn imports_told(printed: &str, copy: &Path) -> Vec<Message> {
    let prefix = format!("{}/", copy.display());
    printed
        .lines()
        .filter_map(|line| {
            let (by, rest) = line.split_once(": ")?;
            if by != "fmt" && by != "unparsed" {
                return None;
            }
            let rest = rest.strip_prefix(&prefix).unwrap_or(rest);
            let mut parts = rest.splitn(3, ':');
            let (file, number, _) = (parts.next()?, parts.next()?, parts.next()?);
            Some(Message {
                by: by.to_string(),
                file: file.to_string(),
                line: number.parse().ok()?,
                text: line.to_string(),
            })
        })
        .collect()
}

/// The gate `check` stopped at, from what it printed.
fn stopped(printed: &str) -> Option<&str> {
    printed
        .lines()
        .find_map(|line| line.strip_prefix("check: FAILED at "))
        .and_then(|rest| rest.split(':').next())
}

/// Makes the edits of `mistakes` in `copy`, writes the document, runs `command` (`check` or
/// `verify`) on their example, and puts the copy back: what it printed, and the texts of the
/// edited files as the edits left them.
fn run(
    copy: &Path,
    mistakes: &[&Mistake],
    command: &str,
) -> Result<(String, Vec<(&'static str, String)>)> {
    let package = mistakes[0].example.package();
    let mut kept: Vec<(PathBuf, Vec<u8>)> = Vec::new();
    for file in WRITTEN {
        let path = copy.join(file);
        kept.push((path.clone(), std::fs::read(&path)?));
    }
    for path in aggregate_files(copy)? {
        let bytes = std::fs::read(&path)?;
        kept.push((path, bytes));
    }
    let mut texts: Vec<(&'static str, String)> = Vec::new();
    for edit in mistakes.iter().flat_map(|m| m.edits.iter()) {
        if !texts.iter().any(|(file, _)| *file == edit.file) {
            let path = copy.join(edit.file);
            kept.push((path.clone(), std::fs::read(&path)?));
            texts.push((edit.file, std::fs::read_to_string(&path)?));
        }
        let text = &mut texts
            .iter_mut()
            .find(|(file, _)| *file == edit.file)
            .ok_or("no text")?
            .1;
        if text.matches(edit.old).count() != 1 {
            return Err(format!(
                "{} no longer holds exactly once the text this mistake changes:\n{}\nbring the \
                 mistake in line with the example",
                edit.file, edit.old
            )
            .into());
        }
        *text = text.replacen(edit.old, edit.new, 1);
    }
    for (file, text) in &texts {
        std::fs::write(copy.join(file), text)?;
    }
    let printed = trustbelt(copy, &["document", "-p", package, "--write"])
        .and_then(|_| trustbelt(copy, &[command, "-p", package]));
    for path in aggregate_files(copy)? {
        if !kept.iter().any(|(kept, _)| *kept == path) {
            std::fs::remove_file(&path)?;
        }
    }
    for (path, bytes) in &kept {
        std::fs::write(path, bytes)?;
    }
    Ok((printed?, texts))
}

/// What one mistake met: the first message, and what is wrong with it against the matrix.
struct Met {
    mistake: &'static Mistake,
    first: Option<Message>,
    printed: String,
    wrong: Vec<String>,
}

/// Whether `message` stands where `mistake` says, at its place in `texts`, and begins as it says;
/// what is wrong if not. What it says is held against `tests/mistakes.txt`.
fn held(mistake: &Mistake, message: &Message, texts: &[(&'static str, String)]) -> Vec<String> {
    let mut wrong = Vec::new();
    let (file, _, _) = mistake.at;
    let text = texts
        .iter()
        .find(|(edited, _)| *edited == file)
        .map(|(_, text)| text.clone())
        .or_else(|| std::fs::read_to_string(repository().join(file)).ok())
        .unwrap_or_default();
    match line_of(&text, mistake.at) {
        Some(line) if message.file == file && message.line == line => {}
        Some(line) => wrong.push(format!(
            "it stands at {}:{}, not at {file}:{line}",
            message.file, message.line
        )),
        None => wrong.push(format!(
            "`{}` (after `{}`) is not a line of {file} once the edits are made",
            mistake.at.2, mistake.at.1
        )),
    }
    if message.by != mistake.by {
        wrong.push(format!("it is `{}`, not `{}`", message.by, mistake.by));
    }
    wrong
}

/// What `tests/mistakes.txt` keeps of a message: a finding of a rule whole, the first line of an
/// error, each with runs of white space as one space and without the copy's directory.
fn words(gate: Gate, message: &Message, copy: &Path) -> String {
    let text = match gate {
        Gate::Rules => message.text.clone(),
        Gate::Format | Gate::Clippy | Gate::Verify(_) => {
            message.text.lines().next().unwrap_or_default().to_string()
        }
    };
    spaced(&text).replace(&format!("{}/", copy.display()), "")
}

/// Makes each of `mistakes` in `copy`, one at a time.
fn each(copy: &Path, mistakes: &[&'static Mistake]) -> Vec<Met> {
    mistakes
        .iter()
        .map(|mistake| match run(copy, &[mistake], "check") {
            Err(error) => Met {
                mistake,
                first: None,
                printed: String::new(),
                wrong: vec![error.to_string()],
            },
            Ok((printed, texts)) => {
                let mut wrong = Vec::new();
                let gate = stopped(&printed);
                if gate != Some(mistake.gate.name()) {
                    wrong.push(format!(
                        "`check` stops at {}, not at `{}`",
                        gate.map_or("no gate".to_string(), |g| format!("`{g}`")),
                        mistake.gate.name()
                    ));
                }
                let first = match mistake.gate {
                    Gate::Rules => findings(&printed).into_iter().next(),
                    Gate::Format => imports_told(&printed, copy)
                        .into_iter()
                        .next()
                        .or_else(|| errors(&printed, copy).into_iter().next()),
                    Gate::Clippy | Gate::Verify(_) => errors(&printed, copy).into_iter().next(),
                };
                match &first {
                    Some(message) if wrong.is_empty() => {
                        wrong.extend(held(mistake, message, &texts));
                    }
                    Some(_) => {}
                    None => wrong.push("no message".to_string()),
                }
                Met {
                    mistake,
                    first,
                    printed,
                    wrong,
                }
            }
        })
        .collect()
}

/// Makes the mistakes of each batch Verus stops together in `copy`, one batch at a time: each
/// mistake's message is an error of the batch at its line; of several there, the one
/// `tests/mistakes.txt` keeps.
fn batches(copy: &Path, mistakes: &[&'static Mistake]) -> Vec<Met> {
    let kept = matrix::kept(Path::new(env!("CARGO_MANIFEST_DIR")));
    let mut numbers: Vec<u8> = mistakes.iter().filter_map(|m| m.gate.batch()).collect();
    numbers.sort_unstable();
    numbers.dedup();
    let mut met = Vec::new();
    for number in numbers {
        let batch: Vec<&'static Mistake> = mistakes
            .iter()
            .filter(|m| m.gate.batch() == Some(number))
            .copied()
            .collect();
        let (printed, texts) = match run(copy, &batch, "check") {
            Ok(done) => done,
            Err(error) => {
                met.extend(batch.iter().map(|mistake| Met {
                    mistake,
                    first: None,
                    printed: String::new(),
                    wrong: vec![error.to_string()],
                }));
                continue;
            }
        };
        let gate = stopped(&printed);
        let errors = errors(&printed, copy);
        for mistake in batch {
            let mut wrong = Vec::new();
            if gate != Some("verify") {
                wrong.push(format!(
                    "`check` stops at {}, not at `verify`",
                    gate.map_or("no gate".to_string(), |g| format!("`{g}`"))
                ));
            }
            let (file, _, _) = mistake.at;
            let line = texts
                .iter()
                .find(|(edited, _)| *edited == file)
                .and_then(|(_, text)| line_of(text, mistake.at));
            let here: Vec<&Message> = errors
                .iter()
                .filter(|error| error.file == file && Some(error.line) == line)
                .collect();
            let kept_words = kept
                .iter()
                .find(|(name, _)| name == mistake.name)
                .map(|(_, words)| words.as_str());
            let first = here
                .iter()
                .find(|error| Some(words(mistake.gate, error, copy).as_str()) == kept_words)
                .or(here.first())
                .map(|error| (*error).clone());
            match &first {
                Some(message) if wrong.is_empty() => {
                    wrong.extend(held(mistake, message, &texts));
                }
                Some(_) => {}
                None => wrong.push(format!(
                    "no error of the batch stands at {file}:{}",
                    line.map_or("?".to_string(), |l| l.to_string())
                )),
            }
            met.push(Met {
                mistake,
                first,
                printed: printed.clone(),
                wrong,
            });
        }
    }
    met
}

/// The rules that hold for a domain crate, as `trustbelt docs rules` lists them.
fn domain_rules() -> Result<Vec<String>> {
    let printed = trustbelt(&repository(), &["rules"])?;
    let mut rules = Vec::new();
    let mut name: Option<&str> = None;
    for line in printed.lines() {
        if !line.starts_with(' ') && !line.is_empty() {
            name = Some(line.trim());
        } else if let (Some(rule), Some(kinds)) = (name, line.trim().strip_prefix("for:"))
            && kinds.split(',').any(|kind| kind.trim() == "domain")
        {
            rules.push(rule.to_string());
        }
    }
    Ok(rules)
}

/// `verify` alone runs the rules `check` runs, before Verus, and stops at a finding as the gate
/// `rules` does: a list in example data past its bound, which Verus would prove on its first
/// elements, is refused at the author's line, and Verus does not run.
#[test]
fn verify_alone_refuses_what_the_rules_of_check_refuse() -> Result<()> {
    let row = MISTAKES
        .iter()
        .find(|m| m.name == "command: a list past its bound in an example")
        .ok_or("no row of a list past its bound")?;
    assert_eq!((row.gate, row.by), (Gate::Rules, "literals"));
    let copy = copies::scratch()?;
    let (printed, texts) = run(copy.path(), &[row], "verify")?;
    let (file, _, _) = row.at;
    let line = texts
        .iter()
        .find(|(edited, _)| *edited == file)
        .and_then(|(_, text)| line_of(text, row.at))
        .ok_or("the row's line is not in the edited file")?;
    let finding = format!("literals: {file}:{line}: ");
    assert!(
        printed.lines().any(|l| l.starts_with(&finding)),
        "`verify` does not refuse at {file}:{line}:\n{printed}"
    );
    assert!(printed.contains("verify: refused: "), "{printed}");
    assert!(!printed.contains("verification results"), "{printed}");
    Ok(())
}

/// Every row of the matrix the binary runs is stopped by its gate, with its first message, at its
/// line. The matrix holds at least eighty rows, no name twice, and a row for each rule a domain
/// crate is held to.
#[test]
fn every_mistake_of_an_author_is_met_as_the_matrix_says() -> Result<()> {
    let started = Instant::now();
    assert!(
        MISTAKES.len() >= 80,
        "the matrix holds {} mistakes",
        MISTAKES.len()
    );
    let mut names: Vec<&str> = MISTAKES.iter().map(|m| m.name).collect();
    names.sort_unstable();
    let twice: Vec<&&str> = names
        .windows(2)
        .filter(|w| w[0] == w[1])
        .map(|w| &w[0])
        .collect();
    assert!(twice.is_empty(), "named twice: {twice:?}");
    for rule in domain_rules()? {
        let first = MISTAKES
            .iter()
            .any(|m| m.gate == Gate::Rules && m.by == rule);
        let second = LATER.iter().any(|later| later.rule == rule);
        assert!(
            first || second || UNREACHED.contains(&rule.as_str()),
            "no mistake of the matrix meets the rule `{rule}` first"
        );
    }

    let rows: Vec<&'static Mistake> = MISTAKES.iter().filter(|m| matrix::end_to_end(m)).collect();
    let built: Vec<&'static Mistake> = rows.iter().copied().filter(|m| m.gate.builds()).collect();
    let quick: Vec<&'static Mistake> = rows.iter().copied().filter(|m| !m.gate.builds()).collect();
    // The rows that build share the warm copy; the others are spread over copies of their own.
    let warm = copies::warm("shared")?;
    let scratch = (0..WORKERS)
        .map(|_| copies::scratch())
        .collect::<Result<Vec<_>>>()?;
    let mut met: Vec<Met> = std::thread::scope(|scope| {
        let built = &built;
        let first = warm.path();
        let mut running = vec![scope.spawn(move || {
            let (one, many): (Vec<&'static Mistake>, Vec<&'static Mistake>) =
                built.iter().partition(|m| m.gate.batch().is_none());
            let mut met = each(first, &one);
            met.extend(batches(first, &many));
            met
        })];
        for (index, copy) in scratch.iter().enumerate() {
            let share: Vec<&'static Mistake> =
                quick.iter().skip(index).step_by(WORKERS).copied().collect();
            running.push(scope.spawn(move || each(copy.path(), &share)));
        }
        running
            .into_iter()
            .flat_map(|handle| handle.join().unwrap_or_default())
            .collect()
    });
    assert_eq!(
        met.len(),
        rows.len(),
        "a copy stopped before all its mistakes were made"
    );
    met.sort_by_key(|m| MISTAKES.iter().position(|n| std::ptr::eq(n, m.mistake)));

    // The whole of each first message, against the file that keeps it.
    let mut paths: Vec<&Path> = scratch.iter().map(tempfile::TempDir::path).collect();
    paths.push(warm.path());
    let now: Vec<(&Mistake, String)> = met
        .iter()
        .map(|m| {
            let mut text = m
                .first
                .as_ref()
                .map(|first| words(m.mistake.gate, first, warm.path()))
                .unwrap_or_default();
            for copy in &paths {
                text = text.replace(&format!("{}/", copy.display()), "");
            }
            (m.mistake, text)
        })
        .collect();
    let mut wrong = matrix::against_kept(Path::new(env!("CARGO_MANIFEST_DIR")), &now);
    println!("the matrix of an author's mistakes, the rows the binary runs:");
    for m in &met {
        let first = m.first.as_ref().map_or(String::new(), |f| {
            let text = spaced(&f.text);
            let shown: String = text.chars().take(150).collect();
            format!("{} {}:{}: {shown}", f.by, f.file, f.line)
        });
        let mark = match m.mistake.taught {
            Taught::Yes => "taught ",
            Taught::NotYet => "NOT YET",
        };
        println!(
            "  {:<8} {mark} {}\n           {first}",
            m.mistake.gate.name(),
            m.mistake.name
        );
        if !m.wrong.is_empty() {
            wrong.push(format!(
                "{}: {}\n{}",
                m.mistake.name,
                m.wrong.join("; "),
                m.printed.lines().take(60).collect::<Vec<_>>().join("\n")
            ));
        }
    }
    let count = |gate: &str, taught: Taught| {
        MISTAKES
            .iter()
            .filter(|m| m.gate.name() == gate && m.taught == taught)
            .count()
    };
    println!(
        "{} mistakes in the matrix ({} run here), {} taught, {} not yet taught:",
        MISTAKES.len(),
        rows.len(),
        MISTAKES.iter().filter(|m| m.taught == Taught::Yes).count(),
        MISTAKES
            .iter()
            .filter(|m| m.taught == Taught::NotYet)
            .count()
    );
    for gate in ["format", "rules", "clippy", "verify"] {
        println!(
            "  {gate:<8} {} taught, {} not yet",
            count(gate, Taught::Yes),
            count(gate, Taught::NotYet)
        );
    }
    println!("in {} s", started.elapsed().as_secs());
    assert!(
        wrong.is_empty(),
        "{} mistakes are not met as the matrix says; bring the matrix in line with the tool, \
         or the tool with the matrix:\n\n{}",
        wrong.len(),
        wrong.join("\n\n")
    );
    Ok(())
}
