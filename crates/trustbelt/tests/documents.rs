//! What `docs/domain.md` and `docs/proofs.md` quote of the example domains, held to them: each
//! block of Rust a page says is from an example stands in that example as written, and the size
//! the page gives the shop is the shop's; the documents the tool carries, held to their one source
//! each; the skill's one page, `skills/trustbelt-domain/SKILL.md`; and every command `trustbelt
//! docs ..` written in the tool, its pages and the skill, each of which prints a page. Left out of
//! the published package: it names the example domains of this repository.
//!
//! For whoever changes a message of `docs/failures.md`: every message quoted after **Verus says**
//! stands between `` and ``, and each piece of it between the marks … is read by a test.
//! `each_message_the_page_of_failures_quotes_is_read_by_a_test` finds it in the files of
//! `READERS`, which make the mistake and read the message from a run of Verus or of the tool:
//! `examples.rs` (`a_waiting_state_whose_request_an_event_drops_does_not_verify`,
//! `a_meets_that_is_not_what_step_decides_on_does_not_verify`,
//! `a_step_that_changes_what_no_event_says_does_not_verify`); the matrix of an author's mistakes
//! (`matrix/mod.rs`, its rows of the gate `verify` run by `mistakes.rs`, each first message kept
//! whole in `mistakes.txt`); `trustbelt-dsl/src/tests.rs`
//! (`each_assertion_at_the_authors_line_says_what_its_failure_means`, and the blocks' refusals);
//! and `src/rules.rs`, the rules' findings with their tests. Change the page with the message; the
//! test says which piece it no longer finds.

use std::path::{Path, PathBuf};
use std::process::Command;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The page, read from the repository.
fn page() -> Result<String> {
    Ok(std::fs::read_to_string(
        repository().join("docs/domain.md"),
    )?)
}

/// The pages that quote the examples.
const QUOTING: [&str; 2] = ["docs/domain.md", "docs/proofs.md"];

/// The non-blank lines of every Rust file of an example's domain crate, each trimmed, one list
/// for each file.
fn sources(example: &str) -> Result<Vec<Vec<String>>> {
    let mut out = Vec::new();
    let root = repository()
        .join("example")
        .join(example)
        .join("domain/src");
    for entry in walkdir::WalkDir::new(&root) {
        let entry = entry?;
        if entry.path().extension().is_some_and(|e| e == "rs") {
            let text = std::fs::read_to_string(entry.path())?;
            out.push(
                text.lines()
                    .map(str::trim)
                    .filter(|line| !line.is_empty())
                    .map(str::to_string)
                    .collect(),
            );
        }
    }
    Ok(out)
}

/// A line of a quoted block that stands for lines left out.
fn elided(line: &str) -> bool {
    matches!(line, ".." | "..." | "// .." | "// ...")
}

/// Every block of Rust on the page that the prose just before it says is from an example ("From
/// the shop:", "From the tool hire:", "From the lender's context"), with its line and
/// which example: each stands in one file of that example, its lines in order and one after
/// another, but where the block writes `...` for lines left out. Spacing at the start and end of
/// a line is not compared. A block quoted from the tool hire's `Till` before the till gained `Open`,
/// and the shop's `value_objects!` quoted without `BuyerId`, are what this catches.
#[test]
fn each_block_quoted_from_an_example_stands_in_it() -> Result<()> {
    let mut quoted = 0;
    for path in QUOTING {
        quoted += quoted_in(path)?;
    }
    // The forms of the blocks are printed by `trustbelt docs blocks`, whose own test holds each
    // form quoted from an example to the block it stands in; the pages keep the proofs' quotes.
    assert!(quoted >= 4, "only {quoted} quoted blocks were found");
    Ok(())
}

/// The blocks `path` quotes from an example, each held to it; how many.
fn quoted_in(path: &str) -> Result<usize> {
    let page = std::fs::read_to_string(repository().join(path))?;
    let lines: Vec<&str> = page.lines().collect();
    let examples = [
        ("from the shop", "shop"),
        ("from the tool hire", "grammar"),
        ("from the lender", "lender"),
    ];
    let mut sources_of = std::collections::HashMap::new();
    let mut quoted = 0;
    let mut index = 0;
    while index < lines.len() {
        if !lines[index].starts_with("```rust") {
            index += 1;
            continue;
        }
        let end = index
            + 1
            + lines[index + 1..]
                .iter()
                .position(|line| line.starts_with("```"))
                .ok_or("a block of Rust is not closed")?;
        let prose = lines[index.saturating_sub(3)..index]
            .join(" ")
            .to_lowercase();
        let tail = &prose[prose.len().saturating_sub(200)..];
        let from = examples
            .iter()
            .filter_map(|(said, example)| tail.rfind(said).map(|at| (at, *example)))
            .max();
        if let Some((_, example)) = from {
            if !sources_of.contains_key(example) {
                sources_of.insert(example, sources(example)?);
            }
            let files = &sources_of[example];
            let block: Vec<&str> = lines[index + 1..end]
                .iter()
                .map(|line| line.trim())
                .filter(|line| !line.is_empty())
                .collect();
            for run in block.split(|line| elided(line)) {
                if run.is_empty() {
                    continue;
                }
                let stands = files.iter().any(|file| {
                    file.windows(run.len())
                        .any(|window| window.iter().zip(run).all(|(a, b)| a == b))
                });
                assert!(
                    stands,
                    "{path}:{}: the block quoted from the {example} example does not stand in \
                     it as written, from `{}` on: write it as the example does, with `...` \
                     where lines are left out",
                    index + 1,
                    run[0]
                );
            }
            quoted += 1;
        }
        index = end + 1;
    }
    Ok(quoted)
}

/// The number written before `after` in `text`, its digits and commas read as one number.
fn number_before(text: &str, after: &str) -> Result<usize> {
    let at = text
        .find(after)
        .ok_or_else(|| format!("the page does not say `{after}`"))?;
    let digits: String = text[..at]
        .trim_end()
        .chars()
        .rev()
        .take_while(|c| c.is_ascii_digit() || *c == ',')
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .filter(char::is_ascii_digit)
        .collect();
    Ok(digits.parse()?)
}

/// The page tells a reader to read the shop beside it and says how long the shop is. A change of
/// the shop that leaves the page behind is what this catches.
#[test]
fn the_size_the_page_gives_the_shop_is_the_shops() -> Result<()> {
    let page = page()?.split_whitespace().collect::<Vec<_>>().join(" ");
    let shop = std::fs::read_to_string(repository().join("example/shop/domain/src/lib.rs"))?;
    let lines = shop.lines().count();
    assert_eq!(
        number_before(&page, "lines, beside this page")?,
        lines,
        "docs/domain.md gives the shop another number of lines than its {lines}"
    );
    Ok(())
}

/// The files that make each mistake `docs/failures.md` quotes and read its message from a run of
/// Verus or of the tool, or keep it whole as a run gives it (`mistakes.txt`, for the rows of the
/// matrix), or that write a refusal of the rules and its cases.
const READERS: [&str; 8] = [
    "crates/trustbelt/tests/examples.rs",
    "crates/trustbelt/tests/mistakes.rs",
    "crates/trustbelt/tests/matrix/mod.rs",
    "crates/trustbelt/tests/mistakes.txt",
    "crates/trustbelt/tests/promises.rs",
    "crates/trustbelt/tests/spans.rs",
    "crates/trustbelt-dsl/src/tests.rs",
    "crates/trustbelt/src/rules.rs",
];

/// A file of Rust as the text of its strings reads: each line continued with `\` joined to the
/// next, escaped quotes and backslashes unescaped, and every run of white space one space.
fn as_strings_read(text: &str) -> String {
    let mut joined = String::new();
    let mut lines = text.lines().peekable();
    while let Some(line) = lines.next() {
        match line.strip_suffix('\\') {
            Some(continued) => {
                joined.push_str(continued);
                if let Some(next) = lines.peek_mut() {
                    *next = next.trim_start();
                }
            }
            None => {
                joined.push_str(line);
                joined.push('\n');
            }
        }
    }
    joined
        .replace("\\\"", "\"")
        .replace("\\\\", "\\")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// The messages each page of `docs/failures.md` quotes after **Verus says**, each with its line:
/// every text between `` and `` there, on that line and the lines that continue it, cut at each
/// `…` into the pieces it quotes.
fn quoted_failures(page: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let lines: Vec<&str> = page.lines().collect();
    for (index, line) in lines.iter().enumerate() {
        let Some(said) = line.strip_prefix("- **Verus says**:") else {
            continue;
        };
        let mut text = said.to_string();
        for next in &lines[index + 1..] {
            match next.strip_prefix("  ") {
                Some(more) => {
                    text.push(' ');
                    text.push_str(more);
                }
                None => break,
            }
        }
        for (span, quoted) in text.split("``").enumerate() {
            if span % 2 == 1 {
                for piece in quoted.split('…') {
                    let piece = piece.split_whitespace().collect::<Vec<_>>().join(" ");
                    if !piece.is_empty() {
                        out.push((index + 1, piece));
                    }
                }
            }
        }
    }
    out
}

/// Each message `docs/failures.md` quotes of a failure, piece by piece, is read by a test that
/// makes the mistake and reads the message from a run, or is the tool's own refusal with its
/// cases: a message that changes leaves the page behind, and this test names the piece and its
/// line. A page of an obligation without a quote is not read.
#[test]
fn each_message_the_page_of_failures_quotes_is_read_by_a_test() -> Result<()> {
    let page = std::fs::read_to_string(repository().join("docs/failures.md"))?;
    let mut readers = String::new();
    for file in READERS {
        readers.push_str(&as_strings_read(&std::fs::read_to_string(
            repository().join(file),
        )?));
        readers.push(' ');
    }
    let quoted = quoted_failures(&page);
    assert!(
        quoted.len() > 40,
        "the page quotes {} messages",
        quoted.len()
    );
    let unread: Vec<String> = quoted
        .iter()
        .filter(|(_, piece)| !readers.contains(piece.as_str()))
        .map(|(line, piece)| format!("docs/failures.md:{line}: {piece}"))
        .collect();
    assert!(
        unread.is_empty(),
        "no test reads these messages as the page quotes them:\n{}",
        unread.join("\n")
    );
    Ok(())
}

/// The documents the tool carries, inside its crate so that `cargo package` takes them, each with
/// its one source: the prose of each area of `trustbelt docs`, a page of `docs/`, and the shop.
const CARRIED: [(&str, &str); 10] = [
    ("start.md", "docs/start.md"),
    ("blocks.md", "docs/blocks.md"),
    ("rules.md", "docs/rules.md"),
    ("proofs.md", "docs/proofs.md"),
    ("failures.md", "docs/failures.md"),
    ("limits.md", "docs/limits.md"),
    ("store.md", "docs/writing-a-store.md"),
    ("application.md", "docs/application.md"),
    ("changes.md", "docs/changes.md"),
    ("shop.rs", "example/shop/domain/src/lib.rs"),
];

/// Where the tool carries them.
const CARRIES: &str = "crates/trustbelt/docs";

/// Each document the tool carries is its source as written, and the tool carries no other, so
/// that each text has one source. `DOCS=overwrite` writes the copies again: run it, then the test
/// again, since the tool is built with the copies it found.
#[test]
fn the_tool_carries_its_documents_as_written() -> Result<()> {
    let root = repository();
    let overwrite = std::env::var_os("DOCS").is_some_and(|v| v == "overwrite");
    for (copy, source) in CARRIED {
        let text = std::fs::read_to_string(root.join(source))?;
        let path = root.join(CARRIES).join(copy);
        if overwrite {
            std::fs::write(&path, &text)?;
            continue;
        }
        assert!(
            std::fs::read_to_string(&path).unwrap_or_default() == text,
            "{CARRIES}/{copy}, which the tool carries, is not {source}: write it again with \
             `DOCS=overwrite cargo test -p trustbelt --test documents`, and read the diff"
        );
    }
    let mut names: Vec<String> = std::fs::read_dir(root.join(CARRIES))?
        .map(|entry| entry.map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect::<std::io::Result<_>>()?;
    names.sort();
    let mut carried: Vec<String> = CARRIED.iter().map(|(copy, _)| copy.to_string()).collect();
    carried.sort();
    assert_eq!(
        names, carried,
        "{CARRIES} holds another set of files than its sources"
    );
    Ok(())
}

/// `trustbelt` with these arguments: whether it succeeded, and what it printed on its standard
/// output and its standard error.
fn tool(args: &[&str]) -> Result<(bool, String, String)> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .args(args)
        .output()?;
    Ok((
        output.status.success(),
        String::from_utf8(output.stdout)?,
        String::from_utf8(output.stderr)?,
    ))
}

/// Every page `trustbelt docs` prints, by its command, reached from the index through the lists
/// of the pages under each, with what it prints.
fn every_page() -> Result<Vec<(String, String)>> {
    let mut pages: Vec<(String, String)> = Vec::new();
    let mut waiting = vec!["trustbelt docs".to_string()];
    while let Some(command) = waiting.pop() {
        if pages.iter().any(|(seen, _)| *seen == command) {
            continue;
        }
        let words: Vec<&str> = command.split_whitespace().skip(1).collect();
        let (passed, printed, refused) = tool(&words)?;
        assert!(passed, "`{command}` fails: {refused}");
        for line in printed.lines() {
            if let Some(listed) = line.trim_start().strip_prefix("trustbelt docs") {
                let words: Vec<&str> = listed
                    .split("  ")
                    .next()
                    .unwrap_or("")
                    .split_whitespace()
                    .collect();
                let mut next = String::from("trustbelt docs");
                for word in words {
                    next.push(' ');
                    next.push_str(word);
                }
                waiting.push(next);
            }
        }
        pages.push((command, printed));
    }
    Ok(pages)
}

/// Each `trustbelt docs ..` written between backticks in `text`, its words joined by single
/// spaces.
fn commands_in(text: &str) -> Vec<String> {
    text.split('`')
        .skip(1)
        .step_by(2)
        .filter(|span| span.starts_with("trustbelt docs"))
        .map(|span| span.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

/// The files of Rust whose strings hold what the tool and the blocks print: the tool's own, and
/// those of the frame's macros.
fn printing_sources() -> Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    for dir in [
        "crates/trustbelt/src",
        "crates/trustbelt-dsl/src",
        "crates/trustbelt-macros/src",
    ] {
        for entry in walkdir::WalkDir::new(repository().join(dir)) {
            let entry = entry?;
            if entry.path().extension().is_some_and(|e| e == "rs") {
                out.push(entry.path().to_path_buf());
            }
        }
    }
    Ok(out)
}

/// Every command `trustbelt docs ..` written anywhere a reader meets one, in a message of the tool
/// or of the blocks, a page the tool prints or the skill's page, prints a page: none names a page
/// that is not there, or a placeholder (`<rule>`) where a page's words belong. A search, `trustbelt
/// docs find ..`, is taken as written.
#[test]
fn every_command_of_the_documentation_prints_a_page() -> Result<()> {
    let pages = every_page()?;
    let known: Vec<&str> = pages.iter().map(|(command, _)| command.as_str()).collect();
    let mut written: Vec<(String, String)> = Vec::new();
    for (command, printed) in &pages {
        for found in commands_in(printed) {
            written.push((command.clone(), found));
        }
    }
    // In the sources a command may stand in a doc comment broken over lines, and a message may
    // fill its words in (`trustbelt docs rules {rule}`), or a comment write a placeholder.
    for path in printing_sources()? {
        let text = as_strings_read(&std::fs::read_to_string(&path)?)
            .replace("/// ", "")
            .replace("//! ", "");
        for found in commands_in(&text) {
            if !found.contains(['<', '{']) && !found.contains("..") {
                written.push((path.display().to_string(), found));
            }
        }
    }
    let skill = std::fs::read_to_string(repository().join("skills/trustbelt-domain/SKILL.md"))?;
    for found in commands_in(&skill) {
        written.push(("SKILL.md".to_string(), found));
    }
    let broken: Vec<String> = written
        .iter()
        .filter(|(_, command)| {
            !command.starts_with("trustbelt docs find") && !known.contains(&command.as_str())
        })
        .map(|(where_, command)| format!("{where_}: `{command}`"))
        .collect();
    assert!(
        broken.is_empty(),
        "these commands print no page:\n{}",
        broken.join("\n")
    );
    assert!(pages.len() > 100, "{} pages are reached", pages.len());
    Ok(())
}

/// The tool's own texts name no command it no longer has (`trustbelt explain`, `trustbelt rules`,
/// `trustbelt skill`), but the pages of what each release changed, which say what it removed, and
/// no file of the skill: each names the command of the page that holds the answer. A page printed names no `BACKLOG.md`, no page of `docs/`, no file
/// of the skill and no link, since an author who has the release has none of them.
#[test]
fn the_documentation_needs_nothing_but_the_release() -> Result<()> {
    let gone = ["trustbelt explain", "trustbelt rules", "trustbelt skill"];
    let mut found = Vec::new();
    for path in printing_sources()? {
        let text = as_strings_read(&std::fs::read_to_string(&path)?);
        for named in gone.iter().chain(&["SKILL.md", "forms.md"]) {
            if text.contains(named) {
                found.push(format!("{}: `{named}`", path.display()));
            }
        }
    }
    for (command, printed) in every_page()? {
        let joined = printed.split_whitespace().collect::<Vec<_>>().join(" ");
        for named in gone
            .iter()
            .chain(&["BACKLOG", "docs/", "](", "SKILL.md", "the skill"])
        {
            if joined.contains(named)
                && !(command.starts_with("trustbelt docs changes") && gone.contains(named))
            {
                found.push(format!("{command}: `{named}`"));
            }
        }
    }
    assert!(
        found.is_empty(),
        "names what an author who has the release does not have: say in place what exists, \
         or name the command of its page\n{}",
        found.join("\n")
    );
    let manifest = std::fs::read_to_string(repository().join("Cargo.toml"))?;
    let address = manifest
        .lines()
        .find_map(|line| line.strip_prefix("repository = \""))
        .and_then(|rest| rest.strip_suffix('"'))
        .ok_or("the root Cargo.toml states no `repository`")?;
    let failures = std::fs::read_to_string(repository().join("docs/failures.md"))?;
    assert!(
        failures.contains(&format!("<{address}/issues>")),
        "docs/failures.md does not give `{address}/issues`, where a fault of a block is reported"
    );
    Ok(())
}

/// The skill is one page, an entry point that holds only what is true of every release: its front
/// matter, at most 60 lines, no rule, no block's macro, no form, no number of the release and no
/// file, each command it writes runs, and it sends to `trustbelt docs`. The directory holds it
/// alone.
#[test]
fn the_skill_is_one_page_true_of_every_release() -> Result<()> {
    let dir = repository().join("skills/trustbelt-domain");
    let names: Vec<String> = std::fs::read_dir(&dir)?
        .map(|entry| entry.map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect::<std::io::Result<_>>()?;
    assert_eq!(names, ["SKILL.md"], "the skill ships another file");
    let skill = std::fs::read_to_string(dir.join("SKILL.md"))?;
    assert!(
        skill.starts_with("---\nname: trustbelt-domain\ndescription: "),
        "SKILL.md does not start with its front matter, `name` and `description`"
    );
    assert!(
        skill.lines().count() <= 60,
        "SKILL.md is more than 60 lines"
    );
    assert!(
        !skill.chars().any(|c| c.is_ascii_digit()),
        "SKILL.md writes a number, which belongs to a release"
    );
    let (_, rules, _) = tool(&["docs", "rules"])?;
    for line in rules.lines() {
        if let Some(rule) = line.trim_start().strip_prefix("trustbelt docs rules ") {
            let rule = rule.split_whitespace().next().unwrap_or_default();
            assert!(
                !skill.contains(&format!("`{rule}`")),
                "SKILL.md names the rule `{rule}`"
            );
        }
    }
    for block in [
        "value_objects",
        "aggregate!",
        "command!",
        "bounded_context",
        "scenario!",
        "verus!",
    ] {
        assert!(!skill.contains(block), "SKILL.md names the block `{block}`");
    }
    // What it writes between backticks is the tool, its crates, or a command of it: no form.
    for (at, span) in skill.split('`').enumerate() {
        if at % 2 == 1 {
            assert!(
                ["trustbelt", "trustbelt-domain", "cargo build"].contains(&span)
                    || span.starts_with("trustbelt "),
                "SKILL.md writes `{span}`, which is no command of the tool"
            );
        }
    }
    for file in [".md", ".rs", ".toml", "/"] {
        assert!(!skill.contains(file), "SKILL.md names a file: `{file}`");
    }
    let mut ran = 0;
    for line in skill.lines() {
        let command = line.trim().split('#').next().unwrap_or_default().trim();
        let Some(args) = command.strip_prefix("trustbelt ") else {
            continue;
        };
        let words: Vec<&str> = args.split_whitespace().collect();
        let (passed, _, refused) = tool(&words)?;
        assert!(
            passed,
            "SKILL.md writes `{command}`, which fails: {refused}"
        );
        ran += 1;
    }
    for found in commands_in(&skill) {
        let words: Vec<&str> = found.split_whitespace().skip(1).collect();
        assert!(tool(&words)?.0, "SKILL.md writes `{found}`, which fails");
        ran += 1;
    }
    assert!(
        ran >= 2 && skill.contains("    trustbelt docs\n"),
        "SKILL.md does not send to `trustbelt docs`"
    );
    Ok(())
}
