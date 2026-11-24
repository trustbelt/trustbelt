//! What `docs/domain.md` and `docs/proofs.md` quote of the example domains, held to them: each
//! block of Rust a page says is from an example stands in that example as written, and the size
//! the page gives the shop is the shop's; and the files of the skill, `skills/trustbelt-domain/`,
//! held to their one source each. Left out of the published package: it names the example domains
//! of this repository.
//!
//! For whoever changes a message of `docs/failures.md`: every message quoted in a column "Verus
//! says" stands between `` and ``, and each piece of it between the marks … is read by a test.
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
    // The forms of the blocks moved to `trustbelt explain <block>`, whose own test holds each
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

/// The messages in the column "Verus says" of each table of `docs/failures.md`, each with its
/// line: every text between `` and `` there, cut at each `…` into the pieces it quotes.
fn quoted_failures(page: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut column = None;
    for (index, line) in page.lines().enumerate() {
        let Some(row) = line.strip_prefix('|') else {
            column = None;
            continue;
        };
        let cells: Vec<&str> = row.split(" | ").map(str::trim).collect();
        match column {
            None => column = cells.iter().position(|cell| *cell == "Verus says"),
            Some(at) => {
                let Some(cell) = cells.get(at) else { continue };
                for (span, quoted) in cell.split("``").enumerate() {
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
        }
    }
    out
}

/// Each message `docs/failures.md` quotes of a failure, piece by piece, is read by a test that
/// makes the mistake and reads the message from a run, or is the tool's own refusal with its
/// cases: a message that changes leaves the page behind, and this test names the piece and its
/// line. A row of the page without a quote is not read.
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

/// The skill's directory, and what each of its generated files is written from.
const SKILL: &str = "skills/trustbelt-domain";

/// A page of `docs/` as the skill holds it beside `SKILL.md`: the same text, with each link that
/// leads out of `docs/` to a file beside it written from the skill's directory, but the links
/// between the pages the skill holds too.
fn as_in_the_skill(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("](") {
        out.push_str(&rest[..at + 2]);
        rest = &rest[at + 2..];
        let held = ["proofs.md", "failures.md", "#", "http"]
            .iter()
            .any(|own| rest.starts_with(own));
        if !held {
            if let Some(up) = rest.strip_prefix("../") {
                out.push_str("../../");
                rest = up;
            } else {
                out.push_str("../../docs/");
            }
        }
    }
    out.push_str(rest);
    out
}

/// What `trustbelt explain` prints of each block, one after another: the skill's `forms.md`.
fn forms() -> Result<String> {
    let mut out = String::from(
        "<!-- Written by `trustbelt explain <block>` for each block; never edited by hand. Write it \
         again with `SKILL=overwrite cargo test -p trustbelt --test documents`. -->\n\n",
    );
    for (at, block) in [
        "value_objects",
        "aggregate",
        "command",
        "bounded_context",
        "part",
        "scenario",
    ]
    .iter()
    .enumerate()
    {
        let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
            .args(["explain", block])
            .output()?;
        assert!(
            output.status.success(),
            "`trustbelt explain {block}` failed"
        );
        if at > 0 {
            out.push('\n');
        }
        out.push_str(&String::from_utf8(output.stdout)?);
    }
    Ok(out)
}

/// Each file of the skill that is written from another is that file's text, so that each text
/// has one source: `forms.md` is what `trustbelt explain` prints of each block, `shop.rs` the
/// shop's source, and `proofs.md` and `failures.md` the pages of `docs/`, with their links that
/// leave `docs/` written from the skill's directory. `SKILL=overwrite` writes them again.
#[test]
fn the_skill_holds_its_sources_as_written() -> Result<()> {
    let root = repository();
    let read = |path: &str| std::fs::read_to_string(root.join(path));
    let files = [
        ("forms.md", forms()?),
        ("shop.rs", read("example/shop/domain/src/lib.rs")?),
        ("proofs.md", as_in_the_skill(&read("docs/proofs.md")?)),
        ("failures.md", as_in_the_skill(&read("docs/failures.md")?)),
    ];
    let overwrite = std::env::var_os("SKILL").is_some_and(|v| v == "overwrite");
    for (file, text) in files {
        let path = root.join(SKILL).join(file);
        if overwrite {
            std::fs::write(&path, &text)?;
            continue;
        }
        let held = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            held == text,
            "{SKILL}/{file} is not what it is written from: write it again with `SKILL=overwrite \
             cargo test -p trustbelt --test documents`, and read the diff"
        );
    }
    let skill = read(&format!("{SKILL}/SKILL.md"))?;
    assert!(
        skill.starts_with("---\nname: trustbelt-domain\ndescription: "),
        "SKILL.md does not start with its front matter, `name` and `description`"
    );
    assert!(
        skill.lines().count() <= 160,
        "SKILL.md is read every time: keep it under about 150 lines"
    );
    Ok(())
}
