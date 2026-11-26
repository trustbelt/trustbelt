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

/// The copies of the skill the tool carries, inside its crate so that `cargo package` takes them.
const CARRIED: &str = "crates/trustbelt/skill";

/// The files of the skill the tool carries as copies; `forms.md` it writes from the blocks'
/// reference.
const COPIES: [&str; 7] = [
    "SKILL.md",
    "shop.rs",
    "proofs.md",
    "failures.md",
    "changes.md",
    "store.md",
    "application.md",
];

/// The files of the skill, each a page an author reads beside the others.
const HELD: [&str; 8] = [
    "SKILL.md",
    "forms.md",
    "shop.rs",
    "proofs.md",
    "failures.md",
    "changes.md",
    "store.md",
    "application.md",
];

/// A page of `docs/` as the skill holds it beside `SKILL.md`: the same text, with the links
/// between the pages the skill holds kept, and every other link that leads to a file written as
/// its text alone, since an author who has the release has no other file.
fn as_in_the_skill(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(open) = rest.find('[') {
        let Some(close) = rest[open..].find("](").map(|at| open + at) else {
            break;
        };
        let inner = &rest[open + 1..close];
        let after = &rest[close + 2..];
        let end = after.find(')');
        let leads_out = !inner.contains('[')
            && !inner.contains(']')
            && end.is_some()
            && !HELD
                .iter()
                .chain(&["#", "http"])
                .any(|own| after.starts_with(own));
        match (leads_out, end) {
            (true, Some(end)) => {
                out.push_str(&rest[..open]);
                out.push_str(inner);
                rest = &after[end + 1..];
            }
            _ => {
                out.push_str(&rest[..=open]);
                rest = &rest[open + 1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// Each file of the skill that is written from another is that file's text, so that each text
/// has one source: `shop.rs` the shop's source, and `proofs.md`, `failures.md`, `store.md` and
/// `application.md` the pages of `docs/`, with their links to a file the skill does not hold written as their text. The tool
/// carries a copy of each file but `forms.md` under `crates/trustbelt/skill/`, and what
/// `trustbelt skill --write` writes, `forms.md` from the blocks' reference among it, is the
/// skill's directory file for file. `SKILL=overwrite` writes them again: run it, then the test
/// again, since the tool is built with the copies it found.
#[test]
fn the_skill_holds_its_sources_as_written() -> Result<()> {
    let root = repository();
    let read = |path: &str| std::fs::read_to_string(root.join(path));
    let files = [
        ("shop.rs", read("example/shop/domain/src/lib.rs")?),
        ("proofs.md", as_in_the_skill(&read("docs/proofs.md")?)),
        ("failures.md", as_in_the_skill(&read("docs/failures.md")?)),
        (
            "store.md",
            as_in_the_skill(&read("docs/writing-a-store.md")?),
        ),
        (
            "application.md",
            as_in_the_skill(&read("docs/application.md")?),
        ),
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
    for file in COPIES {
        let source = read(&format!("{SKILL}/{file}"))?;
        let copy = root.join(CARRIED).join(file);
        if overwrite {
            std::fs::write(&copy, &source)?;
            continue;
        }
        assert!(
            std::fs::read_to_string(&copy).unwrap_or_default() == source,
            "{CARRIED}/{file}, which the tool carries, is not {SKILL}/{file}: write it again with \
             `SKILL=overwrite cargo test -p trustbelt --test documents`"
        );
    }
    let written = tempfile::tempdir()?;
    let directory = written.path().join("trustbelt-domain");
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .arg("skill")
        .arg("--write")
        .arg(&directory)
        .output()?;
    assert!(output.status.success(), "`trustbelt skill --write` failed");
    let mut names: Vec<String> = std::fs::read_dir(&directory)?
        .map(|entry| entry.map(|e| e.file_name().to_string_lossy().into_owned()))
        .collect::<std::io::Result<_>>()?;
    names.sort();
    let mut held: Vec<String> = HELD.iter().map(|name| name.to_string()).collect();
    held.sort();
    assert_eq!(
        names, held,
        "`trustbelt skill --write` writes another set of files"
    );
    for file in HELD {
        let text = std::fs::read_to_string(directory.join(file))?;
        let path = root.join(SKILL).join(file);
        if overwrite && file == "forms.md" {
            std::fs::write(&path, &text)?;
            continue;
        }
        assert!(
            std::fs::read_to_string(&path).unwrap_or_default() == text,
            "`trustbelt skill --write` writes another {file} than {SKILL}/{file}: write the skill \
             again with `SKILL=overwrite cargo test -p trustbelt --test documents`, twice"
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

/// The sentences of the skill that still name the backlog, each being written again; once one
/// is, delete it here.
const PENDING: [&str; 1] = ["`then:` sometimes failing as a resource limit (`BACKLOG.md`)"];

/// An author has the release alone: no checkout of this repository and no backlog. So no file
/// of the skill names `BACKLOG.md`, a page of `docs/`, a path of `crates/` or a file above the
/// skill's directory, and each link leads to a page beside it, to a section or to the web. A
/// fault of a block is reported at the issues of the workspace's `repository`, the address
/// `docs/failures.md` gives.
#[test]
fn the_skill_needs_nothing_but_the_release() -> Result<()> {
    let root = repository();
    let mut pending = Vec::new();
    for file in HELD {
        let text = std::fs::read_to_string(root.join(SKILL).join(file))?;
        for (index, line) in text.lines().enumerate() {
            let joined = line.split_whitespace().collect::<Vec<_>>().join(" ");
            for named in ["BACKLOG", "docs/", "crates/", "](../"] {
                if !joined.contains(named) {
                    continue;
                }
                if let Some(sentence) = PENDING.iter().find(|p| joined.contains(*p)) {
                    pending.push(*sentence);
                    continue;
                }
                panic!(
                    "{SKILL}/{file}:{}: names `{named}`, which an author who has the release \
                     does not have: say in place what exists and what to write",
                    index + 1
                );
            }
        }
    }
    for sentence in PENDING {
        assert!(
            pending.contains(&sentence),
            "the skill no longer says `{sentence}`: delete it from `PENDING`"
        );
    }
    let manifest = std::fs::read_to_string(root.join("Cargo.toml"))?;
    let repository = manifest
        .lines()
        .find_map(|line| line.strip_prefix("repository = \""))
        .and_then(|rest| rest.strip_suffix('"'))
        .ok_or("the root Cargo.toml states no `repository`")?;
    let failures = std::fs::read_to_string(root.join("docs/failures.md"))?;
    assert!(
        failures.contains(&format!("<{repository}/issues>")),
        "docs/failures.md does not give `{repository}/issues`, where a fault of a block is \
         reported"
    );
    Ok(())
}
