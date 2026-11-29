//! The documentation the tool carries, `trustbelt docs`: a tree of small pages, each named by up
//! to three words (an area, a topic, a part), so that an agent reads the whole picture first and
//! goes into a detail only where it needs it, always in the release it has installed.
//!
//! One registry, [`tree`], holds every page: its path, its summary in a sentence, its text and the
//! pages its source names as where to go next. It feeds the parser of the words, the index, each
//! node's list of the pages under it, `find`, and the tests, so that none can name a page the
//! others do not. Each text has one source:
//!
//! - the prose of each area, a Markdown file of the repository's `docs/` whose headings are the
//!   pages (`# <area>: <summary>`, `## <topic>: ..`, `### <part>: ..`), carried as a copy under
//!   `crates/trustbelt/docs/` so that the published crate holds what it prints; the test
//!   `the_tool_carries_its_documents_as_written` of `tests/documents.rs` holds each copy to its
//!   source (`DOCS=overwrite` writes them again);
//! - the forms of the blocks, from the reference of `trustbelt-dsl`, which its parsers and the
//!   template `trustbelt new` writes are;
//! - the rules and their cases, from the tool's own [`rules::RULES`], which its tests run;
//! - the example, the shop, from its source, carried as `docs/shop.rs`.
//!
//! Every page prints at most 60 lines and 4,500 bytes, which a test holds over the whole tree: where a text does not fit, it is split into pages along its own structure (its
//! paragraphs, the blocks of a case), never cut.

use anyhow::{Result, bail};
use std::sync::OnceLock;

use crate::rules;

/// The most results `find` lists.
pub const FOUND: usize = 20;

/// What a page of a text split into several may hold, so that with its title, its list of pages
/// and where to go next it stays inside 60 lines and 4,500 bytes.
const PIECE_LINES: usize = 46;
const PIECE_BYTES: usize = 3500;

/// The prose of each area, in the order the index lists the areas: each a copy of its source in
/// the repository's `docs/`.
const PROSE: [(&str, &str); 9] = [
    ("start", include_str!("../docs/start.md")),
    ("blocks", include_str!("../docs/blocks.md")),
    ("rules", include_str!("../docs/rules.md")),
    ("proofs", include_str!("../docs/proofs.md")),
    ("failures", include_str!("../docs/failures.md")),
    ("limits", include_str!("../docs/limits.md")),
    ("store", include_str!("../docs/store.md")),
    ("application", include_str!("../docs/application.md")),
    ("changes", include_str!("../docs/changes.md")),
];

/// The shop, the example every page quotes first: a copy of its source.
const SHOP: &str = include_str!("../docs/shop.rs");

/// Where the example stands among the areas: after `failures`.
const EXAMPLE_AFTER: &str = "failures";

/// What TrustBelt is, the first lines of the index after the release.
const WHAT: &str = "TrustBelt is a framework for business applications in Rust. The rules of a \
business are written as statements in the five blocks of a domain crate, and Verus proves that \
the code keeps them; a person reviews the statements, not the code under them. Around the domain \
(a store, an application, the web) is plain Rust of your choice. A domain larger than one \
bounded context is several, tied and joined into one: `trustbelt docs blocks several`. Every page \
here is small: one that holds others says what its subject is and lists them, each with its \
command.";

/// The pages that give the whole picture, in the order to read them.
const READ_FIRST: [&str; 5] = [
    "start",
    "start principles",
    "start loop",
    "blocks",
    "example",
];

/// One page: the words that name it, what it holds in a sentence, its text, and the pages its
/// source names as where to go next.
pub struct Page {
    pub path: Vec<String>,
    pub summary: String,
    pub text: String,
    pub next: Vec<Vec<String>>,
}

impl Page {
    fn new(path: &[&str], summary: impl Into<String>, text: impl Into<String>) -> Page {
        Page {
            path: path.iter().map(|word| word.to_string()).collect(),
            summary: summary.into(),
            text: text.into(),
            next: Vec::new(),
        }
    }

    /// The command that prints the page.
    pub fn command(&self) -> String {
        command_of(&self.path)
    }
}

/// The command that prints the page of `path`.
fn command_of(path: &[String]) -> String {
    let mut out = String::from("trustbelt docs");
    for word in path {
        out.push(' ');
        out.push_str(word);
    }
    out
}

/// Every page, the index first, each node before the pages under it.
pub struct Tree {
    pub pages: Vec<Page>,
}

/// The registry of every page, built once.
pub fn tree() -> &'static Tree {
    static TREE: OnceLock<Tree> = OnceLock::new();
    TREE.get_or_init(build)
}

impl Tree {
    /// The page of `path`.
    pub fn page(&self, path: &[String]) -> Option<&Page> {
        self.pages.iter().find(|page| page.path == path)
    }

    /// The pages directly under `path`, in order.
    pub fn children(&self, path: &[String]) -> Vec<&Page> {
        self.pages
            .iter()
            .filter(|page| page.path.len() == path.len() + 1 && page.path.starts_with(path))
            .collect()
    }

    /// Where to go after `page`: the pages its source names, then the next page beside it (or
    /// beside the page above it, where it is the last), then the page above it; three at most.
    fn next(&self, page: &Page) -> Vec<&Page> {
        let mut out: Vec<&Page> = page.next.iter().filter_map(|p| self.page(p)).collect();
        if let Some((_, above)) = page.path.split_last() {
            let mut at: &[String] = &page.path;
            let mut beside = None;
            while let Some((_, parent)) = at.split_last() {
                let siblings = self.children(parent);
                let place = siblings.iter().position(|p| p.path == at);
                if let Some(next) = place.and_then(|place| siblings.get(place + 1)) {
                    beside = Some(*next);
                    break;
                }
                at = parent;
            }
            out.extend(beside);
            out.extend(self.page(above));
        }
        let mut seen: Vec<&Page> = Vec::new();
        for candidate in out {
            if candidate.path != page.path && !seen.iter().any(|p| p.path == candidate.path) {
                seen.push(candidate);
            }
        }
        seen.truncate(3);
        seen
    }

    /// What `trustbelt docs <path>` prints.
    pub fn render(&self, page: &Page) -> String {
        if page.path.is_empty() {
            return self.index();
        }
        let mut out = format!("# {}\n{}\n", page.command(), page.summary);
        let text = page.text.trim();
        if !text.is_empty() {
            out.push('\n');
            out.push_str(text);
            out.push('\n');
        }
        let children = self.children(&page.path);
        if !children.is_empty() {
            out.push_str("\nPages:\n");
            out.push_str(&listed(&children));
        }
        let next = self.next(page);
        if !next.is_empty() {
            out.push_str("\nNext:\n");
            out.push_str(&listed(&next));
        }
        out
    }

    /// What `trustbelt docs` prints: the release, what TrustBelt is, what to read first, and the
    /// areas.
    fn index(&self) -> String {
        let pin = |key: &str| {
            crate::workspace::PINS
                .lines()
                .find_map(|line| line.strip_prefix(&format!("{key} = \"")))
                .and_then(|rest| rest.strip_suffix('"'))
                .unwrap_or("?")
                .to_string()
        };
        let mut out = format!(
            "# trustbelt docs\nTrustBelt {}, pinned to Verus {}, the Rust toolchain {} and vstd \
             {}.\n\n",
            env!("CARGO_PKG_VERSION"),
            pin("release"),
            pin("toolchain"),
            pin("vstd")
        );
        out.push_str(&wrapped(WHAT, 96));
        out.push_str("\nRead first, in this order:\n");
        let first: Vec<&Page> = READ_FIRST
            .iter()
            .filter_map(|path| self.page(&words(path)))
            .collect();
        out.push_str(&listed(&first));
        out.push_str("\nThe areas:\n");
        out.push_str(&listed(&self.children(&[])));
        out.push_str("\nSearch every page: `trustbelt docs find <words>`.\n");
        out
    }

    /// What `trustbelt docs find <words>` prints: the pages that hold every word, the most
    /// relevant first.
    pub fn find(&self, query: &[String]) -> String {
        let wanted: Vec<String> = query.iter().map(|w| w.to_lowercase()).collect();
        let mut found: Vec<(usize, usize, &Page)> = Vec::new();
        for (order, page) in self.pages.iter().enumerate() {
            if page.path.is_empty() {
                continue;
            }
            let path = page.path.join(" ").to_lowercase();
            let summary = page.summary.to_lowercase();
            let text = page.text.to_lowercase();
            let mut score = 0;
            let mut every = true;
            for word in &wanted {
                let in_path = page.path.iter().any(|w| w.to_lowercase() == *word);
                let near_path = path.contains(word.as_str());
                let in_summary = summary.contains(word.as_str());
                let times = text.matches(word.as_str()).count();
                if !(near_path || in_summary || times > 0) {
                    every = false;
                    break;
                }
                score += 12 * usize::from(in_path)
                    + 6 * usize::from(near_path)
                    + 4 * usize::from(in_summary)
                    + times.min(5);
            }
            if every {
                found.push((score, order, page));
            }
        }
        found.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        let said = query.join(" ");
        if found.is_empty() {
            return format!(
                "No page holds `{said}`. Try fewer or other words, or read the index: `trustbelt \
                 docs`.\n"
            );
        }
        let total = found.len();
        let shown: Vec<&Page> = found.iter().take(FOUND).map(|(_, _, page)| *page).collect();
        let mut out = format!("The pages that hold `{said}`, the most relevant first:\n");
        out.push_str(&listed(&shown));
        if total > FOUND {
            out.push_str(&format!(
                "\n{} more hold it: add a word to narrow the search.\n",
                total - FOUND
            ));
        }
        out
    }

    /// The refusal of words that name no page: the nearest names, and the pages under the
    /// deepest part of the words that names one.
    fn refusal(&self, said: &[String]) -> String {
        let mut known: Vec<String> = Vec::new();
        for word in said {
            let mut longer = known.clone();
            longer.push(word.clone());
            if self.page(&longer).is_none() {
                break;
            }
            known = longer;
        }
        let place = command_of(&known);
        let mut out = format!("`{}` is no page", command_of(said));
        if said.len() > 3 {
            out.push_str(": a page is named by three words at most");
        }
        let children = self.children(&known);
        if let Some(missing) = said.get(known.len()) {
            let mut near: Vec<(usize, &str)> = children
                .iter()
                .filter_map(|page| page.path.last())
                .map(|name| (distance(missing, name), name.as_str()))
                .filter(|(far, name)| {
                    *far <= 2.max(missing.len() / 3)
                        || name.starts_with(missing.as_str())
                        || missing.starts_with(name)
                })
                .collect();
            near.sort();
            let names: Vec<String> = near
                .iter()
                .take(3)
                .map(|(_, name)| format!("`{name}`"))
                .collect();
            out.push_str(&format!(": `{place}` holds no `{missing}`"));
            if !names.is_empty() {
                out.push_str(&format!("; the nearest: {}", names.join(", ")));
            }
        }
        if children.is_empty()
            && let Some((_, above)) = known.split_last()
        {
            // The deepest page the words name holds no other: the pages beside it.
            out.push_str(&format!(
                ".\n\n`{place}` is a page of its own; the pages beside it, under `{}`:\n{}",
                command_of(above),
                listed(&self.children(above))
            ));
        } else {
            out.push_str(&format!(
                ".\n\nThe pages under `{place}`:\n{}",
                listed(&children)
            ));
        }
        out.push_str("\nOr search them: `trustbelt docs find <words>`.");
        out
    }
}

/// The pages, one a line: the command that prints each, and its summary.
fn listed(pages: &[&Page]) -> String {
    let width = pages
        .iter()
        .map(|page| page.command().len())
        .max()
        .unwrap_or(0);
    pages
        .iter()
        .map(|page| format!("  {:<width$}  {}\n", page.command(), page.summary))
        .collect()
}

/// `text` broken into lines of at most `width` characters, at its spaces.
fn wrapped(text: &str, width: usize) -> String {
    let mut out = String::new();
    let mut line = String::new();
    for word in text.split_whitespace() {
        if !line.is_empty() && line.len() + 1 + word.len() > width {
            out.push_str(&line);
            out.push('\n');
            line.clear();
        }
        if !line.is_empty() {
            line.push(' ');
        }
        line.push_str(word);
    }
    if !line.is_empty() {
        out.push_str(&line);
        out.push('\n');
    }
    out
}

/// The words of a path written with spaces.
fn words(path: &str) -> Vec<String> {
    path.split_whitespace().map(str::to_string).collect()
}

/// How many letters to add, delete or change to make `a` into `b`.
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut previous = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let kept = row[j + 1];
            row[j + 1] = (previous + usize::from(ca != *cb))
                .min(row[j] + 1)
                .min(kept + 1);
            previous = kept;
        }
    }
    row[b.len()]
}

/// What `trustbelt docs <words>` prints, or why it prints nothing.
pub fn docs(said: &[String]) -> Result<bool> {
    let tree = tree();
    if let Some((first, rest)) = said.split_first()
        && first == "find"
    {
        if rest.is_empty() {
            bail!(
                "`trustbelt docs find` takes the words to look for, as `trustbelt docs find \
                 invariant refuses`"
            );
        }
        print!("{}", tree.find(rest));
        return Ok(true);
    }
    match tree.page(said).filter(|_| said.len() <= 3) {
        Some(page) => {
            print!("{}", tree.render(page));
            Ok(true)
        }
        None => bail!("{}", tree.refusal(said)),
    }
}

/// Every page, built from the sources.
fn build() -> Tree {
    let mut pages = vec![Page::new(
        &[],
        "The index: the release, what to read first, and the areas.",
        "",
    )];
    for (area, text) in PROSE {
        let mut written = markdown(area, text);
        match area {
            "blocks" => {
                let rest = written.split_off(1);
                pages.append(&mut written);
                pages.extend(blocks());
                pages.extend(rest);
            }
            "rules" => {
                pages.append(&mut written);
                pages.extend(rules_pages());
            }
            _ => pages.append(&mut written),
        }
        if area == EXAMPLE_AFTER {
            pages.extend(example());
        }
    }
    Tree { pages }
}

/// The heading of a page in a source: its level, its word and its summary.
fn heading(line: &str) -> Option<(usize, &str, &str)> {
    let level = line.chars().take_while(|c| *c == '#').count();
    if !(1..=3).contains(&level) {
        return None;
    }
    let (name, summary) = line[level..].strip_prefix(' ')?.split_once(": ")?;
    let word =
        |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-' || c == '.' || c == '_';
    (!name.is_empty() && name.chars().all(word)).then_some((level, name, summary.trim()))
}

/// The pages of one area's prose: a page for each heading of its source, its text all that
/// stands under it before the next heading. A line `Next:` that names commands says where to go
/// next, and is not printed.
fn markdown(area: &str, text: &str) -> Vec<Page> {
    let mut pages: Vec<Page> = Vec::new();
    let mut path: Vec<String> = Vec::new();
    let mut fenced = false;
    let mut comment = false;
    for line in text.lines() {
        // A comment of the source is for its reader in the repository, and is not printed.
        if !fenced && (comment || line.starts_with("<!--")) {
            comment = !line.contains("-->");
            continue;
        }
        if line.starts_with("```") {
            fenced = !fenced;
        }
        if !fenced && let Some((level, name, summary)) = heading(line) {
            path.truncate(level - 1);
            path.push(name.to_string());
            pages.push(Page {
                path: path.clone(),
                summary: summary.to_string(),
                text: String::new(),
                next: Vec::new(),
            });
            continue;
        }
        let Some(page) = pages.last_mut() else {
            continue;
        };
        if !fenced && let Some(named) = line.strip_prefix("Next: ") {
            for (at, command) in named.split('`').enumerate() {
                if at % 2 == 1
                    && let Some(rest) = command.strip_prefix("trustbelt docs")
                {
                    page.next.push(words(rest));
                }
            }
            continue;
        }
        page.text.push_str(line);
        page.text.push('\n');
    }
    for page in &mut pages {
        page.text = page.text.trim().to_string();
    }
    debug_assert!(pages.first().is_some_and(|page| page.path == [area]));
    pages
}

/// `text` cut at its blank lines into pieces that each fit a page; one piece where it fits whole.
fn pieces(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut piece = String::new();
    for paragraph in text.trim().split("\n\n") {
        let longer = if piece.is_empty() {
            paragraph.to_string()
        } else {
            format!("{piece}\n\n{paragraph}")
        };
        if !piece.is_empty() && (longer.lines().count() > PIECE_LINES || longer.len() > PIECE_BYTES)
        {
            out.push(std::mem::take(&mut piece));
            piece = paragraph.to_string();
        } else {
            piece = longer;
        }
    }
    if !piece.is_empty() {
        out.push(piece);
    }
    out
}

/// The pages of `text` under `path`, named `name` where it fits one page and `name-1`, `name-2`,
/// .. where it is split, each said to be the part it is.
fn split_pages(
    path: &[&str],
    name: &str,
    summary: &str,
    text: &str,
    wrap: impl Fn(&str) -> String,
) -> Vec<Page> {
    let pieces = pieces(text);
    let count = pieces.len();
    pieces
        .iter()
        .enumerate()
        .map(|(at, piece)| {
            let mut full: Vec<&str> = path.to_vec();
            let word = if count == 1 {
                name.to_string()
            } else {
                format!("{name}-{}", at + 1)
            };
            full.push(&word);
            let said = if count == 1 {
                format!("{summary}.")
            } else {
                format!("{summary}, part {} of {count}.", at + 1)
            };
            Page::new(&full, said, wrap(piece))
        })
        .collect()
}

/// The pages of the blocks: each block, and under it its whole, its head, each field and every
/// other form, as the reference of `trustbelt-dsl` gives them.
fn blocks() -> Vec<Page> {
    let mut pages = Vec::new();
    for block in trustbelt_dsl::reference::BLOCKS {
        let Some(explained) = trustbelt_dsl::reference::explained(block) else {
            continue;
        };
        pages.push(Page::new(
            &["blocks", block],
            explained.summary,
            explained.says,
        ));
        for part in explained.parts {
            pages.push(Page::new(
                &["blocks", block, &part.name],
                part.summary,
                part.text,
            ));
        }
    }
    pages
}

/// `text` indented by four spaces, a case as Markdown shows code.
fn indented(text: &str) -> String {
    text.lines()
        .map(|line| {
            if line.is_empty() {
                "\n".to_string()
            } else {
                format!("    {line}\n")
            }
        })
        .collect()
}

/// The pages of the rules: each rule with why, what it holds for and what it reads, and under it
/// what it holds in full, a case it accepts and a case it rejects.
fn rules_pages() -> Vec<Page> {
    let mut pages = Vec::new();
    for rule in &rules::RULES {
        let name = rule.name;
        pages.push(Page::new(
            &["rules", name],
            rule.summary,
            format!(
                "{}\n\nWhy: {}\n\nHolds for: {}\n\nReads: {}",
                rule.holds,
                rule.why,
                rules::held(rule),
                rules::reads(rule)
            ),
        ));
        if !rule.fine.is_empty() {
            pages.extend(split_pages(
                &["rules", name],
                "full",
                &format!("What `{name}` holds, in full"),
                rule.fine,
                |piece| piece.to_string(),
            ));
        }
        for (word, said, case) in [
            ("accepted", "accepts", rule.accepted),
            ("rejected", "rejects", rule.rejected),
        ] {
            pages.extend(split_pages(
                &["rules", name],
                word,
                &format!("A case `{name}` {said}"),
                case,
                indented,
            ));
        }
    }
    pages
}

/// A sentence of a doc comment as a summary: its first sentence, or its first clause where that
/// is long.
fn sentence(text: &str) -> String {
    let first = text
        .split(". ")
        .next()
        .unwrap_or(text)
        .trim_end_matches('.');
    let short = if first.len() > 90 {
        first
            .split([',', ';', ':'])
            .next()
            .unwrap_or(first)
            .to_string()
    } else {
        first.to_string()
    };
    format!("{}.", short.trim())
}

/// The doc comment that opens a block's text, joined into one line.
fn doc_comment(text: &str) -> String {
    text.lines()
        .map(str::trim)
        .skip_while(|line| !line.starts_with("///"))
        .take_while(|line| line.starts_with("///"))
        .map(|line| line.trim_start_matches("///").trim())
        .collect::<Vec<_>>()
        .join(" ")
}

/// The pages of the example: the shop's doc comment, then each of its blocks, the proof and the
/// scenarios, each a page or split along its blank lines.
fn example() -> Vec<Page> {
    let mut pages = Vec::new();
    let overview: Vec<&str> = SHOP
        .lines()
        .take_while(|line| line.starts_with("//!"))
        .map(|line| line.trim_start_matches("//!").trim_start())
        .collect();
    pages.push(Page::new(
        &["example"],
        "The shop, a complete domain, a block at a time.",
        format!(
            "{}\n\nEvery block of the shop is a page below, as its source writes it. The other \
             examples the pages name (the lender, the tool hire, the pair) are quoted where a page \
             needs them.",
            overview.join("\n").trim()
        ),
    ));
    // Each item of the source: what stands between two blank lines outside a block, or a block
    // whole, from `name! {` to the brace that closes it, braces in comments aside.
    let mut items: Vec<String> = Vec::new();
    let mut current = String::new();
    let mut depth = 0usize;
    for line in SHOP.lines().skip(overview.len()) {
        let code = line.split("//").next().unwrap_or_default();
        let opened = code.matches('{').count();
        let closed = code.matches('}').count();
        if depth > 0 {
            current.push_str(line);
            current.push('\n');
            depth = (depth + opened).saturating_sub(closed);
            if depth == 0 {
                items.push(std::mem::take(&mut current));
            }
            continue;
        }
        if line.trim().is_empty() {
            if !current.trim().is_empty() {
                items.push(std::mem::take(&mut current));
            }
            current.clear();
            continue;
        }
        if line.ends_with("! {") && !line.starts_with(' ') {
            if !current.trim().is_empty() {
                items.push(std::mem::take(&mut current));
            }
            depth = opened.saturating_sub(closed);
        }
        current.push_str(line);
        current.push('\n');
    }
    if !current.trim().is_empty() {
        items.push(current);
    }
    let fence = |code: &str| format!("```rust\n{}\n```", code.trim_end());
    let mut scenarios: Vec<String> = Vec::new();
    let mut named: Vec<(String, String, String)> = Vec::new();
    for item in items {
        let first = item.lines().next().unwrap_or_default();
        let declared = item
            .lines()
            .skip(1)
            .map(str::trim)
            .find(|line| !line.starts_with("//") && !line.is_empty())
            .and_then(|line| line.split([' ', '{', '(']).next())
            .unwrap_or_default()
            .to_string();
        let said = sentence(&doc_comment(&item));
        let (name, summary) = if first.starts_with("use ") || first.starts_with("#[") {
            (
                "imports".to_string(),
                "What the shop imports: the blocks, `vstd`, and the frame's names its proof reads."
                    .to_string(),
            )
        } else if first.starts_with("value_objects!") {
            (
                "values".to_string(),
                "`value_objects!`: every value the shop holds.".to_string(),
            )
        } else if first.starts_with("verus!") {
            (
                "proof".to_string(),
                format!("`verus!`, a proof by hand: {said}"),
            )
        } else if first.starts_with("scenario!") {
            scenarios.push(item);
            continue;
        } else {
            let macro_name = first.trim_end_matches(" {");
            let name = if macro_name == "bounded_context!" {
                "context".to_string()
            } else {
                small_words(&declared)
            };
            (name, format!("`{macro_name}` {declared}: {said}"))
        };
        named.push((name, summary, item));
    }
    for (name, summary, item) in named {
        pages.extend(split_pages(
            &["example"],
            &name,
            summary.trim_end_matches('.'),
            &item,
            fence,
        ));
    }
    // The scenarios, as many to a page as fit.
    let joined = scenarios.join("\n");
    let mut taken = split_pages(
        &["example"],
        "scenarios",
        "`scenario!`: the shop's scenarios, one history from the shop before anything happened",
        &joined,
        fence,
    );
    pages.append(&mut taken);
    pages
}

/// `PlaceOrder` as `place-order`.
fn small_words(name: &str) -> String {
    let mut out = String::new();
    for (at, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() && at > 0 {
            out.push('-');
        }
        out.push(c.to_ascii_lowercase());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The most lines a page prints.
    const LINES: usize = 60;

    /// The most bytes a page prints.
    const BYTES: usize = 4500;

    /// The most lines the index prints.
    const INDEX_LINES: usize = 30;

    /// Every page the tree holds prints at most 60 lines and 4,500 bytes, the index at most 30
    /// lines; each is named by three words at most, of small letters, digits, `-`, `.` and `_`,
    /// and by no path another page has; and each has a summary of one line.
    #[test]
    fn every_page_is_small_and_named_once() {
        let tree = tree();
        let mut paths = std::collections::BTreeSet::new();
        let mut large = Vec::new();
        for page in &tree.pages {
            assert!(page.path.len() <= 3, "{}", page.command());
            assert!(
                paths.insert(page.path.clone()),
                "two pages are `{}`",
                page.command()
            );
            assert!(
                !page.summary.is_empty() && !page.summary.contains('\n'),
                "`{}` has no summary of one line",
                page.command()
            );
            assert!(
                page.path.iter().all(|word| word != "find"),
                "`{}` takes the word of the search",
                page.command()
            );
            let printed = tree.render(page);
            let lines = printed.lines().count();
            let most = if page.path.is_empty() {
                INDEX_LINES
            } else {
                LINES
            };
            if lines > most || printed.len() > BYTES {
                large.push(format!(
                    "{}: {lines} lines, {} bytes",
                    page.command(),
                    printed.len()
                ));
            }
        }
        assert!(
            large.is_empty(),
            "pages too large: split each along its structure\n{}",
            large.join("\n")
        );
        assert!(tree.pages.len() > 100, "{} pages", tree.pages.len());
    }

    /// Each page above another is reached from the page above it, and each area from the index.
    #[test]
    fn every_page_hangs_from_the_index() {
        let tree = tree();
        for page in &tree.pages {
            if let Some((_, above)) = page.path.split_last() {
                assert!(
                    tree.page(above).is_some(),
                    "`{}` stands under no page",
                    page.command()
                );
            }
        }
    }

    /// Every command `trustbelt docs ..` a page prints names a page, or is a search.
    #[test]
    fn every_command_a_page_prints_names_a_page() {
        let tree = tree();
        let mut broken = Vec::new();
        for page in &tree.pages {
            for command in commands(&tree.render(page)) {
                if !resolves(tree, &command) {
                    broken.push(format!("{}: `{command}`", page.command()));
                }
            }
        }
        assert!(broken.is_empty(), "{}", broken.join("\n"));
    }

    /// Each `trustbelt docs ..` written between backticks in `text`, its words joined by single
    /// spaces.
    pub(crate) fn commands(text: &str) -> Vec<String> {
        text.split('`')
            .skip(1)
            .step_by(2)
            .filter(|span| span.starts_with("trustbelt docs"))
            .map(|span| span.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect()
    }

    /// Whether `trustbelt docs ..` prints a page or a search.
    pub(crate) fn resolves(tree: &Tree, command: &str) -> bool {
        let said = words(command.trim_start_matches("trustbelt docs"));
        match said.split_first() {
            Some((first, rest)) if first == "find" => !rest.is_empty(),
            _ => said.len() <= 3 && tree.page(&said).is_some(),
        }
    }

    /// The search finds a form by its words, the most relevant first, and says so where nothing
    /// holds them.
    #[test]
    fn find_lists_the_pages_that_hold_the_words() {
        let tree = tree();
        let found = tree.find(&words("steps left"));
        let first = found.lines().nth(1).unwrap_or_default();
        assert!(
            first.contains("trustbelt docs blocks aggregate steps-left"),
            "{found}"
        );
        assert!(found.lines().count() <= FOUND + 4, "{found}");
        assert!(tree.find(&words("zzzqqq")).starts_with("No page holds"));
    }

    /// A word that names no page is refused with the nearest names and the pages that are there.
    #[test]
    fn an_unknown_page_is_refused_with_the_nearest_names() {
        let tree = tree();
        let refusal = tree.refusal(&words("blocks agregate"));
        assert!(refusal.contains("the nearest: `aggregate`"), "{refusal}");
        assert!(
            refusal.contains("trustbelt docs blocks command"),
            "{refusal}"
        );
        let refusal = tree.refusal(&words("proofs statement x y"));
        assert!(refusal.contains("three words at most"), "{refusal}");
    }
}
