//! `trustbelt document`: the document generated from the blocks of a domain crate and the helper
//! formulas they call, in the crate's directory: an index, `DOMAIN.md`, and a file for each
//! aggregate in `DOMAIN/` beside it; and the gate that fails when a file of it is missing, is not
//! what they give today, or is the file of no aggregate.
//!
//! The document is written by the frame's own `trustbelt-dsl` from the blocks as its parser
//! reads them, found here as `expand` finds them: in the crate's files in the order of its
//! modules; and from the helper formulas written by hand beside them that the blocks name, each
//! handed with its doc comment and its text as written (`by_hand`). The document is read by
//! people; it is never an input to a proof or to a rule.

use anyhow::{Context, Result, bail};
use cargo_metadata::Package;
use std::path::{Path, PathBuf};
use trustbelt_dsl::document::{self, Block, ByHand, DIRECTORY, Helper, INDEX, Page, SharedValues};
use verus_syn::spanned::Spanned;
use verus_syn::{File, Item};

use crate::blocks;
use crate::rules::Import;
use crate::workspace::{Kind, Workspace};

/// The document, as it names itself in what the tool prints: its index and its directory. No
/// setting names either.
pub const FILES: &str = "DOMAIN.md and DOMAIN/";

/// What is current, as the tool says it: the index and the directory of a bounded context's
/// document, or the index alone of the document of a crate of shared values, which has no
/// aggregate.
fn what_is_current(pages: &[Page]) -> String {
    if pages.iter().any(|page| page.path != INDEX) {
        format!("{FILES} are")
    } else {
        format!("{INDEX} is")
    }
}

/// What `document` does with the document.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Print,
    Write,
    Check,
}

/// The frame's blocks of one file, in order, with where each stands.
fn blocks_in(shown: &Path, text: &str) -> Result<Vec<Block>> {
    let file: File = verus_syn::parse_file(text)
        .map_err(|error| anyhow::anyhow!("{} does not parse: {error}", shown.display()))?;
    let mut imports: Vec<Import> = Vec::new();
    for item in &file.items {
        if let Item::Use(used) = item {
            crate::rules::imports_of(&used.tree, &mut Vec::new(), false, &mut imports);
        }
    }
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Macro(macro_) = item else { continue };
        let Some((name, Ok(()))) = blocks::block_call(&macro_.mac.path, &imports) else {
            continue;
        };
        found.push(Block {
            macro_name: name,
            tokens: macro_.mac.tokens.clone(),
            at: format!("{}:{}", shown.display(), item.span().start().line),
        });
    }
    Ok(found)
}

/// The directory of a crate, where its document stands.
fn directory_of(package: &Package) -> PathBuf {
    package
        .manifest_path
        .parent()
        .map(|dir| dir.as_std_path().to_path_buf())
        .unwrap_or_default()
}

/// The files of a crate, each `(path from the root, text)`, in the order of its modules.
fn texts_of(workspace: &Workspace, package: &Package) -> Result<Vec<(PathBuf, String)>> {
    let root = workspace.root();
    let mut texts = Vec::new();
    for path in crate::modules::files(package)?.files {
        let shown = path.strip_prefix(root).unwrap_or(&path).to_path_buf();
        let text = std::fs::read_to_string(&path)?;
        texts.push((shown, text));
    }
    Ok(texts)
}

/// How many commands the bounded context of a crate holds: the rows of `commands` of each
/// `bounded_context!` block of the crate, the declaring block's and each part's, each row starting
/// with `external` or `internal`; none in a crate without one. `verify` reads it to choose how many
/// threads Verus proves with.
pub fn commands_of(workspace: &Workspace, package: &Package) -> Result<usize> {
    let mut count = 0;
    for (shown, text) in texts_of(workspace, package)? {
        for block in blocks_in(&shown, &text)? {
            if block.macro_name == "bounded_context" {
                count += rows_of_commands(&block.tokens);
            }
        }
    }
    Ok(count)
}

/// What a crate ties: the crate of a tie, or of a `joins`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tied {
    Tie,
    Joins,
}

/// Whether a crate holds a tie or a `joins`, from the heads of its blocks; `None` for any other.
pub fn tied_of(workspace: &Workspace, package: &Package) -> Result<Option<Tied>> {
    for (shown, text) in texts_of(workspace, package)? {
        for block in blocks_in(&shown, &text)? {
            if block.macro_name != "bounded_context" {
                continue;
            }
            match crate::blocks::head_of(&block.tokens) {
                crate::blocks::Head::Tie { .. } => return Ok(Some(Tied::Tie)),
                crate::blocks::Head::Joins { .. } => return Ok(Some(Tied::Joins)),
                _ => {}
            }
        }
    }
    Ok(None)
}

/// The rows of the `commands { .. }` of a block's tokens.
fn rows_of_commands(tokens: &proc_macro2::TokenStream) -> usize {
    use proc_macro2::{Delimiter, TokenTree};
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    trees
        .windows(2)
        .filter_map(|two| match two {
            [TokenTree::Ident(word), TokenTree::Group(rows)]
                if word == "commands" && rows.delimiter() == Delimiter::Brace =>
            {
                Some(
                    rows.stream()
                        .into_iter()
                        .filter(|tree| {
                            matches!(tree, TokenTree::Ident(word) if word == "external" || word == "internal")
                        })
                        .count(),
                )
            }
            _ => None,
        })
        .sum()
}

/// The path from one directory to another, both under the workspace's root, with `/`: from
/// `example/pair/ordering` to `example/pair/values` is `../values`.
fn relative(from: &Path, to: &Path) -> String {
    let from: Vec<_> = from.components().collect();
    let to: Vec<_> = to.components().collect();
    let common = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    let mut parts: Vec<String> = vec!["..".to_string(); from.len() - common];
    parts.extend(
        to[common..]
            .iter()
            .map(|part| part.as_os_str().to_string_lossy().to_string()),
    );
    parts.join("/")
}

/// A crate of shared values a domain crate depends on, as its document reads it: its name, the
/// path from the crate's directory to its document, and its files.
struct Shared {
    package: String,
    document: String,
    texts: Vec<(PathBuf, String)>,
}

/// The document a domain crate's blocks and the helper formulas they call give today, the index
/// first: of its bounded context, or of the values of a crate of shared values; `None` when it
/// is neither.
pub fn generated(workspace: &Workspace, package: &Package) -> Result<Option<Vec<Page>>> {
    let texts = texts_of(workspace, package)?;
    let here = directory_of(package);
    let mut shared = Vec::new();
    for dependency in workspace.domain_dependencies(package) {
        let there = directory_of(dependency);
        shared.push(Shared {
            package: dependency.name.to_string(),
            document: format!("{}/{INDEX}", relative(&here, &there)),
            texts: texts_of(workspace, dependency)?,
        });
    }
    document_of(package.name.as_str(), &texts, &shared)
}

/// The document the blocks of these files and the helper formulas they name give, each `(path,
/// text)`, with the helpers of the crates of shared values the crate depends on, or `None` when
/// they hold neither a `bounded_context!` nor the values of a crate of shared values alone; or
/// why it cannot be written.
fn document_of(
    package: &str,
    texts: &[(PathBuf, String)],
    shared: &[Shared],
) -> Result<Option<Vec<Page>>> {
    let mut all = Vec::new();
    let mut by_hand = ByHand::default();
    for (shown, text) in texts {
        all.extend(blocks_in(shown, text)?);
        let found = crate::by_hand::by_hand(shown, text);
        by_hand.helpers.extend(found.helpers);
        by_hand.codes.extend(found.codes);
        by_hand.lemmas.extend(found.lemmas);
    }
    let cannot = |refusal| anyhow::anyhow!("the document cannot be written: {refusal}");
    if let Some(pages) = document::values_document(package, &all, &by_hand).map_err(cannot)? {
        return Ok(Some(pages));
    }
    // A crate of a tie, or of a `joins`: a document of its own, and each context keeps its own.
    if let Some(pages) = document::tied::document(package, &all, &by_hand.lemmas).map_err(cannot)? {
        return Ok(Some(pages));
    }
    for crate_ in shared {
        for (shown, text) in &crate_.texts {
            let found = crate::by_hand::by_hand(shown, text);
            by_hand
                .helpers
                .extend(found.helpers.into_iter().map(|helper| Helper {
                    from: Some(crate_.package.clone()),
                    ..helper
                }));
            by_hand.codes.extend(found.codes);
        }
        by_hand.shared.push(SharedValues {
            package: crate_.package.clone(),
            document: crate_.document.clone(),
        });
    }
    // A part is read on its own at its own block before the context is gathered, so a refusal
    // of a malformed part names the part's file and line.
    document::document(package, &all, &by_hand).map_err(cannot)
}

/// The files of `DOMAIN/` in a crate's directory that the document would hold, `.md` files,
/// by name in order; none when the directory is missing.
fn written_files(directory: &Path) -> Result<Vec<String>> {
    let mut names = Vec::new();
    let Ok(entries) = std::fs::read_dir(directory.join(DIRECTORY)) else {
        return Ok(names);
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().to_string();
        if entry.path().is_file() && name.ends_with(".md") {
            names.push(name);
        }
    }
    names.sort();
    Ok(names)
}

/// The document of one crate, measured against its files: what is wrong with each, one finding
/// to a file, in the order of the document and then of the files of no aggregate; none when
/// every file is what the blocks give.
fn stale(workspace: &Workspace, package: &Package, pages: &[Page]) -> Result<Vec<String>> {
    let directory = directory_of(package);
    let shown = |path: &str| {
        let full = directory.join(path);
        full.strip_prefix(workspace.root())
            .unwrap_or(&full)
            .display()
            .to_string()
    };
    let how = format!(
        "write it with `trustbelt document -p {} --write`",
        package.name
    );
    let mut found = Vec::new();
    for page in pages {
        match std::fs::read_to_string(directory.join(&page.path)) {
            Ok(written) if written == page.text => {}
            Ok(written) => {
                let line = written
                    .lines()
                    .zip(page.text.lines())
                    .position(|(a, b)| a != b)
                    .unwrap_or_else(|| written.lines().count().min(page.text.lines().count()))
                    + 1;
                found.push(format!(
                    "{} is not what the blocks of `{}` and the helper formulas they call give \
                     today (it differs from line {line}): {how}",
                    shown(&page.path),
                    package.name
                ));
            }
            Err(_) => found.push(format!("{} is missing: {how}", shown(&page.path))),
        }
    }
    for name in written_files(&directory)? {
        let path = format!("{DIRECTORY}/{name}");
        if !pages.iter().any(|page| page.path == path) {
            found.push(format!(
                "{} is the file of no aggregate of `{}`: `trustbelt document -p {} --write` \
                 removes it",
                shown(&path),
                package.name,
                package.name
            ));
        }
    }
    Ok(found)
}

/// Writes every file of the document and removes each `.md` file of `DOMAIN/` that is the file
/// of no aggregate; what it wrote and removed, each in a line.
fn write(package: &Package, pages: &[Page]) -> Result<Vec<String>> {
    let directory = directory_of(package);
    std::fs::create_dir_all(directory.join(DIRECTORY))
        .with_context(|| format!("cannot create {}", directory.join(DIRECTORY).display()))?;
    let mut said = Vec::new();
    for page in pages {
        let path = directory.join(&page.path);
        std::fs::write(&path, &page.text)
            .with_context(|| format!("cannot write {}", path.display()))?;
        said.push(format!("document: wrote {}", path.display()));
    }
    for name in written_files(&directory)? {
        let path = format!("{DIRECTORY}/{name}");
        if !pages.iter().any(|page| page.path == path) {
            let full = directory.join(&path);
            std::fs::remove_file(&full)
                .with_context(|| format!("cannot remove {}", full.display()))?;
            said.push(format!(
                "document: removed {}, the file of no aggregate",
                full.display()
            ));
        }
    }
    Ok(said)
}

/// `trustbelt document -p <crate>`: prints the document, writes it, or checks its files.
pub fn document(workspace: &Workspace, package: &str, mode: Mode) -> Result<bool> {
    workspace.refuse_other_macros()?;
    let chosen = workspace.chosen(&[package.to_string()])?;
    let package = chosen.first().context("no package")?;
    if workspace.kind(package) != Some(Kind::Domain) {
        bail!(
            "`{}` is not a domain crate: one that sets `[package.metadata.verus] verify = true` \
             and is not the frame; only a domain crate is written in the frame's blocks",
            package.name
        );
    }
    let Some(pages) = generated(workspace, package)? else {
        bail!(
            "`{}` has no `bounded_context!` and is no crate of shared values: the document is \
             that of a bounded context, or of the values of a crate of `value_objects!` alone",
            package.name
        );
    };
    match mode {
        Mode::Print => {
            // Each file under a line that names it, as `head` prints several.
            for (at, page) in pages.iter().enumerate() {
                if at > 0 {
                    println!();
                }
                println!("==> {} <==", page.path);
                print!("{}", page.text);
            }
            Ok(true)
        }
        Mode::Write => {
            for line in write(package, &pages)? {
                println!("{line}");
            }
            Ok(true)
        }
        Mode::Check => {
            let found = stale(workspace, package, &pages)?;
            if found.is_empty() {
                println!(
                    "document: {}: {} current",
                    package.name,
                    what_is_current(&pages)
                );
                return Ok(true);
            }
            for why in found {
                println!("document: {why}");
            }
            Ok(false)
        }
    }
}

/// The gate of `check`: the document of each chosen domain crate that holds a
/// `bounded_context!` is current, every file of it. A domain crate without one has no document,
/// and the gate says so.
pub fn gate(workspace: &Workspace, chosen: &[&Package]) -> Result<bool> {
    let mut current = true;
    let mut any = false;
    for package in chosen {
        if workspace.kind(package) != Some(Kind::Domain) {
            continue;
        }
        any = true;
        let Some(pages) = generated(workspace, package)? else {
            println!(
                "document: {}: no `bounded_context!` and no crate of shared values, so no {INDEX}",
                package.name
            );
            continue;
        };
        let found = stale(workspace, package, &pages)?;
        if found.is_empty() {
            println!(
                "document: {}: {} current",
                package.name,
                what_is_current(&pages)
            );
        }
        for why in found {
            println!("document: {why}");
            current = false;
        }
    }
    if !any {
        println!("document: no domain crate among the chosen packages");
    }
    Ok(current)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A malformed part of a context written in parts is refused at its own block, in its own
    /// file: the lender, with a field of the part of its book left out.
    #[test]
    fn a_refusal_of_a_part_names_the_parts_file_and_line() -> Result<()> {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/lender/domain/src");
        let mut texts = Vec::new();
        for entry in walkdir::WalkDir::new(&source).sort_by_file_name() {
            let entry = entry?;
            if entry.path().extension().is_some_and(|e| e == "rs") {
                let shown = Path::new("src").join(entry.path().strip_prefix(&source)?);
                texts.push((shown, std::fs::read_to_string(entry.path())?));
            }
        }
        assert!(document_of("lender-domain", &texts, &[])?.is_some());
        let ledger = texts
            .iter_mut()
            .find(|(path, _)| path == Path::new("src/ledger.rs"))
            .context("the lender has a ledger")?;
        // The block's first line: `bounded_context!`, before the part's doc comment and head.
        let lines: Vec<&str> = ledger.1.lines().collect();
        let head = lines
            .iter()
            .position(|l| l.contains("part book of Lender;"))
            .context("the ledger holds the part `book`")?;
        let line = lines[..head]
            .iter()
            .rposition(|l| l.starts_with("bounded_context! {"))
            .context("the part `book` is a `bounded_context!`")?
            + 1;
        assert!(ledger.1.contains("\n    policies {\n        Book {"));
        ledger.1 = ledger.1.replacen(
            "\n    policies {\n        Book {",
            "\n    requests: none,\n\n    policies {\n        Book {",
            1,
        );
        let refused = document_of("lender-domain", &texts, &[])
            .err()
            .map(|error| error.to_string())
            .unwrap_or_default();
        assert!(
            refused.starts_with(&format!(
                "the document cannot be written: `bounded_context!` part book of Lender at \
                 src/ledger.rs:{line}: `requests: none` in the part `book` says nothing"
            )),
            "{refused}"
        );
        Ok(())
    }
}
