//! `trustbelt fmt`: the imports of a domain crate (`imports`), rustfmt for the code outside
//! `verus!`, verusfmt for the code inside it.
//!
//! rustfmt skips the body of a macro, and verusfmt run without rustfmt changes only that body,
//! so the two together format a file once.
//!
//! Each file the rule `unparsed` reads is parsed first, with the parser of that rule: a file that
//! does not parse is reported in that rule's words, and its crate is given to neither formatter,
//! so that an author meets the tool's words for it and not rustfmt's.
//!
//! The text of a block of the frame (`value_objects!`, `aggregate!`, `command!`,
//! `bounded_context!`, `scenario!`) is left as the author wrote it: its columns are laid out by
//! hand to read as a table, rustfmt does not format a macro's input, and the tool formats none.
//! verusfmt is given each file with the text of every block set aside, so a block it could not
//! read never fails the format gate.

use anyhow::Result;
use cargo_metadata::Package;
use std::path::{Path, PathBuf};

use crate::rules::Finding;
use crate::run::{self, Tools};
use crate::workspace;

/// The `.rs` files of a package that hold `verus!`: of a proved crate (the frame and the domain
/// crates) alone. Another crate, such as this tool or the frame's macros, only names `verus!` in
/// its strings and tests, and verusfmt formats nothing in it.
fn verus_files(package: &Package) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    if !workspace::proved(package) {
        return Ok(files);
    }
    for path in workspace::rust_files(package)? {
        if std::fs::read_to_string(&path)?.contains("verus!") {
            files.push(path);
        }
    }
    Ok(files)
}

/// The byte offset of each line's start in a text, lines counted from 1 as spans count them.
pub fn line_starts(text: &str) -> Vec<usize> {
    std::iter::once(0)
        .chain(text.match_indices('\n').map(|(at, _)| at + 1))
        .collect()
}

/// The byte offset of a line and a column, counted in characters, as a span gives them.
pub fn offset(text: &str, starts: &[usize], at: proc_macro2::LineColumn) -> Option<usize> {
    let start = *starts.get(at.line.checked_sub(1)?)?;
    let line = &text[start..];
    match line.char_indices().nth(at.column) {
        Some((index, _)) => Some(start + index),
        None => Some(start + line.len()),
    }
}

/// The text with the inside of every block of the frame at the top of the file set aside: each
/// replaced by a placeholder, and the insides, in order. `None` when the file does not parse, or
/// a block cannot be found in it exactly.
fn set_aside(text: &str) -> Option<(String, Vec<String>)> {
    let file = verus_syn::parse_file(text).ok()?;
    let starts = line_starts(text);
    let mut ranges = Vec::new();
    for item in &file.items {
        let verus_syn::Item::Macro(macro_) = item else {
            continue;
        };
        let name = macro_.mac.path.segments.last()?.ident.to_string();
        if !crate::blocks::is_block_name(&name) {
            continue;
        }
        let span = match &macro_.mac.delimiter {
            verus_syn::MacroDelimiter::Brace(brace) => brace.span,
            verus_syn::MacroDelimiter::Paren(paren) => paren.span,
            verus_syn::MacroDelimiter::Bracket(bracket) => bracket.span,
        };
        let open = offset(text, &starts, span.open().start())? + 1;
        let close = offset(text, &starts, span.close().start())?;
        ranges.push((open, close));
    }
    let mut shielded = String::new();
    let mut insides = Vec::new();
    let mut from = 0;
    for (index, (open, close)) in ranges.into_iter().enumerate() {
        if open > close || open < from {
            return None;
        }
        shielded.push_str(&text[from..open]);
        shielded.push_str(&format!(" trustbelt_block_set_aside_{index} "));
        insides.push(text[open..close].to_string());
        from = close;
    }
    shielded.push_str(&text[from..]);
    Some((shielded, insides))
}

/// The text of a file with the inside of `verus!` formatted, and the text of every block of the
/// frame left as written. verusfmt reports some of its errors by panicking; such a panic is
/// caught and returned as an error, so the file becomes a finding and the tool goes on.
pub fn verusfmt(path: &Path, text: &str) -> Result<String> {
    let Some((shielded, insides)) = set_aside(text) else {
        return verusfmt_whole(path, text);
    };
    let mut formatted = verusfmt_whole(path, &shielded)?;
    for (index, inside) in insides.iter().enumerate() {
        let placeholder = format!(" trustbelt_block_set_aside_{index} ");
        let written = format!("trustbelt_block_set_aside_{index}");
        let found = formatted.matches(&written).count();
        if found != 1 {
            // verusfmt moved what it was given: format the file as it stands.
            return verusfmt_whole(path, text);
        }
        formatted = if formatted.contains(&placeholder) {
            formatted.replacen(&placeholder, inside, 1)
        } else {
            formatted.replacen(&written, inside, 1)
        };
    }
    Ok(formatted)
}

/// verusfmt on the whole text.
fn verusfmt_whole(path: &Path, text: &str) -> Result<String> {
    let options = verusfmt::RunOptions {
        file_name: Some(path.display().to_string()),
        run_rustfmt: false,
        rustfmt_config: verusfmt::RustFmtConfig {
            rustfmt_toml: None,
            edition: "2024".into(),
        },
    };
    match quietly(|| verusfmt::run(text, options)) {
        Ok(Ok(formatted)) => Ok(formatted),
        Ok(Err(report)) => Err(anyhow::anyhow!("{report:?}")),
        Err(why) => Err(anyhow::anyhow!(
            "verusfmt stopped on it ({why}): the file holds syntax verusfmt does not support; \
             write it another way"
        )),
    }
}

/// Runs `f`, and turns a panic into its message, without printing it.
fn quietly<T>(f: impl FnOnce() -> T) -> std::result::Result<T, String> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    std::panic::set_hook(hook);
    outcome.map_err(|payload| {
        payload
            .downcast_ref::<&str>()
            .map(ToString::to_string)
            .or_else(|| payload.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "a panic without a message".to_string())
    })
}

/// The files of the packages `parsed` that do not parse as Verus, each the finding the rule
/// `unparsed` gives it, with the package it is of. The gate `format` runs first, so an author
/// meets the tool's words for a file that does not parse, and not rustfmt's.
fn unparsed<'a>(root: &Path, parsed: &[&'a Package]) -> Result<Vec<(&'a Package, Finding)>> {
    let mut found = Vec::new();
    for package in parsed {
        for path in crate::modules::files(package)?.files {
            if let Err(error) = verus_syn::parse_file(&std::fs::read_to_string(&path)?) {
                let finding = Finding {
                    rule: "unparsed",
                    path: path.strip_prefix(root).unwrap_or(&path).to_path_buf(),
                    line: error.span().start().line,
                    message: crate::rules::unparsed(&error),
                };
                found.push((*package, finding));
            }
        }
    }
    Ok(found)
}

/// Formats the packages, or with `check` reports what is not formatted. `all` formats the whole
/// workspace with rustfmt; otherwise only the packages given. A file of `parsed` (the packages the
/// rule `unparsed` holds) that does not parse is reported as that rule reports it, and its package
/// is given to neither formatter. Says whether everything was formatted.
pub fn format(
    tools: &Tools,
    root: &Path,
    packages: &[&Package],
    domains: &[&Package],
    parsed: &[&Package],
    all: bool,
    check: bool,
) -> Result<bool> {
    let refused = unparsed(root, parsed)?;
    for (_, finding) in &refused {
        println!("{finding}");
    }
    let read = |package: &Package| !refused.iter().any(|(p, _)| p.id == package.id);
    let packages: Vec<&Package> = packages.iter().copied().filter(|p| read(p)).collect();
    // The imports first, so that rustfmt sorts what the tool writes.
    let mut imported = true;
    for package in domains.iter().filter(|p| read(p)) {
        // What a tie or a `joins` of the crate names, as the compiler gathers it.
        let dependencies: Vec<&Package> = domains
            .iter()
            .copied()
            .filter(|d| {
                d.id != package.id
                    && package
                        .dependencies
                        .iter()
                        .any(|dep| dep.name == d.name.as_str())
            })
            .collect();
        crate::blocks::show_dependencies(&dependencies)?;
        imported &= crate::imports::imports(package, root, check)?;
    }
    let mut formatted = imported && refused.is_empty();
    if !packages.is_empty() {
        let mut rustfmt = tools.cargo(root, &["fmt"])?;
        if all && refused.is_empty() {
            rustfmt.arg("--all");
        } else {
            rustfmt.args(packages.iter().flat_map(|p| ["-p", p.name.as_str()]));
        }
        if check {
            rustfmt.args(["--", "--check"]);
        }
        formatted &= run::status(rustfmt)?.success();
    }
    for package in &packages {
        for path in verus_files(package)? {
            let shown = path.strip_prefix(root).unwrap_or(&path).to_path_buf();
            let text = std::fs::read_to_string(&path)?;
            let wanted = match verusfmt(&shown, &text) {
                Ok(wanted) => wanted,
                Err(error) => {
                    eprintln!(
                        "fmt: {}: verusfmt cannot read it:\n{error}",
                        shown.display()
                    );
                    formatted = false;
                    continue;
                }
            };
            if wanted == text {
                continue;
            }
            if check {
                println!(
                    "fmt: {}: the inside of `verus!` is not formatted; run `trustbelt fmt`",
                    shown.display()
                );
                formatted = false;
            } else {
                std::fs::write(&path, wanted)?;
                println!("fmt: {}: formatted inside `verus!`", shown.display());
            }
        }
    }
    Ok(formatted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use anyhow::Context;

    #[test]
    fn a_panic_of_verusfmt_is_an_error_and_not_a_crash() {
        // verusfmt meets `union` with `todo!()`.
        let refused = verusfmt(Path::new("src/lib.rs"), "verus! {\nunion U { a: u8 }\n}\n");
        let message = refused.err().map(|e| e.to_string()).unwrap_or_default();
        assert!(message.starts_with("verusfmt stopped on it ("), "{message}");
    }

    /// A block's text is left as the author wrote it, laid out by hand, however it is spaced:
    /// neither rustfmt nor verusfmt formats the input of a macro other than `verus!`, and the
    /// tool formats none either. The inside of `verus!` beside it is formatted.
    #[test]
    fn the_text_of_a_block_is_left_as_written() -> Result<()> {
        let blocks = "use trustbelt_macros::{aggregate, value_objects};\nuse vstd::prelude::*;\n\n\
                      value_objects! {\n    Reopens(u8) {   const TWO=2;\n        \
                      fn at_most_two(self)->bool{self<=TWO}\n    }\n}\n\n\
                      aggregate! {\n  Ticket{Open{reopens:Reopens},Closed}\n    \
                      handles: Reopen,\n    initial: Open { reopens: Reopens::TWO },\n    \
                      may become {\n        Open => itself | Closed,\n        \
                      Closed               => itself,\n    }\n}\n\n";
        let text = format!(
            "{blocks}verus! {{\n\npub open spec fn f(r: Reopens)->bool {{ r.spec_at_most_two() }}\n\n}} // verus!\n"
        );
        let formatted = verusfmt(Path::new("src/lib.rs"), &text)?;
        assert!(formatted.starts_with(blocks), "{formatted}");
        // verusfmt is never given a block's text: each is set aside, and put back as written.
        let (shielded, insides) = set_aside(&text).context("the file parses")?;
        assert_eq!(insides.len(), 2);
        assert!(insides[1].contains("Closed               => itself,"));
        assert!(!shielded.contains("Reopens(u8)"), "{shielded}");
        assert!(
            shielded.contains("value_objects! { trustbelt_block_set_aside_0 }"),
            "{shielded}"
        );
        assert!(shielded.contains("r.spec_at_most_two()"), "{shielded}");
        assert!(
            formatted
                .contains("pub open spec fn f(r: Reopens) -> bool {\n    r.spec_at_most_two()\n}"),
            "{formatted}"
        );
        Ok(())
    }

    #[test]
    fn a_formatted_file_comes_back_unchanged() -> Result<()> {
        let text = "verus! {\n\nfn f() {\n}\n\n} // verus!\n";
        assert_eq!(verusfmt(Path::new("src/lib.rs"), text)?, text);
        Ok(())
    }
}
