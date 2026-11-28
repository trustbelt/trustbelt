//! `trustbelt expand`: what each block of a domain crate becomes, as formatted Rust, so that a
//! person or an agent can read what Verus is given.
//!
//! The blocks are expanded by the frame's own `trustbelt-dsl`, the same function the procedural
//! macro calls and the rules read, and formatted by verusfmt; a block is chosen by the name of its
//! macro (`value_objects`) or by a name it declares (`Order`, `RecordPayment`, `Shop`, a
//! scenario's name, or a value of `value_objects!`). A bounded context written in parts is
//! printed gathered with its parts, at the block that declares it, as the rules read it; a part,
//! as the `macro_rules!` that carries its text there, under its own name (`loans`).

use anyhow::{Context, Result, bail};
use proc_macro2::TokenStream;
use std::path::Path;
use verus_syn::spanned::Spanned;
use verus_syn::{File, Item};

use crate::blocks::{self, Head};
use crate::parts::Gathering;
use crate::rules::Import;
use crate::workspace::{Kind, Workspace};

/// One block of a crate: where it stands, the name of its macro, the names it declares, its
/// heading when it needs its own (a part, or a context gathered with its parts), and what it
/// becomes, or why it does not expand; `None` for a block that is not printed, which is not
/// expanded.
struct Found {
    at: String,
    macro_name: String,
    names: Vec<String>,
    what: Option<String>,
    expanded: Option<Result<Expansion, String>>,
}

/// What a block becomes: the tokens it wrote, which verusfmt formats when they are printed, or a
/// text already laid out (a part, printed as its author wrote it).
enum Expansion {
    Tokens(String),
    Printed(String),
}

impl Expansion {
    /// The text printed: tokens formatted inside `verus!`, the slow part of `expand`, done only
    /// for a block that is printed.
    fn text(&self) -> String {
        match self {
            Expansion::Tokens(tokens) => formatted(tokens),
            Expansion::Printed(text) => text.clone(),
        }
    }
}

/// Whether a block is the one asked for: every block when none is named, or the block of that
/// macro or that declares that name.
fn asked_for(block: Option<&str>, macro_name: &str, names: &[String]) -> bool {
    block.is_none_or(|name| macro_name == name || names.iter().any(|n| n == name))
}

/// The blocks of one file, in order, each expanded when it is `asked_for` by `block`. A block of
/// a context written in parts is read with the gatherings of the crate: a declaring block with
/// parts as what its context becomes gathered.
fn blocks_in(
    shown: &Path,
    text: &str,
    gatherings: &[Gathering],
    block: Option<&str>,
) -> Result<Vec<Found>> {
    let file: File = verus_syn::parse_file(text)
        .map_err(|error| anyhow::anyhow!("{} does not parse: {error}", shown.display()))?;
    let mut imports: Vec<Import> = Vec::new();
    for item in &file.items {
        if let Item::Use(used) = item {
            crate::rules::imports_of(&used.tree, &mut Vec::new(), false, &mut imports);
        }
    }
    // The blocks' modules repeat what the file broadcasts beside them, read from its text, as
    // the compiler's expansion reads it from the file.
    trustbelt_dsl::reading(Some(text.to_string()));
    let found = blocks_of(shown, text, &file, &imports, gatherings, block);
    trustbelt_dsl::reading(None);
    found
}

/// The blocks of a file parsed, as `blocks_in` gives them.
fn blocks_of(
    shown: &Path,
    text: &str,
    file: &File,
    imports: &[Import],
    gatherings: &[Gathering],
    block: Option<&str>,
) -> Result<Vec<Found>> {
    let mut found = Vec::new();
    for item in &file.items {
        let Item::Macro(macro_) = item else { continue };
        let Some((name, Ok(()))) = blocks::block_call(&macro_.mac.path, imports) else {
            continue;
        };
        let input = macro_.mac.tokens.clone();
        let names = blocks::declared(&name, &input);
        let line = item.span().start().line;
        if !asked_for(block, &name, &names) {
            found.push(Found {
                at: format!("{}:{}", shown.display(), line),
                macro_name: name,
                names,
                what: None,
                expanded: None,
            });
            continue;
        }
        let head = (name == "bounded_context").then(|| blocks::head_of(&input));
        let (what, expanded) = match head {
            Some(Head::Part { name: part, of }) => (
                Some(format!(
                    "`bounded_context!` part `{}` of `{}` at {}:{line}: the `macro_rules!` that \
                     carries its text to the block that declares `{}`, where the context is \
                     printed gathered",
                    part.0,
                    of.0,
                    shown.display(),
                    of.0
                )),
                match blocks::expand(&name, input.clone()) {
                    Ok(tokens) => Ok(Expansion::Printed(part_printed(&tokens, text, macro_))),
                    Err((line, message)) => Err(format!("line {line}: {message}")),
                },
            ),
            Some(Head::Declaring {
                name: context,
                parts,
            }) if !parts.is_empty() => {
                let gathering = gatherings
                    .iter()
                    .find(|g| g.declaring().path == shown && g.declaring().first == line);
                match gathering {
                    Some(gathering) => (
                        Some(format!(
                            "`bounded_context!` {} at {}:{line}, gathered with its parts ({}), \
                             as the frame's macros write it",
                            context.0,
                            shown.display(),
                            gathering.pieces[1..]
                                .iter()
                                .map(|piece| format!("{}:{}", piece.path.display(), piece.first))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )),
                        gathered_expansion(gathering),
                    ),
                    None => (
                        None,
                        Err(format!(
                            "`parts` of `{}` names a part that no file of the crate holds, so \
                             the context cannot be gathered; `trustbelt check` says which",
                            context.0
                        )),
                    ),
                }
            }
            Some(_) | None => (
                None,
                match blocks::expand(&name, input) {
                    Ok(tokens) => Ok(Expansion::Tokens(tokens.to_string())),
                    Err((line, message)) => Err(format!("line {line}: {message}")),
                },
            ),
        };
        found.push(Found {
            at: format!("{}:{}", shown.display(), line),
            macro_name: name,
            names,
            what,
            expanded: Some(expanded),
        });
    }
    Ok(found)
}

/// What a context gathered with its parts becomes; or why it does not expand, at the file and the
/// line of the author's text.
fn gathered_expansion(gathering: &Gathering) -> Result<Expansion, String> {
    match blocks::expand("bounded_context", gathering.tokens()) {
        Ok(tokens) => Ok(Expansion::Tokens(tokens.to_string())),
        Err((line, message)) => Err(match gathering.place(line) {
            Some((piece, at)) => format!("{}:{at}: {message}", piece.path.display()),
            None => format!(
                "{}:{}: {message}",
                gathering.declaring().path.display(),
                gathering.declaring().first
            ),
        }),
    }
}

/// What a part becomes, printed with the part's text as written in its file: the `macro_rules!`
/// that carries it to the block that declares its context. When that print does not hold the
/// same tokens as what the block wrote, the tokens are printed as they stand.
fn part_printed(expanded: &TokenStream, text: &str, node: &verus_syn::ItemMacro) -> String {
    let raw = format!("{expanded}\n");
    let name = expanded
        .clone()
        .into_iter()
        .skip_while(|tree| !matches!(tree, proc_macro2::TokenTree::Ident(i) if i == "macro_rules"))
        .nth(2)
        .map(|tree| tree.to_string());
    let verus_syn::MacroDelimiter::Brace(brace) = &node.mac.delimiter else {
        return raw;
    };
    let starts = crate::format::line_starts(text);
    let inside = crate::format::offset(text, &starts, brace.span.open().start())
        .zip(crate::format::offset(
            text,
            &starts,
            brace.span.close().start(),
        ))
        .and_then(|(open, close)| text.get(open + 1..close));
    let (Some(name), Some(inside)) = (name, inside) else {
        return raw;
    };
    let printed = format!(
        "#[doc(hidden)]\nmacro_rules! {name} {{\n    \
         (@gathered [$next:path $(, $rest:path)*] $($gathered:tt)*) => {{\n        \
         $next! {{ @gathered [$($rest),*] $($gathered)* {{{inside}}} }}\n    }};\n    \
         ($($gathered:tt)*) => {{\n        \
         ::trustbelt_macros::bounded_context! {{ $($gathered)* {{{inside}}} }}\n    }};\n}}\n\
         #[doc(hidden)]\npub(crate) use {name};\n"
    );
    // The same tokens, whatever their spacing (`,*` in the text is one joint pair).
    let bare = |text: String| text.replace(' ', "");
    let same = printed
        .parse::<TokenStream>()
        .is_ok_and(|tokens| bare(tokens.to_string()) == bare(expanded.to_string()));
    if same { printed } else { raw }
}

/// The text of what a block became, formatted inside `verus!`. What it became is
/// `::vstd::prelude::verus! { .. }`; verusfmt formats the inside of `verus! { .. }`.
fn formatted(written: &str) -> String {
    let inside = written
        .trim()
        .strip_prefix(":: vstd :: prelude :: verus !")
        .map(str::trim)
        .and_then(|rest| rest.strip_prefix('{'))
        .and_then(|rest| rest.strip_suffix('}'));
    let Some(inside) = inside else {
        return format!("{written}\n");
    };
    let text = format!("verus! {{\n{}\n}} // verus!\n", tidy_attributes(inside));
    match crate::format::verusfmt(Path::new("expanded.rs"), &text) {
        Ok(done) => done,
        Err(error) => format!(
            "// verusfmt could not format this ({error}); it is printed as the tokens stand\n{text}"
        ),
    }
}

/// The attributes of tokens printed as text, as a person writes them: `# [doc = " x"]` as a doc
/// comment, `/// x`, on a line of its own, and `# [derive (A , B)]` as `#[derive(A, B)]`.
fn tidy_attributes(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("# [") {
        out.push_str(&rest[..at]);
        let after = &rest[at + 3..];
        // The attribute ends at the `]` that closes it, outside any string.
        let mut depth = 1;
        let mut in_string = false;
        let mut escaped = false;
        let mut end = None;
        for (index, c) in after.char_indices() {
            match (in_string, escaped, c) {
                (true, true, _) => escaped = false,
                (true, false, '\\') => escaped = true,
                (true, false, '"') => in_string = false,
                (true, false, _) => {}
                (false, _, '"') => in_string = true,
                (false, _, '[') => depth += 1,
                (false, _, ']') => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(index);
                        break;
                    }
                }
                (false, _, _) => {}
            }
        }
        let Some(end) = end else {
            out.push_str(&rest[at..]);
            return out;
        };
        let inner = after[..end].trim();
        let doc = inner
            .strip_prefix("doc = r\"")
            .or_else(|| inner.strip_prefix("doc = \""))
            .and_then(|text| text.strip_suffix('"'));
        match doc {
            Some(doc) => {
                out.push_str(&format!("\n///{}\n", doc.replace("\\\"", "\"")));
            }
            None => {
                let compact = inner
                    .replace(" (", "(")
                    .replace("( ", "(")
                    .replace(" )", ")")
                    .replace(" ,", ",");
                out.push_str(&format!("#[{compact}]\n"));
            }
        }
        rest = &after[end + 1..];
    }
    out.push_str(rest);
    out
}

/// Prints what the blocks of a domain crate become, all of them or the one named.
pub fn expand(workspace: &Workspace, package: &str, block: Option<&str>) -> Result<bool> {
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
    let root = workspace.root();
    // What a tie or a `joins` of the crate names, as the compiler gathers it.
    blocks::show_dependencies(&workspace.domain_dependencies(package))?;
    let mut texts = Vec::new();
    for path in crate::modules::files(package)?.files {
        let shown = path.strip_prefix(root).unwrap_or(&path).to_path_buf();
        let text = std::fs::read_to_string(&path)?;
        texts.push((shown, text));
    }
    let written: Vec<(&Path, &str)> = texts
        .iter()
        .map(|(shown, text)| (shown.as_path(), text.as_str()))
        .collect();
    // A context is printed once: gathered with the first part of each name.
    let gatherings = crate::parts::gatherings(&written);
    let mut all = Vec::new();
    for (shown, text) in &texts {
        all.extend(blocks_in(shown, text, &gatherings, block)?);
    }
    let wanted: Vec<(&Found, &Result<Expansion, String>)> = all
        .iter()
        .filter_map(|found| found.expanded.as_ref().map(|expanded| (found, expanded)))
        .collect();
    if wanted.is_empty() {
        let known: Vec<String> = all
            .iter()
            .map(|found| format!("{} ({}!)", found.names.join(", "), found.macro_name))
            .collect();
        bail!(
            "`{}` has no block {}; its blocks are: {}",
            package.name,
            block.map_or(String::new(), |name| format!("named `{name}`")),
            if known.is_empty() {
                "none".to_string()
            } else {
                known.join("; ")
            }
        );
    }
    let mut expanded = true;
    for (found, expansion) in wanted {
        match &found.what {
            Some(heading) => println!("// {heading}"),
            None => println!(
                "// `{}!` {} at {}, as the frame's macros write it",
                found.macro_name,
                found.names.join(", "),
                found.at
            ),
        }
        match expansion {
            Ok(expansion) => println!("{}", expansion.text()),
            Err(why) => {
                println!("// it does not expand: {why}\n");
                expanded = false;
            }
        }
    }
    Ok(expanded)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `expand` prints of a block it was asked for.
    fn printed(found: &Found) -> Result<String> {
        match &found.expanded {
            Some(Ok(expansion)) => Ok(expansion.text()),
            Some(Err(why)) => Err(anyhow::anyhow!("{why}")),
            None => Err(anyhow::anyhow!("the block was not asked for")),
        }
    }

    /// A block that is not asked for is read for its names and not expanded.
    #[test]
    fn a_block_not_asked_for_is_not_expanded() -> Result<()> {
        let text = "use trustbelt_macros::value_objects;\n\nvalue_objects! {\n    \
                    /// The number of a ticket.\n    TicketId(u64);\n}\n";
        let found = blocks_in(Path::new("src/lib.rs"), text, &[], Some("Desk"))?;
        assert_eq!(found[0].names, ["TicketId"]);
        assert!(found[0].expanded.is_none());
        let found = blocks_in(Path::new("src/lib.rs"), text, &[], Some("TicketId"))?;
        assert!(printed(&found[0])?.contains("pub struct TicketId(pub u64);"));
        Ok(())
    }

    #[test]
    fn a_block_is_printed_as_formatted_rust_under_its_names() -> Result<()> {
        let text = "use trustbelt_macros::value_objects;\nuse vstd::prelude::*;\n\nvalue_objects! {\n    \
                    /// The number of a ticket.\n    TicketId(u64);\n    /// An answer.\n    Answer { Yes, No }\n}\n";
        let found = blocks_in(Path::new("src/lib.rs"), text, &[], None)?;
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].at, "src/lib.rs:4");
        assert_eq!(found[0].names, ["TicketId", "Answer"]);
        let printed = printed(&found[0])?;
        assert!(printed.starts_with("verus! {\n"), "{printed}");
        assert!(
            printed.contains("pub struct TicketId(pub u64);"),
            "{printed}"
        );
        assert!(printed.contains("pub enum Answer {"), "{printed}");
        Ok(())
    }

    /// A context written in parts is printed gathered at its declaring block, the same as the
    /// context written in one block; a part, as the `macro_rules!` that carries its text, written
    /// as the author wrote it and holding the tokens the block writes.
    #[test]
    fn a_context_in_parts_is_printed_gathered_and_a_part_as_what_carries_it() -> Result<()> {
        let one_block = "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// The desk.\n    \
                         Desk {\n        tickets: Ticket by TicketId,\n    }\n\n    \
                         actors {\n        /// A customer.\n        Customer,\n    }\n\n    \
                         commands {\n        external Close(id) on tickets, sent by Customer, facts: none,\n            \
                         proved by lemma_closing,\n            shown by a_ticket_is_closed;\n        \
                         internal Reopen(id) on tickets;\n    }\n\n    requests: none,\n    waiting: none,\n    \
                         policies {\n        Ticket(id) {\n            Close::Closed => now Reopen(id);\n            \
                         Reopen::Reopened => nothing;\n        }\n    }\n    invariants: none,\n}\n";
        let reopen = "        internal Reopen(id) on tickets;\n";
        assert!(one_block.contains(reopen));
        let declaring = one_block.replace(reopen, "").replace(
            "    actors {",
            "    parts: crate::reopening::reopens,\n\n    actors {",
        );
        let part = format!(
            "use trustbelt_macros::bounded_context;\n\nbounded_context! {{\n    /// Reopening.\n    \
             part reopens of Desk;\n\n    commands {{\n{reopen}    }}\n}}\n"
        );
        let whole = blocks_in(Path::new("src/lib.rs"), one_block, &[], None)?;
        let files = [
            (Path::new("src/lib.rs"), declaring.as_str()),
            (Path::new("src/reopening.rs"), part.as_str()),
        ];
        let gatherings = crate::parts::gatherings(&files);
        let gathered = blocks_in(Path::new("src/lib.rs"), &declaring, &gatherings, None)?;
        assert_eq!(gathered[0].names, ["Desk"]);
        let printed = printed(&gathered[0])?;
        assert_eq!(
            printed,
            self::printed(&whole[0])?,
            "the context in parts prints as in one block"
        );
        assert!(
            gathered[0]
                .what
                .as_deref()
                .is_some_and(|what| what.contains("gathered with its parts (src/reopening.rs:3)")),
            "{:?}",
            gathered[0].what
        );
        let carried = blocks_in(Path::new("src/reopening.rs"), &part, &gatherings, None)?;
        assert_eq!(carried[0].names, ["reopens"]);
        let printed = self::printed(&carried[0])?;
        assert!(
            printed.starts_with(
                "#[doc(hidden)]\nmacro_rules! __part_reopens_of_desk {\n    (@gathered [$next:path $(, $rest:path)*] $($gathered:tt)*) => {"
            ) && printed.contains("    part reopens of Desk;\n")
                && printed.ends_with("pub(crate) use __part_reopens_of_desk;\n"),
            "{printed}"
        );
        Ok(())
    }
}
