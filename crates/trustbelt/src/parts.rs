//! A bounded context written in parts: its blocks found in the files of a crate, and gathered as
//! the blocks gather them, each file on lines of its own.
//!
//! A `bounded_context!` may be written in parts, in several files of its crate: the block that
//! declares the context names each part by its path (`parts: crate::loan::context::loans,`), and
//! each part is a block of its own (`part loans of Lender;`). The compiler carries the parts to
//! the declaring block through the `macro_rules!` the blocks write; the tool reads each file on
//! its own, so it finds the parts itself, by the name of the part and of its context (not by the
//! module path, which the rule `parts` checks), and hands them to the frame's own
//! `trustbelt_dsl::gathered`, which is read as the whole context.
//!
//! A line alone does not say which file a token comes from, since each file's lines count from
//! one. So each file of a gathering is parsed again behind empty lines of its own (its
//! `offset`), and no two files share a line: a line of what the context becomes then names one
//! file and one line in it, or no file, when the macro made the token up (a token the macro
//! makes stands at the first line of no file). Mapping a line back is exact, since the empty lines
//! change nothing but the lines.

use proc_macro2::TokenStream;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use verus_syn::spanned::Spanned;
use verus_syn::{File, Item, ItemMacro};

use crate::blocks::{self, Head};
use crate::rules::Import;

/// The empty lines before the first file of a gathering, and between two files: more than the
/// one line a token the macro makes up stands at.
const APART: usize = 1000;

/// A part as the example of a message shows it, with its name and its context's.
pub fn part_example(name: &str, context: &str) -> String {
    format!(
        "bounded_context! {{\n        /// What the part holds.\n        part {name} of \
         {context};\n\n        commands {{\n            external Repay(id) on loans, sent by \
         Borrower(command.by), facts: none, shown by a_repayment_is_recorded;\n        }}\n\n        policies \
         {{\n            Loan(id) {{\n                Repay::Repaid => nothing;\n            }}\n        \
         }}\n    }}\neach field the part holds something in, as in the block that declares the \
         context, and no other"
    )
}

/// The frame's `bounded_context!` calls at the top of a file, each with its first line.
fn context_calls(file: &File) -> Vec<(&ItemMacro, usize)> {
    let mut imports: Vec<Import> = Vec::new();
    for item in &file.items {
        match item {
            Item::Use(used) => {
                crate::rules::imports_of(&used.tree, &mut Vec::new(), false, &mut imports);
            }
            Item::Macro(macro_)
                if macro_
                    .mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|s| s.ident == "verus") =>
            {
                let tokens = verus_syn::rejoin_tokens(macro_.mac.tokens.clone());
                if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                    for item in &inside.items {
                        if let Item::Use(used) = item {
                            crate::rules::imports_of(
                                &used.tree,
                                &mut Vec::new(),
                                false,
                                &mut imports,
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
    file.items
        .iter()
        .filter_map(|item| match item {
            Item::Macro(macro_) => match blocks::block_call(&macro_.mac.path, &imports) {
                Some((name, Ok(()))) if name == "bounded_context" => {
                    Some((macro_, macro_.mac.path.span().start().line))
                }
                Some(_) | None => None,
            },
            _ => None,
        })
        .collect()
}

/// The last line of a call of a macro: the line of its closing delimiter.
pub fn last_line(node: &ItemMacro) -> usize {
    match &node.mac.delimiter {
        verus_syn::MacroDelimiter::Brace(brace) => brace.span.close().start().line,
        verus_syn::MacroDelimiter::Paren(paren) => paren.span.close().start().line,
        verus_syn::MacroDelimiter::Bracket(bracket) => bracket.span.close().start().line,
    }
}

/// A `bounded_context!` of a crate: the file it stands in (an index of the files given), its
/// first line there, and its head.
pub struct Found {
    pub file: usize,
    pub first: usize,
    pub head: Head,
}

/// Every `bounded_context!` of the files, in their order, each with its head.
pub fn found(files: &[(&Path, &str)]) -> Vec<Found> {
    let mut out = Vec::new();
    for (index, (_, text)) in files.iter().enumerate() {
        let Ok(file) = verus_syn::parse_file(text) else {
            continue;
        };
        for (call, first) in context_calls(&file) {
            out.push(Found {
                file: index,
                first,
                head: blocks::head_of(&call.mac.tokens),
            });
        }
    }
    out
}

/// One block of a gathering: where it stands (its file and its first and last lines there), the
/// empty lines its file was parsed behind, its tokens on the lines of the gathering, and what it
/// is called in a message.
pub struct Piece {
    pub path: PathBuf,
    pub offset: usize,
    pub first: usize,
    pub last: usize,
    pub tokens: TokenStream,
    pub what: String,
}

/// A context gathered from the block that declares it and its parts, as the blocks gather it:
/// the declaring block first, then each part in the order of `parts`.
pub struct Gathering {
    pub context: String,
    pub pieces: Vec<Piece>,
}

impl Gathering {
    /// The block that declares the context.
    pub fn declaring(&self) -> &Piece {
        &self.pieces[0]
    }

    /// The gathered form with no part left to visit, which the blocks read as the whole context.
    pub fn tokens(&self) -> TokenStream {
        let parts: Vec<TokenStream> = self.pieces[1..]
            .iter()
            .map(|piece| piece.tokens.clone())
            .collect();
        trustbelt_dsl::gathered(&self.declaring().tokens, &parts)
    }

    /// The block a line of the gathering stands in, and the line in its own file; `None` for a
    /// line no block holds, which the macro made up.
    pub fn place(&self, line: usize) -> Option<(&Piece, usize)> {
        self.pieces.iter().find_map(|piece| {
            let at = line.checked_sub(piece.offset)?;
            (piece.first..=piece.last)
                .contains(&at)
                .then_some((piece, at))
        })
    }

    /// A finding of `rule` in what the gathered context became, at `line` of the gathering, with
    /// the rule's message: the file and the line it is reported at, and what it says. A line the
    /// macro took from the author's text is reported there, in the declaring block's file or in a
    /// part's; a line the macro made up, at the declaring block's first line.
    pub fn told(&self, rule: &str, line: usize, message: &str) -> (PathBuf, usize, String) {
        self.told_as(
            |piece| blocks::authored(rule, &piece.tokens, line),
            line,
            message,
        )
    }

    /// A finding about a name in what the gathered context became, at `line` of the gathering:
    /// the author's when the text of the block or part on that line writes the name.
    pub fn told_named(&self, name: &str, line: usize, message: &str) -> (PathBuf, usize, String) {
        self.told_as(
            |piece| blocks::writes(&piece.tokens, line, name),
            line,
            message,
        )
    }

    fn told_as(
        &self,
        by_author: impl Fn(&Piece) -> bool,
        line: usize,
        message: &str,
    ) -> (PathBuf, usize, String) {
        let declaring = self.declaring();
        let defect = format!(
            "in what `bounded_context!` {} ({}:{}) became, gathered with its parts, which Verus \
             is given: {message}. Your text here does not hold it: this is a defect of the \
             macro, not of your text; report it at {}/issues, with what `trustbelt expand` \
             prints for the block",
            self.context,
            declaring.path.display(),
            declaring.first,
            env!("CARGO_PKG_REPOSITORY")
        );
        match self.place(line) {
            Some((piece, at)) if by_author(piece) => (
                piece.path.clone(),
                at,
                format!(
                    "your text in {} (line {}), as the block passes it on to Verus, gathered with \
                     the other parts of `{}`: {message}",
                    piece.what, piece.first, self.context
                ),
            ),
            Some((piece, at)) => (piece.path.clone(), at, defect),
            None => (declaring.path.clone(), declaring.first, defect),
        }
    }
}

/// Every context of the files that is written in parts, gathered as the compiler gathers it. A
/// context `parts` of which names a part no file holds is not gathered: the compiler cannot
/// gather it either, and the rule `parts` says what is missing. Where two parts of the context
/// have one name, the compiler takes the one in the module the path names; the tool, which finds
/// parts by name, gathers the context once with each of them, so that what the compiler takes is
/// read whichever it is.
pub fn gatherings(files: &[(&Path, &str)]) -> Vec<Gathering> {
    let found = found(files);
    // Each file on lines of its own.
    let mut offsets = Vec::new();
    let mut next = APART;
    for (_, text) in files {
        offsets.push(next);
        next += text.lines().count() + APART;
    }
    let mut parsed: BTreeMap<usize, File> = BTreeMap::new();
    let mut gathered = Vec::new();
    for declaring in &found {
        let Head::Declaring { name, parts } = &declaring.head else {
            continue;
        };
        if parts.is_empty() {
            continue;
        }
        let candidates: Vec<Vec<&Found>> = parts
            .iter()
            .map(|(_, part)| {
                found
                    .iter()
                    .filter(|f| {
                        matches!(&f.head, Head::Part { name: n, of } if n.0 == part.0 && of.0 == name.0)
                    })
                    .collect()
            })
            .collect();
        if candidates.iter().any(Vec::is_empty) {
            continue;
        }
        // The first part of each name, then each other part of a name in its place.
        let first: Vec<&Found> = candidates.iter().map(|c| c[0]).collect();
        let mut choices = vec![first.clone()];
        for (at, each) in candidates.iter().enumerate() {
            for other in &each[1..] {
                let mut choice = first.clone();
                choice[at] = other;
                choices.push(choice);
            }
        }
        for choice in choices {
            let mut pieces = Vec::new();
            for block in std::iter::once(declaring).chain(choice) {
                let offset = offsets[block.file];
                let file = match parsed.entry(block.file) {
                    std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        let text = format!("{}{}", "\n".repeat(offset), files[block.file].1);
                        let Ok(file) = verus_syn::parse_file(&text) else {
                            break;
                        };
                        entry.insert(file)
                    }
                };
                let Some((call, _)) = context_calls(file)
                    .into_iter()
                    .find(|(_, line)| *line == offset + block.first)
                else {
                    break;
                };
                let what = match &block.head {
                    Head::Part { name, of } => {
                        format!("`bounded_context!` part `{}` of `{}`", name.0, of.0)
                    }
                    Head::Declaring { .. }
                    | Head::Gathered
                    | Head::Unread
                    | Head::Tie { .. }
                    | Head::Joins { .. } => {
                        format!("`bounded_context!` {}", name.0)
                    }
                };
                pieces.push(Piece {
                    path: files[block.file].0.to_path_buf(),
                    offset,
                    first: block.first,
                    last: last_line(call) - offset,
                    tokens: call.mac.tokens.clone(),
                    what,
                });
            }
            if pieces.len() == parts.len() + 1 {
                gathered.push(Gathering {
                    context: name.0.clone(),
                    pieces,
                });
            }
        }
    }
    gathered
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each file of a gathering stands on lines of its own, and a line of the gathering names its
    /// file and its line there; a line the macro makes up names none.
    #[test]
    fn a_line_of_a_gathering_names_its_file_and_its_line() {
        let declaring = "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// The desk.\n    Desk {\n        tickets: Ticket by TicketId,\n    }\n    parts: crate::reply::replies,\n}\n";
        let part = "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What the desk does with a reply.\n    part replies of Desk;\n\n    commands: none,\n}\n";
        let files = [
            (Path::new("src/lib.rs"), declaring),
            (Path::new("src/reply.rs"), part),
        ];
        let gathered = gatherings(&files);
        assert_eq!(gathered.len(), 1);
        let gathering = &gathered[0];
        assert_eq!(gathering.context, "Desk");
        let lines: Vec<(PathBuf, usize, usize)> = gathering
            .pieces
            .iter()
            .map(|p| (p.path.clone(), p.first, p.last))
            .collect();
        assert_eq!(
            lines,
            [
                (PathBuf::from("src/lib.rs"), 3, 9),
                (PathBuf::from("src/reply.rs"), 3, 8)
            ]
        );
        // Every token of the part stands at its own line, behind the part's offset.
        let piece = &gathering.pieces[1];
        let mut seen = Vec::new();
        for tree in piece.tokens.clone() {
            seen.push(tree.span().start().line - piece.offset);
        }
        assert_eq!(seen.first(), Some(&4));
        assert_eq!(seen.last(), Some(&7));
        let (place, at) = gathering
            .place(piece.offset + 7)
            .map(|(p, at)| (p.path.clone(), at))
            .unwrap_or_default();
        assert_eq!((place, at), (PathBuf::from("src/reply.rs"), 7));
        assert!(gathering.place(1).is_none());
        let (path, line, message) = gathering.told("escapes", 1, "`assume`");
        assert_eq!((path, line), (PathBuf::from("src/lib.rs"), 3));
        assert!(message.contains("defect of the macro"), "{message}");
        assert!(
            message.contains("report it at https://github.com/trustbelt/trustbelt/issues"),
            "{message}"
        );
    }

    /// A part named in `parts` that no file holds leaves the context ungathered; two parts of
    /// one name gather it once with each.
    #[test]
    fn a_context_is_gathered_once_for_each_part_of_a_name() {
        let declaring = "use trustbelt_macros::bounded_context;\nbounded_context! {\n    /// The desk.\n    Desk { tickets: Ticket by TicketId, }\n    parts: crate::reply::replies,\n}\n";
        let part = "use trustbelt_macros::bounded_context;\nbounded_context! {\n    /// Replies.\n    part replies of Desk;\n}\n";
        let other = "use trustbelt_macros::bounded_context;\nbounded_context! {\n    /// Notes.\n    part notes of Desk;\n}\n";
        assert_eq!(
            gatherings(&[
                (Path::new("src/lib.rs"), declaring),
                (Path::new("src/note.rs"), other)
            ])
            .len(),
            0
        );
        let twice = gatherings(&[
            (Path::new("src/lib.rs"), declaring),
            (Path::new("src/reply.rs"), part),
            (Path::new("src/note.rs"), other),
            (Path::new("src/again.rs"), part),
        ]);
        let gathered: Vec<PathBuf> = twice.iter().map(|g| g.pieces[1].path.clone()).collect();
        assert_eq!(
            gathered,
            [PathBuf::from("src/reply.rs"), PathBuf::from("src/again.rs")]
        );
    }
}
