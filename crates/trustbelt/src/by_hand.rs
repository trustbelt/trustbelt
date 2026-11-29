//! What a domain crate writes by hand inside `verus!` that the document reads beside the blocks,
//! and the rule `named` with it: each helper formula (`spec fn`), with its doc comment, the names
//! it calls and its text as written, and of each executable `fn` that is the code of a formula
//! only the name of that formula. A `proof fn` is not read here.

use std::path::Path;

use trustbelt_dsl::document::{ByHand, Helper};
use verus_syn::spanned::Spanned;
use verus_syn::visit::{self, Visit};
use verus_syn::{Expr, File, FnMode, ItemFn};

/// What the file at `shown` writes by hand inside `verus!`: its helper formulas and the code of
/// its formulas, in the order written. A file that does not parse holds nothing here; the rule
/// `unparsed` reports it.
pub fn by_hand(shown: &Path, text: &str) -> ByHand {
    let Ok(file) = verus_syn::parse_file(text) else {
        return ByHand::default();
    };
    let mut finder = Finder {
        shown,
        lines: text.lines().collect(),
        inside: false,
        found: ByHand::default(),
    };
    finder.visit_file(&file);
    finder.found
}

/// The line a helper of [`by_hand`] stands at, from where it says it stands.
pub fn line_of(helper: &Helper) -> usize {
    line_at(&helper.at)
}

/// The line of a place written `src/invariants.rs:28`.
pub fn line_at(at: &str) -> usize {
    at.rsplit(':')
        .next()
        .and_then(|line| line.parse().ok())
        .unwrap_or(1)
}

struct Finder<'a> {
    shown: &'a Path,
    lines: Vec<&'a str>,
    /// Inside `verus!`.
    inside: bool,
    found: ByHand,
}

impl Finder<'_> {
    /// The author's text from `start` to `end`, its lines as written; each line after the first
    /// loses the indentation the first line stands at.
    fn cut(&self, start: proc_macro2::LineColumn, end: proc_macro2::LineColumn) -> String {
        let chars = |line: &str, from: usize, to: Option<usize>| -> String {
            let taken = line.chars().skip(from);
            match to {
                Some(to) => taken.take(to.saturating_sub(from)).collect(),
                None => taken.collect(),
            }
        };
        let mut out = Vec::new();
        for number in start.line..=end.line {
            let Some(line) = self.lines.get(number.saturating_sub(1)) else {
                break;
            };
            let from = if number == start.line {
                start.column
            } else {
                0
            };
            let to = (number == end.line).then_some(end.column);
            let mut piece = chars(line, from, to);
            if number != start.line {
                let indent: String = piece.chars().take(start.column).collect();
                if indent.chars().all(char::is_whitespace) {
                    piece = piece.chars().skip(start.column).collect();
                }
            }
            out.push(piece.trim_end().to_string());
        }
        out.join("\n")
    }
}

/// A doc comment, its lines joined as a block's are: one leading space taken from each line,
/// blank lines left out.
fn doc_of(attrs: &[verus_syn::Attribute]) -> Option<String> {
    let mut lines = Vec::new();
    for attr in attrs {
        if !attr.path().is_ident("doc") {
            continue;
        }
        if let verus_syn::Meta::NameValue(pair) = &attr.meta
            && let Expr::Lit(literal) = &pair.value
            && let verus_syn::Lit::Str(text) = &literal.lit
        {
            let line = text.value();
            let line = line.strip_prefix(' ').unwrap_or(&line).trim().to_string();
            if !line.is_empty() {
                lines.push(line);
            }
        }
    }
    (!lines.is_empty()).then(|| lines.join(" "))
}

/// The names a helper's text names, read as a block's text is
/// ([`trustbelt_dsl::document::calls`]): every name of its signature and body, called, passed or
/// inside a macro's tokens (`seq![g(x)]`, `(g)(x)`), but a method, a field and its own name. A
/// helper another names is reached through its name, however it is called.
fn calls_of(written: &str) -> Vec<String> {
    written
        .parse::<proc_macro2::TokenStream>()
        .map(|tokens| trustbelt_dsl::document::calls(&tokens))
        .unwrap_or_default()
}

impl<'ast> Visit<'ast> for Finder<'_> {
    fn visit_item_macro(&mut self, node: &'ast verus_syn::ItemMacro) {
        let verus = node
            .mac
            .path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "verus");
        if verus {
            let tokens = verus_syn::rejoin_tokens(node.mac.tokens.clone());
            if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                let outer = std::mem::replace(&mut self.inside, true);
                self.visit_file(&inside);
                self.inside = outer;
            }
        }
        visit::visit_item_macro(self, node);
    }

    fn visit_item_fn(&mut self, node: &'ast ItemFn) {
        if self.inside {
            match &node.sig.mode {
                FnMode::Spec(_) | FnMode::SpecChecked(_) => {
                    let start = if matches!(node.vis, verus_syn::Visibility::Inherited) {
                        node.sig.span().start()
                    } else {
                        node.vis.span().start()
                    };
                    let end = node.block.brace_token.span.close().end();
                    let written = self.cut(start, end);
                    self.found.helpers.push(Helper {
                        name: node.sig.ident.to_string(),
                        doc: doc_of(&node.attrs),
                        calls: calls_of(&written),
                        written,
                        at: format!(
                            "{}:{}",
                            self.shown.display(),
                            node.sig.ident.span().start().line
                        ),
                        from: None,
                    });
                }
                FnMode::Exec(_) | FnMode::Default => {
                    if let Ok(formula) = crate::blocks::paired_formula(node) {
                        self.found.codes.push((
                            node.sig.ident.to_string(),
                            formula,
                            format!(
                                "{}:{}",
                                self.shown.display(),
                                node.sig.ident.span().start().line
                            ),
                        ));
                    }
                }
                FnMode::Proof(_) | FnMode::ProofAxiom(_) => {
                    let start = if matches!(node.vis, verus_syn::Visibility::Inherited) {
                        node.sig.span().start()
                    } else {
                        node.vis.span().start()
                    };
                    let end = node.block.brace_token.span.open().start();
                    self.found.lemmas.push(trustbelt_dsl::document::Lemma {
                        name: node.sig.ident.to_string(),
                        doc: doc_of(&node.attrs),
                        statement: self.cut(start, end).trim_end().to_string(),
                        at: format!(
                            "{}:{}",
                            self.shown.display(),
                            node.sig.ident.span().start().line
                        ),
                    });
                }
            }
        }
        visit::visit_item_fn(self, node);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A helper is read with its doc comment, its calls and its text as written, its lines as the
    /// author broke them; the code of a formula gives only the formula's name; a proof nothing.
    #[test]
    fn a_helper_is_read_as_written() {
        let text = "use vstd::prelude::*;\n\nverus! {\n\n/// The borrower of a loan that is open,\n/// and `None` otherwise.\npub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {\n    match loan {\n        Loan::Outstanding(open) => Some(open.borrower),\n        Loan::Closed(_) => none_of(loan),\n    }\n}\n\nspec fn none_of(loan: Loan) -> Option<PersonId> { None }\n\npub fn borrower(loan: Loan) -> (out: Option<PersonId>)\n    ensures\n        out == open_borrower(loan),\n{\n    None\n}\n\nproof fn lemma_none(loan: Loan) {\n}\n\n} // verus!\n";
        let found = by_hand(Path::new("src/invariants.rs"), text);
        assert_eq!(found.helpers.len(), 2, "{found:#?}");
        let open = &found.helpers[0];
        assert_eq!(open.name, "open_borrower");
        assert_eq!(
            open.doc.as_deref(),
            Some("The borrower of a loan that is open, and `None` otherwise.")
        );
        assert_eq!(
            open.written,
            "pub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {\n    match loan {\n        Loan::Outstanding(open) => Some(open.borrower),\n        Loan::Closed(_) => none_of(loan),\n    }\n}"
        );
        for name in ["Some", "none_of", "loan", "Loan", "PersonId"] {
            assert!(
                open.calls.iter().any(|n| n == name),
                "{name}: {:?}",
                open.calls
            );
        }
        for name in ["open_borrower", "borrower"] {
            assert!(
                !open.calls.iter().any(|n| n == name),
                "{name}: {:?}",
                open.calls
            );
        }
        assert_eq!(open.at, "src/invariants.rs:7");
        assert_eq!(line_of(open), 7);
        let none = &found.helpers[1];
        assert_eq!(none.doc, None);
        assert_eq!(
            none.written,
            "spec fn none_of(loan: Loan) -> Option<PersonId> { None }"
        );
        assert_eq!(
            found.codes,
            [(
                "borrower".to_string(),
                "open_borrower".to_string(),
                "src/invariants.rs:16".to_string()
            )]
        );
    }
}
