//! The document of a crate that holds a tie, or a `joins`: one file, `DOMAIN.md`. Of a tie, what
//! ties its left to the contexts after it: each fact a command of the left states of them, what
//! each row of its events issues into them at once, and each invariant across with the context it
//! refuses. Of a `joins`, the contexts it joins, in order, each with the tie of it to those after
//! it. Each context keeps the document of its own crate.

use proc_macro2::TokenStream;
use quote::ToTokens;

use super::model::{Block, Refusal};
use super::write::{INDEX, Page};
use crate::read::Parsed;

/// The author's text on one line, as the document quotes it.
fn code(tokens: &impl ToTokens) -> String {
    super::text::code(tokens)
}

/// The doc comments as one sentence.
fn said(docs: &[syn::Attribute]) -> String {
    crate::fields::doc_text(docs).unwrap_or_default()
}

/// The document of the tie or the `joins` among a crate's blocks; `None` where it holds neither.
pub fn document(
    package: &str,
    blocks: &[Block],
    by_hand: &crate::document::ByHand,
) -> Result<Option<Vec<Page>>, Refusal> {
    for block in blocks {
        let failed = |error: syn::Error| Refusal {
            block: format!("`{}!` at {}", block.macro_name, block.at),
            message: error.to_string(),
        };
        match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::Tie(tie) => {
                let tie = tie.map_err(failed)?;
                return Ok(Some(vec![tie_page(package, &tie, by_hand)]));
            }
            Parsed::Joins(joins) => {
                let joins = joins.map_err(failed)?;
                return Ok(Some(vec![joins_page(package, &joins, by_hand)]));
            }
            _ => {}
        }
    }
    Ok(None)
}

fn page(lines: Vec<String>) -> Page {
    let mut text = lines.join("\n");
    text.push('\n');
    while text.ends_with("\n\n") {
        text.pop();
    }
    Page {
        path: INDEX.to_string(),
        text,
    }
}

fn tie_page(package: &str, tie: &crate::tie::Tie, by_hand: &crate::document::ByHand) -> Page {
    let left = &tie.left;
    let to: Vec<String> = tie.to.iter().map(|c| format!("`{c}`")).collect();
    let to = crate::document::text::listed(&to, "and");
    let mut out = vec![
        format!("# The tie of `{left}` to {to}"),
        String::new(),
        format!(
            "Generated from the blocks of `{package}` by `trustbelt document`; do not edit. Text \
             in code type is the author's, as written."
        ),
        String::new(),
        said(&tie.docs),
        String::new(),
        format!(
            "`{left}` stands before {to} in the bounded context that joins them, and is tied to \
             them one way: it reads what they open, issues into them what they open, and the \
             invariants below hold across. Each context keeps the rules of its own document."
        ),
        String::new(),
        "## The facts".to_string(),
        String::new(),
    ];
    if tie.facts.is_empty() {
        out.push("No command of the left states a fact of the contexts after it.".to_string());
        out.push(String::new());
    }
    for fact in &tie.facts {
        out.push(format!("### `{}`", fact.name));
        out.push(String::new());
        out.push(said(&fact.docs));
        out.push(String::new());
        out.push(format!("- the fact: `{}`", code(&fact.fact)));
        out.push(String::new());
    }
    out.push("## What crosses".to_string());
    out.push(String::new());
    let mut rows = 0;
    for group in &tie.policies {
        for (command, event, _, thens) in &group.rows {
            let issued: Vec<String> = thens
                .iter()
                .map(|then| match then {
                    crate::bounded_context::Then::Now(routed, key, _) => match key {
                        Some(key) => format!("`now {routed}({})`", code(key)),
                        None => format!("`now {routed}`"),
                    },
                    _ => String::new(),
                })
                .collect();
            out.push(format!(
                "- when `{}` happens to a `{}` by `{command}`, in the same unit of work: {}",
                event,
                group.aggregate,
                crate::document::text::listed(&issued, "then")
            ));
            rows += 1;
        }
    }
    if rows == 0 {
        out.push("Nothing the left does issues anything into the contexts after it.".to_string());
    }
    out.push(String::new());
    out.push("## The invariants across".to_string());
    out.push(String::new());
    if tie.invariants.is_empty() {
        out.push("None.".to_string());
        out.push(String::new());
    }
    for invariant in &tie.invariants {
        out.push(format!("### `{}`", invariant.name));
        out.push(String::new());
        out.push(said(&invariant.docs));
        out.push(String::new());
        out.push(format!(
            "- holds: `{}`",
            code(&without_trigger(&invariant.formula))
        ));
        out.push(format!("- refuses: `{}`", code(&invariant.broken.written)));
        out.push(String::new());
    }
    if !tie.proofs.is_empty() {
        out.push("## Proved by hand".to_string());
        out.push(String::new());
        for proof in &tie.proofs {
            let command = match &proof.context {
                Some(context) => format!("{context}::{}", proof.command),
                None => proof.command.to_string(),
            };
            out.push(format!("- `{command}`: `{}`", proof.lemma));
        }
        out.push(String::new());
    }
    out.extend(helpers(by_hand, "An invariant across"));
    page(out)
}

/// The helper formulas written by hand in the crate of a tie or a `joins`, each with its doc
/// comment and its body as written: what a condition or a theorem says through one is part of
/// what it says, so it is printed with it. Nothing where the crate writes none.
fn helpers(by_hand: &crate::document::ByHand, what: &str) -> Vec<String> {
    let own: Vec<&crate::document::Helper> = by_hand
        .helpers
        .iter()
        .filter(|h| h.from.is_none())
        .collect();
    if own.is_empty() {
        return Vec::new();
    }
    let mut out = vec![
        String::new(),
        "## The helper formulas".to_string(),
        String::new(),
        format!(
            "{what} above may call a formula written by hand in this crate, a `spec fn`; what the \
             formula says is part of what it says. Each is here, with its doc comment and as written."
        ),
        String::new(),
    ];
    for helper in own {
        out.extend(crate::document::write::helper_lines(helper));
    }
    out
}

/// The formula without its trigger, as the document of a context prints an invariant.
fn without_trigger(formula: &TokenStream) -> TokenStream {
    let trees: Vec<proc_macro2::TokenTree> = formula.clone().into_iter().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        let hash = matches!(&trees[at], proc_macro2::TokenTree::Punct(p) if p.as_char() == '#');
        let bang = matches!(trees.get(at + 1), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '!');
        let group = matches!(trees.get(at + 2), Some(proc_macro2::TokenTree::Group(g)) if g.delimiter() == proc_macro2::Delimiter::Bracket);
        if hash && bang && group {
            at += 3;
            continue;
        }
        out.push(trees[at].clone());
        at += 1;
    }
    out.into_iter().collect()
}

fn joins_page(
    package: &str,
    joins: &crate::joins::Joins,
    by_hand: &crate::document::ByHand,
) -> Page {
    let name = &joins.name;
    let mut out = vec![
        format!("# The bounded context `{name}`"),
        String::new(),
        format!(
            "Generated from the blocks of `{package}` by `trustbelt document`; do not edit. Text \
             in code type is the author's, as written."
        ),
        String::new(),
        said(&joins.docs),
        String::new(),
        format!(
            "`{name}` is these contexts as one bounded context, in this order: each is tied only \
             to contexts after it, by the tie its row names. A command of one is carried out with \
             everything it issues into those after it, in one unit of work; every invariant of \
             each context, and every invariant across, holds after every command."
        ),
        String::new(),
        "| context | tied to those after it by |".to_string(),
        "|---|---|".to_string(),
    ];
    for row in &joins.rows {
        let tied = match &row.tied {
            crate::joins::Tied::By(tie) => format!("`{tie}`"),
            crate::joins::Tied::Untied(_) => "untied".to_string(),
            crate::joins::Tied::Last => "(last)".to_string(),
        };
        out.push(format!("| `{}` | {tied} |", row.context));
    }
    // Each theorem by its statement as written: its name alone says nothing a person can trust.
    out.push(String::new());
    out.push("## Theorems".to_string());
    out.push(String::new());
    if joins.theorems.is_empty() {
        out.push(format!(
            "`{name}` states no theorem of its own (`theorems: none`)."
        ));
    } else {
        out.push(
            "What follows of the whole, each written by hand and proved: what it supposes \
             (`requires`) and what it says (`ensures`), as written."
                .to_string(),
        );
    }
    for theorem in &joins.theorems {
        let named = theorem.to_string();
        out.push(String::new());
        out.push(format!("### `{named}`"));
        out.push(String::new());
        match by_hand.lemmas.iter().find(|lemma| lemma.name == named) {
            Some(lemma) => {
                if let Some(doc) = &lemma.doc {
                    out.push(doc.clone());
                    out.push(String::new());
                }
                out.push("```rust".to_string());
                out.push(lemma.statement.clone());
                out.push("```".to_string());
            }
            None => out.push("(no `proof fn` of this name stands in the crate)".to_string()),
        }
    }
    out.extend(helpers(by_hand, "A theorem"));
    page(out)
}
