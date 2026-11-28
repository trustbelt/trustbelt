//! Where a block puts what it writes: in a child module of the file's module, of the block's own
//! name, each name given back where the block stands (`aggregate!`, `command!`,
//! `bounded_context!`, which writes its proofs in pieces beside it); or, for `value_objects!`, its
//! types where it stands and their implementations in its module.
//!
//! The pinned Verus proves a crate a module at a time, each module in one process of the solver
//! (a "bucket"), and before each it prunes the crate to what that module's functions reach. A
//! proof by hand reaches the whole context; standing in one module with what a block proves, it
//! made Verus prune and prove the block's implementations against the whole context too, and a
//! module of the block's own keeps the two apart, with nothing for the author to move. A child
//! module reads every name of its parent (`use super::*`), so the author's text means in it what
//! it means beside the block; `pub use <module>::*;` gives every name back, so a type is named by
//! the path it had, and an associated function, which a proof names through its type
//! (`Shop::lemma_step_pack`), resolves wherever its `impl` stands.
//!
//! Each module costs Verus memory that grows with the crate, which is why a block writes one, and
//! `bounded_context!` a few, never one for each item.

use std::cell::RefCell;

use proc_macro2::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};
use quote::quote;

thread_local! {
    /// The text of the file the blocks expanded next stand in, where the caller is not the
    /// compiler and their spans name no file: the tool, which reads the file itself.
    static READING: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// For a caller other than the compiler: the text of the file whose blocks it expands next, or
/// `None` once it is done, so that a block's module repeats the `broadcast use` written by hand
/// beside it there as the compiler's expansion does (`beside`).
pub fn reading(text: Option<String>) {
    READING.with(|reading| *reading.borrow_mut() = text);
}

/// `items` in a child module named `module`, which reads every name of its parent, brings the
/// operators of Verus into scope as each block does where it stands, and uses what the author
/// broadcasts beside the block (`beside`).
pub(crate) fn module(module: &Ident, doc: &str, items: TokenStream) -> TokenStream {
    if items.is_empty() {
        return TokenStream::new();
    }
    let traits = crate::names::spec_traits();
    let used = beside(module.span());
    let items = deeper(quote! { #used #items });
    let doc = format!(" {doc}");
    quote! {
        #[doc = #doc]
        mod #module {
            use super::*;
            #traits
            #items
        }
    }
}

/// Everything a block writes in a child module named `module` (`module`), and each name it
/// declares there given back where the block stands, `pub use <module>::*;`, so that it is named as
/// before, from the file and from every other: its types, with what the compiler derives for them,
/// stand apart from a proof by hand beside the block too.
pub(crate) fn whole(module: &Ident, doc: &str, items: TokenStream) -> TokenStream {
    let written = self::module(module, doc, items);
    quote! {
        #written
        pub use #module::*;
    }
}

/// Each `broadcast use` written by hand at the top of the module the block stands in, inside a
/// `verus!` of its file: there it reaches every function of that module, the block's proofs among
/// them, which is how an author gives them a lemma of their own or of the frame
/// (`broadcast use lemma_sum_along_one;` beside the lender's context); Verus reads a module's
/// `broadcast use` in that module alone, so the block's module says it again. Read from the file
/// the span names, or the text the caller gave (`reading`); nothing where neither is known.
fn beside(at: Span) -> TokenStream {
    let text = at
        .local_file()
        .and_then(|path| std::fs::read_to_string(path).ok())
        .or_else(|| READING.with(|reading| reading.borrow().clone()));
    let Some(file) = text.and_then(|text| text.parse::<TokenStream>().ok()) else {
        return TokenStream::new();
    };
    let trees: Vec<TokenTree> = file.into_iter().collect();
    let mut used = Vec::new();
    for at in 0..trees.len() {
        let called = is_ident(&trees[at], "verus")
            && trees.get(at + 1).is_some_and(|t| is_punct(t, '!'))
            && trees
                .get(at + 2)
                .is_some_and(|t| is_group(t, Delimiter::Brace));
        if !called {
            continue;
        }
        let TokenTree::Group(inside) = &trees[at + 2] else {
            continue;
        };
        let inner: Vec<TokenTree> = inside.stream().into_iter().collect();
        let mut from = 0;
        while from < inner.len() {
            let starts = is_ident(&inner[from], "broadcast")
                && inner.get(from + 1).is_some_and(|t| is_ident(t, "use"));
            if starts && let Some(end) = (from..inner.len()).find(|&i| is_punct(&inner[i], ';')) {
                used.extend(inner[from..=end].iter().cloned());
                from = end + 1;
            } else {
                from += 1;
            }
        }
    }
    used.into_iter().collect()
}

/// The name of a block's module: `order_aggregate`, `place_order_command`, `money_values`, at the
/// span of the block's name, so that a clash with a module of the author's is told there.
pub(crate) fn named(of: &Ident, kind: &str) -> Ident {
    let written = of.to_string();
    let bare = Ident::new(written.trim_start_matches("r#"), of.span());
    Ident::new(
        &format!("{}_{kind}", crate::fields::snake_case(&bare)),
        of.span(),
    )
}

/// The items of `stream` taken apart: every item but an `impl`, as it stands, and each `impl`,
/// for the block's module. An item it does not know stops the split, and it and everything after
/// it stay where they stand.
pub(crate) fn impls_apart(stream: TokenStream) -> (TokenStream, TokenStream) {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let mut kept = Vec::new();
    let mut moved = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        let start = at;
        // Outer attributes, doc comments among them.
        while at + 1 < trees.len()
            && is_punct(&trees[at], '#')
            && is_group(&trees[at + 1], Delimiter::Bracket)
        {
            at += 2;
        }
        // A visibility.
        let mut word = at;
        if trees.get(word).is_some_and(|t| is_ident(t, "pub")) {
            word += 1;
            if trees
                .get(word)
                .is_some_and(|t| is_group(t, Delimiter::Parenthesis))
            {
                word += 1;
            }
        }
        let Some(keyword) = trees.get(word) else {
            kept.extend(trees[start..].iter().cloned());
            break;
        };
        let end = if is_ident(keyword, "impl") {
            (word..trees.len()).find(|&i| is_group(&trees[i], Delimiter::Brace))
        } else if is_ident(keyword, "struct")
            || is_ident(keyword, "enum")
            || is_ident(keyword, "use")
        {
            (word..trees.len()).find(|&i| {
                is_punct(&trees[i], ';')
                    || (!is_ident(keyword, "use") && is_group(&trees[i], Delimiter::Brace))
            })
        } else {
            None
        };
        let Some(end) = end else {
            kept.extend(trees[start..].iter().cloned());
            break;
        };
        let item = &trees[start..=end];
        if is_ident(keyword, "impl") {
            moved.extend(visible_from_parent(item.iter().cloned().collect()));
        } else {
            kept.extend(item.iter().cloned());
        }
        at = end + 1;
    }
    (kept.into_iter().collect(), moved.into_iter().collect())
}

/// An `impl` written for a child module: in an inherent `impl`, each function without a
/// visibility made visible to the parent and its other children, `pub(super)`, which is what a
/// function of no visibility was beside the block. A trait's `impl` takes none.
pub(crate) fn visible_from_parent(item: TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = item.into_iter().collect();
    let Some(body) = trees.iter().position(|t| is_group(t, Delimiter::Brace)) else {
        return trees.into_iter().collect();
    };
    if trees[..body].iter().any(|t| is_ident(t, "for")) {
        return trees.into_iter().collect();
    }
    let TokenTree::Group(group) = &trees[body] else {
        unreachable!("the body of an `impl` is a group in braces")
    };
    let inner = opened(group.stream());
    let mut again = Group::new(Delimiter::Brace, inner);
    again.set_span(group.span());
    let mut out: Vec<TokenTree> = trees[..body].to_vec();
    out.push(TokenTree::Group(again));
    out.extend(trees[body + 1..].iter().cloned());
    out.into_iter().collect()
}

/// The functions of an inherent `impl`'s body, each without a visibility given `pub(super)`.
/// A function's keyword `fn` stands at the top of the body, every other `fn` in a group.
pub(crate) fn opened(body: TokenStream) -> TokenStream {
    const MODIFIERS: [&str; 8] = [
        "open",
        "closed",
        "spec",
        "proof",
        "exec",
        "broadcast",
        "uninterp",
        "const",
    ];
    let trees: Vec<TokenTree> = body.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::with_capacity(trees.len() + 16);
    let mut at = 0;
    while at < trees.len() {
        if is_ident(&trees[at], "fn") {
            // The modifiers before it, already written to `out`.
            let mut first = out.len();
            while first > 0
                && matches!(&out[first - 1], TokenTree::Ident(i) if MODIFIERS.iter().any(|m| i == m))
            {
                first -= 1;
            }
            let has_visibility = (first > 0 && is_ident(&out[first - 1], "pub"))
                || (first > 1
                    && is_group(&out[first - 1], Delimiter::Parenthesis)
                    && is_ident(&out[first - 2], "pub"));
            if !has_visibility {
                let visible: Vec<TokenTree> = quote!(pub(super)).into_iter().collect();
                out.splice(first..first, visible);
            }
        }
        out.push(trees[at].clone());
        at += 1;
    }
    out.into_iter().collect()
}

/// The author's text written one module deeper: a path that starts at the parent, `super::`,
/// starts one module higher, so that it names what it named beside the block.
fn deeper(stream: TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let mut out = Vec::with_capacity(trees.len());
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => {
                let mut again = Group::new(group.delimiter(), deeper(group.stream()));
                again.set_span(group.span());
                out.push(TokenTree::Group(again));
            }
            TokenTree::Ident(ident) if ident == "super" && starts_a_path(&trees, at) => {
                out.push(tree.clone());
                let mut first = Punct::new(':', Spacing::Joint);
                first.set_span(ident.span());
                let mut second = Punct::new(':', Spacing::Alone);
                second.set_span(ident.span());
                out.push(TokenTree::Punct(first));
                out.push(TokenTree::Punct(second));
                out.push(TokenTree::Ident(Ident::new("super", ident.span())));
            }
            other => out.push(other.clone()),
        }
    }
    out.into_iter().collect()
}

/// Whether the `super` at `at` begins a path: followed by `::` and not after one.
fn starts_a_path(trees: &[TokenTree], at: usize) -> bool {
    let followed = matches!(trees.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':')
        && matches!(trees.get(at + 2), Some(TokenTree::Punct(p)) if p.as_char() == ':');
    let after = at >= 1 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == ':');
    followed && !after
}

fn is_ident(tree: &TokenTree, name: &str) -> bool {
    matches!(tree, TokenTree::Ident(ident) if ident == name)
}

fn is_punct(tree: &TokenTree, c: char) -> bool {
    matches!(tree, TokenTree::Punct(punct) if punct.as_char() == c)
}

fn is_group(tree: &TokenTree, delimiter: Delimiter) -> bool {
    matches!(tree, TokenTree::Group(group) if group.delimiter() == delimiter)
}
