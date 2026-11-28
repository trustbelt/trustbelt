//! One text, written as a formula and as code.
//!
//! The author writes a condition or an expression once. As a formula, each call of an operation
//! of a value, `x.f(..)`, becomes `x.spec_f(..)`, the formula `value_objects!` writes beside the
//! code of `f`, proved equal to it; and the two forms of example data a formula alone holds are
//! written out: a text written with its content, `Address("12 Mill Lane")`, as the frame's text
//! of those bytes, and a list written with its elements, `Lines([a, b])`, as `Lines::EMPTY` with
//! each added. As code it is copied as written, but for a condition, a sum or a replacement over
//! a list (`lines.all(|line: Line| ..)`), which the frame's code takes twice, as code and as a
//! formula that the code is proved to give. Nothing else changes, and every token keeps the span of the
//! author's text.

use proc_macro2::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};
use quote::{ToTokens, quote, quote_spanned};

/// Whether a text is written as a formula (`spec`) or as code (`exec`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Formula,
    Code,
}

/// The text as a formula or as code.
pub fn twin(tokens: &TokenStream, mode: Mode) -> TokenStream {
    match mode {
        Mode::Code => code(tokens),
        Mode::Formula => formula(tokens),
    }
}

/// The operations of a list that take a closure, which the code writes twice.
const OVER_A_LIST: [&str; 6] = ["all", "any", "sum", "without", "replacing", "first"];

/// The text as code: as written, but for each condition, sum or replacement over a list,
/// `.all(|line: Line| ..)`, `.any(..)`, `.without(..)`, `.sum(start, |total: Quantity, line: Line|
/// ..)` and `.replacing(|line: Line| .., |line: Line| ..)`, whose closure is written as code with an
/// `ensures` that it gives its formula, and then again as that formula, in `Ghost`, which is what
/// the frame's code of the operation is proved to give. A closure whose parameters do not each
/// name their type is left as written: `fields::typed_closures` refuses it first.
pub fn code(tokens: &TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => {
                let called = at > 1
                    && matches!(&trees[at - 1], TokenTree::Ident(name) if OVER_A_LIST.contains(&name.to_string().as_str()))
                    && matches!(&trees[at - 2], TokenTree::Punct(p) if p.as_char() == '.')
                    && group.delimiter() == Delimiter::Parenthesis;
                let rewritten = if called {
                    match &trees[at - 1] {
                        TokenTree::Ident(name) => over_a_list(name, group),
                        _ => None,
                    }
                } else {
                    None
                };
                match rewritten {
                    Some(stream) => out.push(regroup(group, stream)),
                    None => out.push(regroup(group, code(&group.stream()))),
                }
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                out.push(tree.clone());
            }
        }
    }
    out.into_iter().collect()
}

/// The arguments of `.all(..)`, `.any(..)`, `.without(..)`, `.sum(..)` or `.replacing(..)`
/// written as the frame's code takes them, or `None` where they are not closures whose parameters
/// each name their type.
fn over_a_list(name: &Ident, group: &Group) -> Option<TokenStream> {
    use syn::parse::Parser;
    let arguments = syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
        .parse2(group.stream())
        .ok()?;
    let arguments: Vec<&syn::Expr> = arguments.iter().collect();
    match (name.to_string().as_str(), arguments.as_slice()) {
        ("all" | "any" | "without", [syn::Expr::Closure(closure)]) => twice(name, closure, |_| {
            Some(quote_spanned! {name.span()=> bool })
        }),
        ("sum", [start, syn::Expr::Closure(closure)]) => {
            let start = code(&start.to_token_stream());
            let add = twice(name, closure, |types| match types {
                [total, _] => Some(total.to_token_stream()),
                _ => None,
            })?;
            Some(quote_spanned! {name.span()=> #start, #add })
        }
        ("first", [syn::Expr::Closure(test), otherwise]) => {
            let test = twice(name, test, |_| Some(quote_spanned! {name.span()=> bool }))?;
            let otherwise = code(&otherwise.to_token_stream());
            Some(quote_spanned! {name.span()=> #test, #otherwise })
        }
        ("replacing", [syn::Expr::Closure(test), syn::Expr::Closure(by)]) => {
            let test = twice(name, test, |_| Some(quote_spanned! {name.span()=> bool }))?;
            // What replaces an element is an element of the same list.
            let by = twice(name, by, |types| match types {
                [element] => Some(element.to_token_stream()),
                _ => None,
            })?;
            Some(quote_spanned! {name.span()=> #test, #by })
        }
        _ => None,
    }
}

/// One closure over a list, as code with an `ensures` that it gives its formula, and then that
/// formula in `Ghost`; `gives` names what it gives from the types of its parameters. `None` where
/// a parameter does not name its type, or where an element's closure binds other than one.
fn twice(
    name: &Ident,
    closure: &syn::ExprClosure,
    gives: impl Fn(&[syn::Type]) -> Option<TokenStream>,
) -> Option<TokenStream> {
    let mut types = Vec::new();
    for input in &closure.inputs {
        match input {
            syn::Pat::Type(typed) if matches!(typed.pat.as_ref(), syn::Pat::Ident(_)) => {
                types.push(typed.ty.as_ref().clone());
            }
            _ => return None,
        }
    }
    let wanted = if name == "sum" { 2 } else { 1 };
    if types.len() != wanted {
        return None;
    }
    let gives = gives(&types)?;
    let inputs = closure.inputs.iter();
    let inputs_again = closure.inputs.iter();
    let body = closure.body.to_token_stream();
    let as_formula = formula(&body);
    let as_code = code(&body);
    let found = Ident::new("found", Span::mixed_site());
    Some(quote_spanned! {closure.or1_token.span=>
        |#(#inputs),*| -> (#found: #gives)
            ensures #found == (#as_formula),
        { #as_code },
        Ghost(|#(#inputs_again),*| #as_formula)
    })
}

/// The text as a formula: each call of an operation of a value names its formula, and example
/// data written with its content, a text or a list, is written out.
pub fn formula(tokens: &TokenStream) -> TokenStream {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut skip = false;
    for (at, tree) in trees.iter().enumerate() {
        if skip {
            skip = false;
            continue;
        }
        // A list written with its elements, `Lines([a, b])`: the empty list with each added.
        if let (TokenTree::Ident(name), Some(TokenTree::Group(group))) = (tree, trees.get(at + 1))
            && let Some(elements) = listed(name, group)
        {
            out.extend(elements);
            skip = true;
            continue;
        }
        match tree {
            TokenTree::Literal(literal) => {
                match syn::parse2::<syn::LitStr>(literal.to_token_stream()) {
                    // A text written with its content: the frame's text of its bytes.
                    Ok(text) => out.extend(written_text(&text)),
                    Err(_) => out.push(tree.clone()),
                }
            }
            TokenTree::Ident(name) => {
                let after_dot =
                    at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
                let called = matches!(trees.get(at + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis);
                let written_here = *name == "contains_key" || name.to_string().starts_with("spec_");
                if after_dot && called && !written_here {
                    out.push(TokenTree::Ident(Ident::new(
                        &format!("spec_{name}"),
                        name.span(),
                    )));
                } else {
                    out.push(tree.clone());
                }
            }
            TokenTree::Group(group) => out.push(regroup(group, formula(&group.stream()))),
            TokenTree::Punct(_) => out.push(tree.clone()),
        }
    }
    out.into_iter().collect()
}

/// `Lines([a, b])`, a list of example data, as `Lines::EMPTY.spec_with(a).spec_with(b)`: a name of
/// a type, a capital first, followed by parentheses that hold one list in brackets.
fn listed(name: &Ident, group: &Group) -> Option<TokenStream> {
    if group.delimiter() != Delimiter::Parenthesis
        || !name.to_string().starts_with(|c: char| c.is_uppercase())
    {
        return None;
    }
    let inside: Vec<TokenTree> = group.stream().into_iter().collect();
    let [TokenTree::Group(brackets)] = inside.as_slice() else {
        return None;
    };
    if brackets.delimiter() != Delimiter::Bracket {
        return None;
    }
    let mut elements: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for tree in brackets.stream() {
        match &tree {
            TokenTree::Punct(p) if p.as_char() == ',' => elements.push(Vec::new()),
            _ => elements
                .last_mut()
                .expect("one element at least")
                .push(tree),
        }
    }
    let span = name.span();
    let mut out = quote_spanned! {span=> #name::EMPTY };
    for element in elements.into_iter().filter(|element| !element.is_empty()) {
        let element = formula(&element.into_iter().collect());
        out.extend(quote_spanned! {span=> .spec_with(#element) });
    }
    Some(out)
}

/// Whether a block's text writes a text with its content: a literal of text anywhere in it but in
/// an attribute, such as a doc comment.
pub(crate) fn writes_a_text(tokens: &TokenStream) -> bool {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    trees.iter().enumerate().any(|(at, tree)| match tree {
        TokenTree::Literal(literal) => {
            let written = literal.to_string();
            written.starts_with('"') || written.starts_with("r\"") || written.starts_with("r#")
        }
        TokenTree::Group(group) => {
            let attribute = group.delimiter() == Delimiter::Bracket
                && at > 0
                && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '#');
            !attribute && writes_a_text(&group.stream())
        }
        TokenTree::Ident(_) | TokenTree::Punct(_) => false,
    })
}

/// Whether a formula holds a text written with its content, as `written_text` writes it.
pub(crate) fn holds_a_written_text(tokens: &TokenStream) -> bool {
    tokens.clone().into_iter().any(|tree| match tree {
        TokenTree::Ident(ident) => ident == "spec_written",
        TokenTree::Group(group) => holds_a_written_text(&group.stream()),
        TokenTree::Literal(_) | TokenTree::Punct(_) => false,
    })
}

/// What each proof of a block's example data starts with when the block writes a text: the
/// frame's lemmas that a text holds the content it was written with, and that two contents differ
/// where a byte does, so that Verus tells `Address("12 Mill Lane")` from `Address("7 Hill Road")`
/// and an example or a scenario can show the branch of a decision where two texts differ. A block
/// that writes no text gets nothing, and its proofs are as before.
pub(crate) fn texts_told_apart(writes: bool) -> TokenStream {
    if writes {
        quote! { broadcast use ::trustbelt_domain::text::group_written; }
    } else {
        TokenStream::new()
    }
}

/// Whether a block's text takes elements off a list or replaces them: a call of `.without(..)`
/// or `.replacing(..)` anywhere in it.
pub(crate) fn changes_a_list(tokens: &TokenStream) -> bool {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    trees.iter().enumerate().any(|(at, tree)| match tree {
        TokenTree::Ident(name) => {
            (name == "without" || name == "replacing" || name == "first")
                && at > 0
                && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.')
                && matches!(trees.get(at + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
        }
        TokenTree::Group(group) => changes_a_list(&group.stream()),
        TokenTree::Literal(_) | TokenTree::Punct(_) => false,
    })
}

/// What the proof that each event lands starts with when the block takes elements off a list or
/// replaces them: the frame's lemmas that the list holds no more than it did and that what every
/// element satisfied, every element still satisfies, which an invariant of the state reads.
/// Without them Verus unfolds the operation over every place, which runs out of its resources
/// for a list of 32. A block that changes no list gets nothing.
pub(crate) fn lists_changed(changes: bool) -> TokenStream {
    if changes {
        quote! { broadcast use ::trustbelt_domain::list::group_list; }
    } else {
        TokenStream::new()
    }
}

/// `"12 Mill Lane"` in example data, as the frame's text of its bytes.
fn written_text(text: &syn::LitStr) -> TokenStream {
    let span = text.span();
    let bytes = text.value().into_bytes().into_iter().map(|byte| {
        let byte = proc_macro2::Literal::u8_suffixed(byte);
        quote_spanned! {span=> .push(#byte) }
    });
    quote_spanned! {span=>
        ::trustbelt_domain::text::Text::spec_written(::vstd::seq::Seq::<u8>::empty() #(#bytes)*)
    }
}

/// A group with new contents, at the span of the old one.
pub fn regroup(group: &Group, stream: TokenStream) -> TokenTree {
    let mut made = Group::new(group.delimiter(), stream);
    made.set_span(group.span());
    TokenTree::Group(made)
}

/// The text with each name in `names` replaced by what `with` gives for it, everywhere but after
/// a `.` (a field or a method of that name).
pub fn replaced(
    tokens: &TokenStream,
    names: &[Ident],
    with: &dyn Fn(&Ident) -> TokenStream,
    grouped: bool,
) -> TokenStream {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(name) => {
                let after_dot =
                    at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
                if !after_dot && names.iter().any(|n| n == name) {
                    if grouped {
                        let mut group = Group::new(Delimiter::Parenthesis, with(name));
                        group.set_span(name.span());
                        out.push(TokenTree::Group(group));
                    } else {
                        out.extend(with(name));
                    }
                } else {
                    out.push(tree.clone());
                }
            }
            TokenTree::Group(group) => out.push(regroup(
                group,
                replaced(&group.stream(), names, with, grouped),
            )),
            TokenTree::Punct(_) | TokenTree::Literal(_) => out.push(tree.clone()),
        }
    }
    out.into_iter().collect()
}

/// The text of an invariant of the context, as a formula about the tables it reads, each a
/// parameter of the block's own of the table's name (`crate::fields::own`): `t.has(k)` is whether
/// the table `t` holds `k`, `t.at(k)` the aggregate it holds there.
pub fn over_tables(tokens: &TokenStream, tables: &[Ident]) -> TokenStream {
    let base = |table: &Ident| {
        vec![TokenTree::Ident(crate::fields::own_at(
            &table.to_string(),
            table.span(),
        ))]
    };
    tables_read_as(tokens, &base, tables)
}

/// The tables of `tables` that the text of an invariant reads, in the order of `tables`.
pub fn tables_read(tokens: &TokenStream, tables: &[Ident]) -> Vec<Ident> {
    fn found(tokens: &TokenStream, tables: &[Ident], read: &mut Vec<String>) {
        let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
        for (at, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Ident(name) if tables.iter().any(|t| t == name) => {
                    let after_dot = at > 0
                        && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
                    if !after_dot {
                        read.push(name.to_string());
                    }
                }
                TokenTree::Group(group) => found(&group.stream(), tables, read),
                _ => {}
            }
        }
    }
    let mut read = Vec::new();
    found(tokens, tables, &mut read);
    tables
        .iter()
        .filter(|t| read.contains(&t.to_string()))
        .cloned()
        .collect()
}

/// The text of an invariant with each table it reads written as `base` gives it.
pub(crate) fn tables_read_as(
    tokens: &TokenStream,
    base: &dyn Fn(&Ident) -> Vec<TokenTree>,
    tables: &[Ident],
) -> TokenStream {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        let table = match &trees[at] {
            TokenTree::Ident(name) if tables.iter().any(|t| t == name) => {
                let after_dot =
                    at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
                (!after_dot).then(|| name.clone())
            }
            _ => None,
        };
        if let Some(table) = table {
            let method = match (trees.get(at + 1), trees.get(at + 2), trees.get(at + 3)) {
                (
                    Some(TokenTree::Punct(dot)),
                    Some(TokenTree::Ident(method)),
                    Some(TokenTree::Group(args)),
                ) if dot.as_char() == '.' && args.delimiter() == Delimiter::Parenthesis => {
                    Some((method.clone(), args.clone()))
                }
                _ => None,
            };
            let span = table.span();
            let mut written: Vec<TokenTree> = base(&table);
            match method {
                Some((method, args)) if method == "has" => {
                    written.push(TokenTree::Punct(Punct::new('.', Spacing::Alone)));
                    written.push(TokenTree::Ident(Ident::new("contains_key", method.span())));
                    written.push(regroup(&args, tables_read_as(&args.stream(), base, tables)));
                    at += 4;
                }
                Some((method, args)) if method == "at" => {
                    let mut index = Group::new(
                        Delimiter::Bracket,
                        tables_read_as(&args.stream(), base, tables),
                    );
                    index.set_span(args.span());
                    written.push(TokenTree::Group(index));
                    let _ = method;
                    at += 4;
                }
                _ => {
                    at += 1;
                }
            }
            let mut group = Group::new(Delimiter::Parenthesis, written.into_iter().collect());
            group.set_span(span);
            out.push(TokenTree::Group(group));
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => out.push(regroup(
                group,
                tables_read_as(&group.stream(), base, tables),
            )),
            other => out.push(other.clone()),
        }
        at += 1;
    }
    out.into_iter().collect()
}

/// Verus's implication, `==>`, as one operator: `quote!` would part it into `==` and `>`.
pub fn implies() -> TokenStream {
    [
        TokenTree::Punct(Punct::new('=', Spacing::Joint)),
        TokenTree::Punct(Punct::new('=', Spacing::Joint)),
        TokenTree::Punct(Punct::new('>', Spacing::Alone)),
    ]
    .into_iter()
    .collect()
}

/// Verus's extensional equality, `=~=`, as one operator.
pub fn extensionally_equal() -> TokenStream {
    [
        TokenTree::Punct(Punct::new('=', Spacing::Joint)),
        TokenTree::Punct(Punct::new('~', Spacing::Joint)),
        TokenTree::Punct(Punct::new('=', Spacing::Alone)),
    ]
    .into_iter()
    .collect()
}
