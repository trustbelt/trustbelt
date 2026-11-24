//! A fact an external command carries about other aggregates, written once and written out as
//! `truthful` (a formula about the context) and as `checks` (code over the unit of work's tables).
//!
//! A fact is a condition over the command's key and the command, in which a table is read in one
//! of two ways, nothing else:
//!
//! ```text
//! // One aggregate, by its key:
//! (command.membership == Membership::Member) == match members.get(command.member) {
//!     Some(Joined) | Some(Rewarded) => true,
//!     Some(NotJoined) | None => false,
//! }
//! // Every aggregate of a table, walked by the frame's `Table::any`:
//! (command.card_use == CardUse::Taken) == members.any(|member| match member {
//!     Joined(held) | Rewarded(held) => held.card == command.card,
//!     NotJoined => false,
//! })
//! ```
//!
//! An aggregate alone, under no key, is read by its name, as an invariant reads it:
//!
//! ```text
//! (command.room == BookRoom::HasRoom) == book.cash.debit.can_add(command.amount)
//! ```
//!
//! Each `match` names the states of the table's aggregate as the other blocks do, and every token
//! keeps the author's span. An arm of several states holds for each: it binds one name in each of
//! them, or none, and one that reads the name it binds is written once for each state.

use proc_macro2::TokenStream;
use quote::{ToTokens, quote, quote_spanned};
use syn::parse::Parser;
use syn::{Expr, Ident, Pat};

use crate::fields::uses;
use crate::formula::{Mode, twin};
use crate::state::{StatePat, alternatives, read_or_unbound, shared_binding};

/// A table the fact may read: its name, the aggregate it holds and the type of its keys, or
/// `None` for an aggregate alone.
pub struct Readable<'a> {
    pub name: &'a Ident,
    pub aggregate: &'a Ident,
    pub key: Option<&'a syn::Type>,
}

pub(crate) const FORMS: &str = "a fact reads a table in one of two ways: one aggregate by its key, \
                     `match members.get(command.member) { Some(Joined) => true, Some(NotJoined) | None => false }`, \
                     or every aggregate, `members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false })`; \
                     an aggregate alone is read by its name, `book.cash.debit.can_add(command.amount)`";

/// The table of keys an expression names, if it is one.
fn table_named<'a>(expr: &Expr, tables: &'a [Readable<'a>]) -> Option<&'a Readable<'a>> {
    match expr {
        Expr::Path(path) => {
            let ident = path.path.get_ident()?;
            tables.iter().find(|t| t.name == ident && t.key.is_some())
        }
        _ => None,
    }
}

/// The text with each aggregate alone it names by its name read from the context (`self.book`):
/// a name after a `.` is a field, and stays.
fn alone_read(tokens: &TokenStream, tables: &[Readable<'_>]) -> TokenStream {
    use proc_macro2::TokenTree;
    let mut out: Vec<TokenTree> = Vec::new();
    for tree in tokens.clone() {
        let after_dot = matches!(out.last(), Some(TokenTree::Punct(p)) if p.as_char() == '.');
        match tree {
            TokenTree::Ident(word)
                if !after_dot && tables.iter().any(|t| t.key.is_none() && *t.name == word) =>
            {
                out.extend(quote_spanned! {word.span()=> self.#word });
            }
            TokenTree::Group(group) => {
                let mut inner =
                    proc_macro2::Group::new(group.delimiter(), alone_read(&group.stream(), tables));
                inner.set_span(group.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other),
        }
    }
    out.into_iter().collect()
}

/// The fact as a formula about the context (`self`, a context) or as code over the unit of
/// work (`self`, a working set).
pub fn written(expr: &Expr, tables: &[Readable<'_>], mode: Mode) -> syn::Result<TokenStream> {
    written_in(expr, tables, mode, false)
}

/// The fact as `written` writes it; a formula `viewed` is about the context the unit of work
/// shows (`self.members@`), as the code's own conditions read it, and otherwise about the context
/// (`self.members`).
fn written_in(
    expr: &Expr,
    tables: &[Readable<'_>],
    mode: Mode,
    viewed: bool,
) -> syn::Result<TokenStream> {
    let written =
        |expr: &Expr, tables: &[Readable<'_>], mode: Mode| written_in(expr, tables, mode, viewed);
    match expr {
        Expr::Unary(unary) => {
            let op = &unary.op;
            let inner = written(&unary.expr, tables, mode)?;
            Ok(quote! { #op #inner })
        }
        Expr::Binary(binary) => {
            let op = &binary.op;
            let left = written(&binary.left, tables, mode)?;
            let right = written(&binary.right, tables, mode)?;
            Ok(quote! { (#left) #op (#right) })
        }
        Expr::Paren(paren) => {
            let inner = written(&paren.expr, tables, mode)?;
            Ok(quote_spanned! {paren.paren_token.span.join()=> (#inner) })
        }
        Expr::MethodCall(call) if table_named(&call.receiver, tables).is_some() => {
            let table = table_named(&call.receiver, tables).expect("checked above");
            match (call.method.to_string().as_str(), call.args.len()) {
                ("any", 1) => any(table, &call.args[0], tables, mode, viewed),
                _ => Err(syn::Error::new(call.method.span(), FORMS)),
            }
        }
        Expr::Match(matched) => {
            let read = match matched.expr.as_ref() {
                Expr::MethodCall(call) => table_named(&call.receiver, tables)
                    .filter(|_| call.method == "get" && call.args.len() == 1)
                    .map(|table| (table, &call.args[0])),
                _ => None,
            };
            match read {
                Some((table, key)) => by_key(table, key, &matched.arms, tables, mode, viewed),
                None => Err(syn::Error::new_spanned(
                    &matched.expr,
                    format!("a `match` in a fact reads one aggregate by its key; {FORMS}"),
                )),
            }
        }
        other => {
            let tokens = other.to_token_stream();
            if let Some(table) = tables
                .iter()
                .find(|t| t.key.is_some() && uses(&tokens, t.name))
            {
                return Err(syn::Error::new_spanned(
                    other,
                    format!(
                        "this part of the fact names the table `{}`; {FORMS}",
                        table.name
                    ),
                ));
            }
            Ok(twin(&alone_read(&tokens, tables), mode))
        }
    }
}

/// Refuses a name the fact binds that hides one already seen (`seen`: the command's key,
/// `command`, and what an enclosing walk or read bound): a walk binds its aggregate and each arm
/// the state it names, a read by key each arm's state.
pub fn bindings(expr: &Expr, tables: &[Readable<'_>], seen: &[Ident]) -> syn::Result<()> {
    let arms_bind = |arms: &[syn::Arm], seen: &[Ident], by_key: bool| -> syn::Result<()> {
        // Each state is named by one arm.
        let mut named: Vec<Ident> = Vec::new();
        for arm in arms {
            if by_key {
                for found in found_or_none(arm.pat.to_token_stream())? {
                    named.push(match found {
                        Some(state) => state.name,
                        None => Ident::new("None", arm.fat_arrow_token.spans[0]),
                    });
                }
            } else {
                named.extend(
                    states_of(arm.pat.to_token_stream())?
                        .into_iter()
                        .map(|p| p.name),
                );
            }
        }
        crate::fields::once(&named, "the arms of this `match`")?;
        for arm in arms {
            let (states, none): (Vec<StatePat>, bool) = if by_key {
                let found = found_or_none(arm.pat.to_token_stream())?;
                let none = found.iter().any(Option::is_none);
                (found.into_iter().flatten().collect(), none)
            } else {
                (states_of(arm.pat.to_token_stream())?, false)
            };
            // An arm of several states holds for each, and binds one name in each, or none; a
            // name an arm binds to its state is read in the arm.
            let shared = shared_binding(&states, FACT_EXAMPLE)?;
            read_or_unbound(&states, &arm.body.to_token_stream())?;
            let mut inner = seen.to_vec();
            if let Some(bound) = shared {
                if none {
                    return Err(syn::Error::new(
                        bound.span(),
                        format!(
                            "this arm binds `{bound}` and also stands for `None`, where there is \
                             nothing to bind: give `None` an arm of its own, as in `Some(Joined(joined)) \
                             => joined.card == command.card, Some(NotJoined) | None => false`"
                        ),
                    ));
                }
                crate::fields::not_hiding(&inner, &bound)?;
                inner.push(bound);
            }
            bindings(&arm.body, tables, &inner)?;
        }
        Ok(())
    };
    match expr {
        Expr::Unary(unary) => bindings(&unary.expr, tables, seen),
        Expr::Binary(binary) => {
            bindings(&binary.left, tables, seen)?;
            bindings(&binary.right, tables, seen)
        }
        Expr::Paren(paren) => bindings(&paren.expr, tables, seen),
        Expr::MethodCall(call) if table_named(&call.receiver, tables).is_some() => {
            match call.args.first() {
                Some(Expr::Closure(closure)) => {
                    let mut inner = seen.to_vec();
                    for input in &closure.inputs {
                        crate::fields::binds(&mut inner, input)?;
                    }
                    match closure.body.as_ref() {
                        Expr::Match(matched) => arms_bind(&matched.arms, &inner, false),
                        other => bindings(other, tables, &inner),
                    }
                }
                Some(_) | None => Ok(()),
            }
        }
        Expr::Match(matched) => arms_bind(&matched.arms, seen, true),
        _ => Ok(()),
    }
}

/// `t.any(|x| match x { .. })`: whether some aggregate of the table satisfies the condition.
fn any(
    table: &Readable<'_>,
    argument: &Expr,
    tables: &[Readable<'_>],
    mode: Mode,
    viewed: bool,
) -> syn::Result<TokenStream> {
    let message = || {
        syn::Error::new_spanned(
            argument,
            format!(
                "`{}.any` takes the condition on one aggregate as \
                 `|aggregate| match aggregate {{ .. }}`, with an arm for each state",
                table.name
            ),
        )
    };
    let Expr::Closure(closure) = argument else {
        return Err(message());
    };
    let bound = match closure.inputs.iter().collect::<Vec<_>>().as_slice() {
        [Pat::Ident(bound)] => bound.ident.clone(),
        _ => return Err(message()),
    };
    let Expr::Match(matched) = closure.body.as_ref() else {
        return Err(message());
    };
    match matched.expr.as_ref() {
        Expr::Path(path) if path.path.is_ident(&bound) => {}
        _ => return Err(message()),
    }
    let (name, aggregate) = (table.name, table.aggregate);
    let key = table
        .key
        .expect("a table walked holds its aggregates by key");
    // The names the block invents are its own: at the site of the macro, where the author's text
    // cannot name them, so that a command's key or a field of that name is never taken for them.
    let stored_key = Ident::new("stored_key", proc_macro2::Span::mixed_site());
    let found = Ident::new("found", proc_macro2::Span::mixed_site());
    // The formula inside the code reads the context the unit of work shows.
    let arms = |mode: Mode, viewed: bool| -> syn::Result<Vec<TokenStream>> {
        matched
            .arms
            .iter()
            .map(|arm| {
                refuse_guard(arm)?;
                let states = states_of(arm.pat.to_token_stream())?;
                let body = written_in(&arm.body, tables, mode, viewed)?;
                let read = arm.body.to_token_stream();
                // An arm of several states that reads what it binds is written once for each.
                if states.len() > 1 && reads_binding(&states, &read) {
                    let each = states.iter().map(|p| {
                        let pattern = p.pattern_for(aggregate, &read);
                        quote! { #pattern => { #body } }
                    });
                    return Ok(quote! { #(#each)* });
                }
                let patterns = states.iter().map(|p| {
                    if states.len() > 1 {
                        p.ignoring(aggregate)
                    } else {
                        p.pattern_for(aggregate, &read)
                    }
                });
                Ok(quote! { #(#patterns)|* => { #body } })
            })
            .collect()
    };
    match mode {
        Mode::Formula => {
            let formula = arms(Mode::Formula, viewed)?;
            let table = if viewed {
                quote_spanned! {name.span()=> self.#name@ }
            } else {
                quote_spanned! {name.span()=> self.#name }
            };
            Ok(quote_spanned! {name.span()=>
                (exists|#stored_key: #key| #[trigger] #table.contains_key(#stored_key)
                    && (match #table[#stored_key] { #(#formula)* }))
            })
        }
        Mode::Code => {
            let formula = arms(Mode::Formula, true)?;
            let code = arms(Mode::Code, true)?;
            Ok(quote_spanned! {name.span()=>
                self.#name.any(
                    |#bound: &#aggregate| -> (#found: bool)
                        ensures #found == (match *#bound { #(#formula)* }),
                    { match *#bound { #(#code)* } },
                    Ghost(|#bound: #aggregate| match #bound { #(#formula)* }),
                )
            })
        }
    }
}

/// `match t.get(key) { Some(State) => .., None => .. }`: what one aggregate says, or that there
/// is none.
fn by_key(
    table: &Readable<'_>,
    key: &Expr,
    arms: &[syn::Arm],
    tables: &[Readable<'_>],
    mode: Mode,
    viewed: bool,
) -> syn::Result<TokenStream> {
    let (name, aggregate) = (table.name, table.aggregate);
    let mut written_arms = Vec::new();
    for arm in arms {
        refuse_guard(arm)?;
        let body = written_in(&arm.body, tables, mode, viewed)?;
        let alternatives = found_or_none(arm.pat.to_token_stream())?;
        let read = arm.body.to_token_stream();
        // An arm of several states that reads what it binds is written once for each; it stands
        // for no `None`, which `bindings` refuses.
        let states: Vec<StatePat> = alternatives.iter().flatten().cloned().collect();
        if alternatives.len() > 1
            && alternatives.iter().all(Option::is_some)
            && reads_binding(&states, &read)
        {
            for state in &states {
                let pattern = state.pattern_for(aggregate, &read);
                written_arms.push(quote! { Some(#pattern) => { #body } });
            }
            continue;
        }
        let patterns = alternatives.iter().map(|alternative| match alternative {
            Some(state) => {
                let state = if alternatives.len() > 1 {
                    state.ignoring(aggregate)
                } else {
                    state.pattern_for(aggregate, &arm.body.to_token_stream())
                };
                quote! { Some(#state) }
            }
            None => quote! { None },
        });
        written_arms.push(quote! { #(#patterns)|* => { #body } });
    }
    let key = twin(&key.to_token_stream(), mode);
    let found = Ident::new("found", proc_macro2::Span::mixed_site());
    let read = match mode {
        Mode::Formula if viewed => quote_spanned! {name.span()=>
            if self.#name@.contains_key(#key) { Some(self.#name@[#key]) } else { None }
        },
        Mode::Formula => quote_spanned! {name.span()=>
            if self.#name.contains_key(#key) { Some(self.#name[#key]) } else { None }
        },
        Mode::Code => quote_spanned! {name.span()=>
            match self.#name.get(&#key) { Some(#found) => Some(*#found), None => None }
        },
    };
    Ok(quote! { (match (#read) { #(#written_arms)* }) })
}

/// An arm of a fact of several states, as an author writes one, for the messages.
const FACT_EXAMPLE: &str = "members.any(|member| match member { Joined(held) | Rewarded(held) => held.card == command.card, NotJoined => false })";

/// Whether an arm reads the name one of its states binds.
fn reads_binding(states: &[StatePat], body: &TokenStream) -> bool {
    states
        .iter()
        .any(|p| p.bound().is_some_and(|bound| uses(body, &bound)))
}

fn refuse_guard(arm: &syn::Arm) -> syn::Result<()> {
    match &arm.guard {
        Some((keyword, _)) => Err(syn::Error::new(
            keyword.span,
            "an arm of a fact takes no `if`: write the condition in its body",
        )),
        None => Ok(()),
    }
}

/// The place of an arm of a fact on a table, for the messages.
fn arm_place() -> crate::fields::Place {
    crate::fields::Place::new(
        "bounded_context",
        "in an arm of a fact on a table",
        FACT_EXAMPLE,
    )
}

/// The states an arm of a fact on a table names, joined by `|`.
pub(crate) fn states_of(tokens: TokenStream) -> syn::Result<Vec<StatePat>> {
    syn::parse::Parser::parse2(
        |input: syn::parse::ParseStream<'_>| alternatives(input, &arm_place()),
        tokens,
    )
}

/// The alternatives of an arm on what a table holds under a key: `Some(State)` or `None`.
pub(crate) fn found_or_none(tokens: TokenStream) -> syn::Result<Vec<Option<StatePat>>> {
    let parser = |input: syn::parse::ParseStream<'_>| -> syn::Result<Vec<Option<StatePat>>> {
        let mut out = Vec::new();
        loop {
            if crate::fields::is_word(input, "None") {
                let _none: Ident = input.parse()?;
                out.push(None);
            } else {
                crate::fields::word(
                    input,
                    "Some",
                    "an arm on what a table holds under a key is `Some(State)` or `None`",
                )?;
                arm_place().group(
                    input,
                    proc_macro2::Delimiter::Parenthesis,
                    "the state in parentheses after `Some`",
                )?;
                let held;
                syn::parenthesized!(held in input);
                out.push(Some(StatePat::read(&held, &arm_place())?));
            }
            if input.peek(syn::Token![|]) {
                let _bar: syn::Token![|] = input.parse()?;
            } else {
                break;
            }
        }
        Ok(out)
    };
    parser.parse2(tokens)
}
