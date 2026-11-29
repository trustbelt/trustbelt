//! `joins`: several bounded contexts, each its own crate, as one bounded context.
//!
//! ```text
//! bounded_context! {
//!     /// The hire shop: its bookings, its courses and its members as one bounded context.
//!     Hire joins {
//!         Bookings tied by BookingsTie,
//!         Courses tied by CoursesTie,
//!         Members,
//!     }
//! }
//! ```
//!
//! The contexts stand in order, each tied only to contexts listed after it: every row but the
//! last says by which tie (`tied by <tie>`), or `untied`; the last says neither. The block gathers
//! each context and each tie through the macro of its name (`open::carrier`), checks the order at
//! the author's rows, and writes the joined context as the frame's pairs, each context beside what
//! follows it (`both::Both`), with where each tie finds the contexts it names (`Last`, `Here`,
//! `There`), which the author never writes. Beside it: the three theorems of the whole, its
//! working set over the ports of its contexts, and an enum of each kind of thing a context has,
//! one variant for each context, with its conversions to the pairs and back.

use proc_macro2::{Delimiter, Span, TokenStream};
use quote::{format_ident, quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Ident, Token};

use crate::bounded_context::{BoundedContext, snake};
use crate::fields::{Place, docs, is_word};
use crate::tie::{Shown, Tie};

/// The most contexts a `joins` joins: measured on 28 November, a whole of 60 contexts was proved,
/// one of 120 failed in the frame's lemma of the whole, and rustc stopped one of 200.
pub(crate) const MOST_CONTEXTS: usize = 60;

/// A `joins`, as its block is written.
pub(crate) struct Joins {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// The word `joins`.
    pub(crate) word: Ident,
    pub(crate) rows: Vec<JoinsRow>,
    /// The theorems about the whole written by hand in the joined crate, each a `proof fn`, after
    /// `theorems`; none for `theorems: none`.
    pub(crate) theorems: Vec<Ident>,
    pub(crate) text: TokenStream,
}

/// A row of `joins`: the context, and the tie of it to those after it, `untied`, or none for the
/// last.
pub(crate) struct JoinsRow {
    pub(crate) context: Ident,
    pub(crate) tied: Tied,
}

/// How a row of `joins` ties its context to those after it.
pub(crate) enum Tied {
    /// `tied by <tie>`: the tie's type.
    By(Ident),
    /// `untied`: the word.
    Untied(Ident),
    /// Neither: the last row.
    Last,
}

/// `joins` as an author writes it, for the messages.
pub(crate) const JOINS_EXAMPLE: &str = "/// The hire shop: its bookings, its courses and its members as one bounded context.\n    Hire joins {\n        Bookings tied by BookingsTie,\n        Courses tied by CoursesTie,\n        Members,\n    }\n    theorems: none,";

/// Whether the block is a `joins`: a name and the word `joins`, after its doc comments.
pub(crate) fn is_joins(input: ParseStream<'_>) -> bool {
    let fork = input.fork();
    if fork.call(Attribute::parse_outer).is_err() {
        return false;
    }
    let named: syn::Result<Ident> = fork.parse();
    named.is_ok() && is_word(&fork, "joins")
}

impl Parse for Joins {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let text: TokenStream = input.fork().parse()?;
        let docs = docs(input)?;
        let place = Place::new("bounded_context", "in a `joins`", JOINS_EXAMPLE);
        let name = place.name(input, "the name of the joined bounded context")?;
        let word = place.word(
            input,
            "joins",
            "`joins` and the contexts it joins in braces",
        )?;
        place.group(
            input,
            Delimiter::Brace,
            "the contexts joined, in braces, in order",
        )?;
        let inside;
        syn::braced!(inside in input);
        let mut rows = Vec::new();
        while !inside.is_empty() {
            let context = place.name(&inside, "a context joined")?;
            let tied = if is_word(&inside, "tied") {
                let _tied: Ident = inside.parse()?;
                place.word(&inside, "by", "`tied by` and the tie of the context")?;
                Tied::By(place.name(&inside, "the tie after `tied by`")?)
            } else if is_word(&inside, "untied") {
                Tied::Untied(inside.parse()?)
            } else {
                Tied::Last
            };
            rows.push(JoinsRow { context, tied });
            if inside.is_empty() {
                break;
            }
            let _comma: Token![,] = place.token(&inside, "`,` after the row")?;
        }
        let theorems = theorems_of(input, &place)?;
        place.ended(input, "nothing after `theorems`")?;
        crate::fields::documented(
            &docs,
            &name,
            "bounded_context",
            "the joined bounded context",
            JOINS_EXAMPLE,
        )?;
        Ok(Joins {
            docs,
            name,
            word,
            rows,
            theorems,
            text,
        })
    }
}

/// The last field of a `joins`, always written: `theorems: none,`, or the theorems about the whole
/// written by hand in the joined crate, `theorems { lemma_.., lemma_.., }`.
fn theorems_of(input: ParseStream<'_>, place: &Place) -> syn::Result<Vec<Ident>> {
    if !is_word(input, "theorems") {
        return Err(crate::fields::here(
            input,
            "a `joins` writes `theorems` last, after the braces of its contexts: the theorems \
             about the whole written by hand in this crate, each a `proof fn`, `theorems { \
             lemma_.., }`, or `theorems: none,` (`trustbelt docs blocks tie theorems`)",
        ));
    }
    let _word: Ident = input.parse()?;
    if input.peek(Token![:]) {
        let _colon: Token![:] = input.parse()?;
        place.word(input, "none", "`none`, or the theorems in braces")?;
        if input.peek(Token![,]) {
            let _comma: Token![,] = input.parse()?;
        }
        return Ok(Vec::new());
    }
    place.group(
        input,
        Delimiter::Brace,
        "the theorems in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut theorems = Vec::new();
    while !inside.is_empty() {
        theorems.push(place.name(
            &inside,
            "a theorem about the whole, a `proof fn` of this crate",
        )?);
        if inside.is_empty() {
            break;
        }
        let _comma: Token![,] = place.token(&inside, "`,` after the theorem")?;
    }
    if theorems.is_empty() {
        return Err(syn::Error::new(
            input.span(),
            "`theorems {}` names none: write `theorems: none,`",
        ));
    }
    crate::fields::once(theorems.iter(), "`theorems`")?;
    if input.peek(Token![,]) {
        let _comma: Token![,] = input.parse()?;
    }
    Ok(theorems)
}

/// Refuses a `joins` whose rows do not fit: the last ties nothing, every other row says by which
/// tie or `untied`, no context twice, at most `MOST_CONTEXTS`.
fn rows_fit(joins: &Joins) -> syn::Result<()> {
    let name = &joins.name;
    if joins.rows.len() < 2 {
        return Err(syn::Error::new(
            joins.word.span(),
            format!(
                "`{name}` joins {} context: a `joins` joins two contexts or more, in order",
                joins.rows.len()
            ),
        ));
    }
    if let Some(past) = joins.rows.get(MOST_CONTEXTS) {
        return Err(syn::Error::new(
            past.context.span(),
            format!(
                "`{name}` joins {} contexts, and a `joins` joins at most {MOST_CONTEXTS}: the \
                 frame proves the whole one pair inside the next, and past {MOST_CONTEXTS} the \
                 solver's proof of the whole fails. Merge two small contexts into one, and a \
                 `joins` of joins is not built",
                joins.rows.len()
            ),
        ));
    }
    crate::fields::once(joins.rows.iter().map(|r| &r.context), "`joins`")?;
    let last = joins.rows.len() - 1;
    for (at, row) in joins.rows.iter().enumerate() {
        match (&row.tied, at == last) {
            (Tied::Last, false) => {
                return Err(syn::Error::new(
                    row.context.span(),
                    format!(
                        "`{}` stands before other contexts in `{name}`, and says neither by which \
                         tie it is tied to them nor that it is not: write `tied by <tie>`, or \
                         `untied`; only the last row says neither",
                        row.context
                    ),
                ));
            }
            (Tied::By(tie), true) => {
                return Err(syn::Error::new(
                    tie.span(),
                    format!(
                        "`{}` stands last in `{name}`, and nothing stands after it to tie it to: \
                         a tie runs to contexts listed after its own; move `{}` before the \
                         contexts `{tie}` names, or, where it ties nothing, delete `tied by {tie}`",
                        row.context, row.context
                    ),
                ));
            }
            (Tied::Untied(word), true) => {
                return Err(syn::Error::new(
                    word.span(),
                    format!(
                        "`{}` stands last in `{name}`: the last row says neither `tied by` nor \
                         `untied`; delete `untied`",
                        row.context
                    ),
                ));
            }
            (Tied::By(_) | Tied::Untied(_), false) | (Tied::Last, true) => {}
        }
    }
    Ok(())
}

/// What the author's `joins` becomes: the call of the first context's macro, which gathers each
/// context and each tie in order, and hands them back to `bounded_context!`.
pub(crate) fn expand_written(joins: &Joins) -> syn::Result<TokenStream> {
    rows_fit(joins)?;
    let mut named: Vec<&Ident> = Vec::new();
    for row in &joins.rows {
        named.push(&row.context);
        if let Tied::By(tie) = &row.tied {
            named.push(tie);
        }
    }
    let (first, rest) = named
        .split_first()
        .expect("a `joins` names two contexts or more");
    let text = &joins.text;
    let check = bound_check(joins);
    Ok(quote! {
        #check
        #first! { @shown [#(#rest),*] { #text } }
    })
}

/// What the compiler checks of the rows before anything is written, each at its row: that every
/// context opens (`Open`), so that a row without `open` is refused there.
fn bound_check(joins: &Joins) -> TokenStream {
    let checks = joins.rows.iter().map(|row| {
        let context = &row.context;
        quote_spanned! {context.span()=> opened::<#context>(); }
    });
    let check = format_ident!("{}_rows_open", snake(&joins.name));
    let opened = format_ident!("{}_opened", snake(&joins.name));
    let checks = checks.map(|call| {
        let mut out = TokenStream::new();
        for tree in call {
            match tree {
                proc_macro2::TokenTree::Ident(ident) if ident == "opened" => {
                    out.extend([proc_macro2::TokenTree::Ident(opened.clone())]);
                }
                other => out.extend([other]),
            }
        }
        out
    });
    quote! {
        ::vstd::prelude::verus! {
            /// That each context of the `joins` writes `open`, what it opens to the contexts tied
            /// to it, which the compiler holds at its row.
            proof fn #check() {
                #(#checks)*
            }

            /// What each row is held to: its context opens.
            proof fn #opened<C: ::trustbelt_domain::both::Open>() {
            }
        }
    }
}

/// Where context `to` stands in what follows row `from`: `Here`, `Last`, or `There<..>`.
fn locator(from: usize, to: usize, last: usize) -> TokenStream {
    let first = from + 1;
    if to == first {
        if to == last {
            quote! { ::trustbelt_domain::both::Last }
        } else {
            quote! { ::trustbelt_domain::both::Here }
        }
    } else {
        let inner = locator(from + 1, to, last);
        quote! { ::trustbelt_domain::both::There<#inner> }
    }
}

/// What a `joins` becomes, its contexts and ties gathered in the order of its rows.
pub(crate) fn expand_shown(joins: Joins, shown: Vec<Shown>) -> syn::Result<TokenStream> {
    rows_fit(&joins)?;
    let name = &joins.name;
    let mut shown = shown.into_iter();
    let mut contexts: Vec<(TokenStream, BoundedContext)> = Vec::new();
    let mut ties: Vec<Option<(TokenStream, Tie)>> = Vec::new();
    for row in &joins.rows {
        let context = shown
            .next()
            .ok_or_else(|| syn::Error::new(row.context.span(), crate::bounded_context::SHOWN))?;
        let read: BoundedContext = syn::parse2(context.text)?;
        if read.name != row.context {
            return Err(syn::Error::new(
                row.context.span(),
                format!(
                    "the context gathered for `{}` is `{}`: name the type of the context, as \
                     `bounded_context!` declares it",
                    row.context, read.name
                ),
            ));
        }
        if read.open.is_none() {
            return Err(syn::Error::new(
                row.context.span(),
                format!(
                    "`{}` writes no `open`, and a context of a `joins` opens what it opens to the \
                     contexts tied to it: write `open` last in the block that declares it, or \
                     `open: nothing,`",
                    row.context
                ),
            ));
        }
        contexts.push((context.path, read));
        match &row.tied {
            Tied::By(_) => {
                let tie = shown.next().ok_or_else(|| {
                    syn::Error::new(row.context.span(), crate::bounded_context::SHOWN)
                })?;
                let read: Tie = syn::parse2(tie.text)?;
                ties.push(Some((tie.path, read)));
            }
            Tied::Untied(_) | Tied::Last => ties.push(None),
        }
    }
    let last = joins.rows.len() - 1;
    let position = |context: &Ident| joins.rows.iter().position(|r| r.context == *context);
    // Each tie is of its row's context, and ties it only to contexts after it.
    for (at, row) in joins.rows.iter().enumerate() {
        let Tied::By(tie_name) = &row.tied else {
            continue;
        };
        let (_, tie) = ties[at].as_ref().expect("a tie for each row tied by one");
        if tie.left != row.context {
            return Err(syn::Error::new(
                tie_name.span(),
                format!(
                    "`{tie_name}` ties `{}`, and this row is `{}`: write the tie of `{}` here, \
                     and `{tie_name}` in the row of `{}`",
                    tie.left, row.context, row.context, tie.left
                ),
            ));
        }
        for to in &tie.to {
            match position(to) {
                Some(found) if found > at => {}
                Some(_) => {
                    return Err(syn::Error::new(
                        tie_name.span(),
                        format!(
                            "`{tie_name}` ties `{}` to `{to}`, which stands before it in `{name}`: \
                             a tie runs to contexts listed after its own, so ties run one way. \
                             Reorder `joins` so that `{to}` stands after `{}`; where `{to}` is \
                             tied to `{}` too, the two are tied both ways: order them one way, or \
                             merge them into one context",
                            row.context, row.context, row.context
                        ),
                    ));
                }
                None => {
                    return Err(syn::Error::new(
                        tie_name.span(),
                        format!(
                            "`{tie_name}` ties `{}` to `{to}`, which `{name}` does not join: add \
                             `{to}` after `{}`",
                            row.context, row.context
                        ),
                    ));
                }
            }
        }
    }
    // A context whose command states a fact by a tie is tied: never `untied`, and never last,
    // where nothing stands after it to tie it to.
    for (at, row) in joins.rows.iter().enumerate() {
        let context = &contexts[at].1;
        let Some(routed) = context.commands.iter().find(|c| c.tied.is_some()) else {
            continue;
        };
        match &row.tied {
            Tied::Untied(word) => {
                return Err(syn::Error::new(
                    word.span(),
                    format!(
                        "`{}` is `untied`, and its command `{}` says a tie states its fact \
                         (`facts: tied`): write `tied by <tie>`, the tie that states it",
                        row.context, routed.name
                    ),
                ));
            }
            Tied::Last => {
                return Err(syn::Error::new(
                    row.context.span(),
                    format!(
                        "`{}` stands last in `{name}`, and its command `{}` says a tie states its \
                         fact (`facts: tied`): the last context has nothing after it to be tied \
                         to, so its tie would hold nowhere. Move `{}` before the contexts its tie \
                         names, and write `{} tied by {}Tie` there",
                        row.context, routed.name, row.context, row.context, row.context
                    ),
                ));
            }
            Tied::By(_) => {}
        }
    }

    // The joined context, a pair inside the next, the last context alone.
    let frame = quote! { ::trustbelt_domain::both };
    let mut aliases = Vec::new();
    let alias = |at: usize| format_ident!("T{}", at + 1);
    for at in (0..joins.rows.len()).rev() {
        let row = &joins.rows[at];
        let this = alias(at);
        let context = &row.context;
        if at == last {
            aliases.push(quote! { pub type #this = #context; });
            continue;
        }
        let next = alias(at + 1);
        let tie = match &row.tied {
            Tied::By(tie_name) => {
                let (_, tie) = ties[at].as_ref().expect("a tie");
                let locators = tie.to.iter().map(|to| {
                    let found = position(to).expect("checked above");
                    locator(at, found, last)
                });
                quote! { #tie_name<#(#locators),*> }
            }
            Tied::Untied(_) | Tied::Last => quote! { #frame::Untied },
        };
        aliases.push(quote! { pub type #this = #frame::Both<#context, #next, #tie>; });
    }
    let docs = &joins.docs;
    let first = alias(0);

    // The working set: each context's over its port, joined the same way.
    let ports: Vec<Ident> = (0..joins.rows.len())
        .map(|at| format_ident!("R{}", at + 1))
        .collect();
    let working_of = |at: usize| {
        let (path, context) = &contexts[at];
        let working = Ident::new(
            &crate::names::working_of(&context.name).to_string(),
            Span::call_site(),
        );
        let r = &ports[at];
        quote! { #path::#working<#r> }
    };
    let mut working = working_of(last);
    let mut port = {
        let r = &ports[last];
        quote! { #r }
    };
    for at in (0..last).rev() {
        let row = &joins.rows[at];
        let tie = match &row.tied {
            Tied::By(tie_name) => {
                let (_, tie) = ties[at].as_ref().expect("a tie");
                let locators = tie.to.iter().map(|to| {
                    let found = position(to).expect("checked above");
                    locator(at, found, last)
                });
                quote! { #tie_name<#(#locators),*> }
            }
            Tied::Untied(_) | Tied::Last => quote! { #frame::Untied },
        };
        let this = working_of(at);
        working = quote! { ::trustbelt_domain::pair::BothWorking<#this, #working, #tie> };
        let r = &ports[at];
        port = quote! { ::trustbelt_domain::pair::BothPort<#r, #port> };
    }
    let working_name = crate::names::working_of(name);
    let port_name = crate::fields::joined(name.span(), &[name, &"Ports"]);
    // The ports in and out.
    let port_params = ports.iter().enumerate().map(|(at, r)| {
        let p = format_ident!("p{}", at + 1);
        quote! { #p: #r }
    });
    let mut built = {
        let p = format_ident!("p{}", last + 1);
        quote! { #p }
    };
    for at in (0..last).rev() {
        let p = format_ident!("p{}", at + 1);
        built = quote! { ::trustbelt_domain::pair::BothPort { left: #p, right: #built } };
    }
    let mut apart = Vec::new();
    {
        let mut at_path = quote! { port };
        for at in 0..joins.rows.len() {
            if at == last {
                apart.push(at_path.clone());
            } else {
                apart.push(quote! { #at_path.left });
                at_path = quote! { #at_path.right };
            }
        }
    }
    let ports_fn = format_ident!("{}_ports", snake(name));
    let apart_fn = format_ident!("{}_ports_apart", snake(name));
    let ports_doc = format!(
        " The ports of the contexts of `{name}`, in the order of `joins`, as the port of its working \
         set."
    );
    let apart_doc =
        format!(" The port of the working set of `{name}`, as the port of each context.");

    // An enum of each kind of thing, a variant for each context, with its conversion.
    let mut enums = Vec::new();
    for (kind, of, derive) in [
        (
            "External",
            "The external commands",
            quote! { #[derive(Clone, Copy, Debug, PartialEq, Eq)] },
        ),
        (
            "DomainEvent",
            "What happens",
            quote! { #[derive(Debug, PartialEq, Eq)] },
        ),
        (
            "Request",
            "The requests to the outside",
            quote! { #[derive(Clone, Copy, Debug, PartialEq, Eq)] },
        ),
        (
            "Rejection",
            "Why a command is rejected",
            quote! { #[derive(Clone, Copy, Debug, PartialEq, Eq)] },
        ),
        (
            "Actor",
            "Who acts",
            quote! { #[derive(Clone, Copy, Debug, PartialEq, Eq)] },
        ),
        (
            "Awaited",
            "What an actor waits for",
            quote! { #[derive(Clone, Copy, Debug, PartialEq, Eq)] },
        ),
    ] {
        let flat_name = match kind {
            "DomainEvent" => crate::fields::joined(name.span(), &[name, &"Event"]),
            "Awaited" => crate::fields::joined(name.span(), &[name, &"Waiting"]),
            _ => crate::fields::joined(name.span(), &[name, &kind]),
        };
        let kind_ident = Ident::new(kind, Span::call_site());
        let variants = joins.rows.iter().zip(&contexts).map(|(row, (path, _))| {
            let variant = &row.context;
            let doc = format!(" Of `{variant}`.");
            quote! { #[doc = #doc] #variant(#path::#kind_ident) }
        });
        // The joined context's type of this kind written out, the pairs' `Either` of each
        // context's own, as `Both` defines it: what a conversion names reads no impl of the
        // whole, so that Verus reads it without the proofs of every context and tie.
        let joined_ty = {
            let mut paths = contexts.iter().map(|(path, _)| path).rev();
            let last_path = paths.next().expect("a `joins` joins two contexts or more");
            let mut ty = quote! { #last_path::#kind_ident };
            for path in paths {
                ty = quote! { #frame::Either<#path::#kind_ident, #ty> };
            }
            ty
        };
        let wrapped = |at: usize, inner: TokenStream| -> TokenStream {
            let mut out = if at == last {
                inner
            } else {
                quote! { #frame::Either::Left(#inner) }
            };
            for _ in 0..at {
                out = quote! { #frame::Either::Right(#out) };
            }
            out
        };
        let the_one = Ident::new("one", Span::mixed_site());
        let spec_arms = joins.rows.iter().enumerate().map(|(at, row)| {
            let variant = &row.context;
            let into = wrapped(at, quote! { #the_one });
            quote! { #flat_name::#variant(#the_one) => #into }
        });
        let code_arms = joins.rows.iter().enumerate().map(|(at, row)| {
            let variant = &row.context;
            let into = wrapped(at, quote! { #the_one });
            quote! { #flat_name::#variant(#the_one) => #into }
        });
        let back_arms = joins.rows.iter().enumerate().map(|(at, row)| {
            let variant = &row.context;
            let from = wrapped(at, quote! { #the_one });
            quote! { #from => #flat_name::#variant(#the_one) }
        });
        let doc = format!(
            " {} of `{name}`, of one of its contexts: a variant for each, by its name, over the pairs \
             the frame joins them in.",
            of
        );
        // Each kind in a module of its own, which Verus proves beside the others.
        let kind_module = crate::apart::named(name, &kind.to_lowercase());
        let kind_doc = format!("The enum of `{name}` of this kind, and its conversions.");
        enums.push(crate::apart::whole(
            &kind_module,
            &kind_doc,
            quote! {
                #[doc = #doc]
                #derive
                pub enum #flat_name {
                    #(#variants),*
                }

                impl #flat_name {
                    /// The same, as the joined context holds it.
                    pub open spec fn joined(self) -> #joined_ty {
                        match self { #(#spec_arms,)* }
                    }

                    /// The same, as the joined context holds it.
                    pub fn into_joined(self) -> (joined: #joined_ty)
                        ensures
                            joined == self.joined(),
                    {
                        match self { #(#code_arms,)* }
                    }

                    /// What the joined context holds, as one of its contexts'.
                    pub fn from_joined(joined: #joined_ty) -> (flat: Self)
                        ensures
                            flat.joined() == joined,
                    {
                        match joined { #(#back_arms,)* }
                    }
                }
            },
        ));
    }

    let snaked = snake(name);
    let every_history = format_ident!("{snaked}_every_history_reaches_a_sound_context");
    let every_command = format_ident!("{snaked}_every_command_keeps_the_context_sound");
    let every_kind = format_ident!("{snaked}_every_kind_of_command_is_carried");
    let nested = Ident::new(&name.to_string(), Span::call_site());
    let nested_message = format!(
        "`{name}` joins contexts itself, and a `joins` of a joined context is not built: list the \
         contexts `{name}` joins in this `joins` instead, or merge two of them into one context"
    );
    let ctx = quote! { ::trustbelt_domain::context };
    let implies = crate::formula::implies();
    let traits = crate::names::spec_traits();
    let theorems = &joins.theorems;
    let theorem_modules: Vec<TokenStream> = vec![
        crate::apart::whole(
            &crate::apart::named(name, "every_history"),
            "A theorem the frame proves of every whole, for this one.",
            quote! {
            /// Every history of commands of the joined context reaches a sound context: every
            /// invariant of every context, and every invariant across, kept.
            pub proof fn #every_history(history: ::vstd::prelude::Seq<<#name as #ctx::BoundedContext>::External>)
                ensures
                    #ctx::reached::<#name>(history) matches Some(context) #implies #ctx::BoundedContext::sound(&context),
            {
                #ctx::lemma_reached_is_sound::<#name>(history);
            }

            },
        ),
        crate::apart::whole(
            &crate::apart::named(name, "every_command"),
            "A theorem the frame proves of every whole, for this one.",
            quote! {
            /// No command of the joined context breaks an invariant, once its chain is carried
            /// out in every context it reaches, and nothing after its own step turns it away.
            pub proof fn #every_command(context: #name, routed: <#name as #ctx::BoundedContext>::External)
                requires
                    #ctx::BoundedContext::sound(&context),
                    #ctx::BoundedContext::truthful(&context, &routed),
                ensures
                    #ctx::carried(context, #ctx::Routed::External(routed)) matches Ok(done)
                        #implies #ctx::BoundedContext::sound(&done.context),
                    #ctx::BoundedContext::step(context, #ctx::Routed::External(routed)) is Ok
                        #implies #ctx::carried(context, #ctx::Routed::External(routed)) is Ok,
            {
                #ctx::Sound::command_keeps_sound(context, routed);
            }

            },
        ),
        crate::apart::whole(
            &crate::apart::named(name, "every_kind"),
            "A theorem the frame proves of every whole, for this one.",
            quote! {
            /// Every kind of command of the joined context is carried out somewhere it reaches.
            pub proof fn #every_kind(kind: <#name as #ctx::BoundedContext>::ExternalKind)
                ensures
                    #ctx::reached::<#name>(<#name as #ctx::Sound>::carried_example(kind).0) matches Some(context)
                        && #ctx::BoundedContext::truthful(&context, &<#name as #ctx::Sound>::carried_example(kind).2)
                        && (#ctx::carried(context, #ctx::Routed::External(<#name as #ctx::Sound>::carried_example(kind).2)) matches Ok(done)
                            && done.happened.len() > 0),
            {
                <#name as #ctx::Sound>::example_is_carried(kind);
            }
            },
        ),
    ];
    let theorem_modules = quote! { #(#theorem_modules)* };
    Ok(quote! {
        ::vstd::prelude::verus! {
            #traits

            #(#aliases)*

            #(#docs)*
            pub type #name = #first;

            #[doc = " The working set of the joined context: each context's over its port, tied as the context is."]
            pub type #working_name<#(#ports),*> = #working;

            #[doc = " The port of the working set of the joined context: each context's, in the order of `joins`."]
            pub type #port_name<#(#ports),*> = #port;

            #[doc = #ports_doc]
            pub fn #ports_fn<#(#ports),*>(#(#port_params),*) -> #port_name<#(#ports),*> {
                #built
            }

            #[doc = #apart_doc]
            pub fn #apart_fn<#(#ports),*>(port: #port_name<#(#ports),*>) -> (#(#ports,)*) {
                (#(#apart,)*)
            }

            #(#enums)*

            #theorem_modules
        }

        // Each theorem about the whole is a `proof fn` of this crate, named at the author's word.
        #(
            #[cfg(verus_only)]
            use self::#theorems as _;
        )*

        #[doc(hidden)]
        #[macro_export]
        macro_rules! #nested {
            ($($gathered:tt)*) => {
                ::core::compile_error!(#nested_message);
            };
        }
    })
}
