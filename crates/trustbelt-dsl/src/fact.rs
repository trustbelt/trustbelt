//! A fact an external command carries about other aggregates, written once and written out as
//! `truthful` (a formula about the context), as `checks` (code over the unit of work's tables), and
//! as the reading of each field `from facts` it says what it equals (`work::ReadsFacts`), which
//! only a fact that determines its fields has.
//!
//! A fact is a condition over the command's key and the command, in which a table is read in one
//! of three ways, nothing else:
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
//! // For each element of a list the command carries, one aggregate by its key, with the frame's
//! // `all` or `any` of the list:
//! (command.fit == Fit::Yes) == command.lines.all(|line: Line| match accounts.get(line.account) {
//!     Some(Open(account)) => account.debit.can_add(line.amount),
//!     Some(NotOpened) | None => false,
//! })
//! ```
//!
//! A walk of a whole table, and a walk of a list that reads a table inside, is a question of the
//! context's port: a named method a store answers as it can, whose one `ensures` is the walk as
//! written over what the store shows. Inside the closure of a list, a table is read by its key
//! alone: no walk of a whole table, and no walk of another list that reads one.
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
/// `None` for an aggregate alone; and the names the context's port reads it by: `read`, the named
/// method that reads one aggregate by its key (`member`) or the aggregate alone (`book`), and
/// `singular`, what a question over the whole table is named after (`join_any_member`).
pub struct Readable<'a> {
    pub name: &'a Ident,
    pub aggregate: &'a Ident,
    pub key: Option<&'a syn::Type>,
    pub read: Ident,
    pub singular: String,
    /// Where the table is another context's, read by a fact of a tie: how the tie reads it.
    pub across: Option<&'a Across>,
}

/// How a fact of a tie reads a table of another context: as a formula, in the context found in
/// what stands after the tie's own (`part`, `F1::part(right)`); as code, by a question asked of
/// that context's working set through the locator (`ask`, `F1`) on the working set of what stands
/// after (`right`): `question` for one aggregate by its key, and each question the context opens.
pub struct Across {
    pub part: TokenStream,
    pub ask: TokenStream,
    pub right: TokenStream,
    pub question: TokenStream,
    pub opened: Vec<OpenedQuestion>,
}

/// A question another context opens, as a tie's fact asks it: its helper formula, the tables it
/// reads, the names of the values it takes, and the question's type.
#[derive(Clone)]
pub struct OpenedQuestion {
    pub formula: Ident,
    pub tables: Vec<Ident>,
    pub values: Vec<Ident>,
    pub question: TokenStream,
}

/// The table and the question a call names, where it calls a question another context opens.
fn opened_call<'a>(
    call: &syn::ExprCall,
    tables: &'a [Readable<'a>],
) -> Option<(&'a Readable<'a>, &'a OpenedQuestion)> {
    let Expr::Path(func) = call.func.as_ref() else {
        return None;
    };
    let name = func.path.get_ident()?;
    tables.iter().find_map(|table| {
        let asked = table.across?.opened.iter().find(|q| q.formula == *name)?;
        Some((table, asked))
    })
}

/// A question another context opens, as `how` writes it: its formula over the context found, or
/// asked of its working set; the tables it reads come first among the arguments, the values
/// after.
fn opened_written(
    call: &syn::ExprCall,
    table: &Readable<'_>,
    asked: &OpenedQuestion,
    tables: &[Readable<'_>],
    how: How<'_>,
) -> syn::Result<TokenStream> {
    let across = table
        .across
        .expect("an opened question is of another context");
    let arguments: Vec<&Expr> = call.args.iter().collect();
    if arguments.len() != asked.tables.len() + asked.values.len() {
        return Err(syn::Error::new_spanned(
            call,
            format!(
                "`{}` takes {} and then {}, as its context opens it",
                asked.formula,
                asked
                    .tables
                    .iter()
                    .map(|t| format!("`{t}`"))
                    .collect::<Vec<_>>()
                    .join(", "),
                asked
                    .values
                    .iter()
                    .map(|v| format!("`{v}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    }
    for (argument, table) in arguments.iter().zip(&asked.tables) {
        let named = matches!(argument, Expr::Path(path) if path.path.is_ident(table));
        if !named {
            return Err(syn::Error::new_spanned(
                argument,
                format!(
                    "`{}` reads `{table}` here, by its name, as its context opens it",
                    asked.formula
                ),
            ));
        }
    }
    let values = arguments[asked.tables.len()..]
        .iter()
        .map(|value| written_in(value, tables, how))
        .collect::<syn::Result<Vec<_>>>()?;
    let formula = &asked.formula;
    match how {
        How::Formula(_) => {
            let part = &across.part;
            let read = asked.tables.iter().map(|t| quote! { (#part).#t });
            Ok(quote_spanned! {formula.span()=> #formula(#(#read,)* #(#values),*) })
        }
        How::Port(_, _) => {
            let (ask, right, question) = (&across.ask, &across.right, &asked.question);
            let fields = asked
                .values
                .iter()
                .zip(&values)
                .map(|(f, v)| quote! { #f: #v });
            Ok(quote_spanned! {formula.span()=>
                #ask::ask(#right, #question { #(#fields),* })
            })
        }
        How::Held | How::HeldCode | How::Local(_) => Err(syn::Error::new_spanned(
            call,
            "a question another context opens is asked by a fact of a tie alone",
        )),
    }
}

pub(crate) const FORMS: &str = "a fact reads a table in one of three ways: one aggregate by its key, \
                     `match members.get(command.member) { Some(Joined) => true, Some(NotJoined) | None => false }`; \
                     every aggregate, `members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false })`; \
                     or, for each element of a list the command carries, one aggregate by its key, \
                     `command.lines.all(|line: Line| match accounts.get(line.account) { Some(Open(account)) => account.debit.can_add(line.amount), Some(NotOpened) | None => false })`; \
                     an aggregate alone is read by its name, `book.cash.debit.can_add(command.amount)`";

/// The walk of a list a fact makes, as an author writes one, for the messages.
pub(crate) const LIST_WALK: &str = "command.lines.all(|line: Line| match accounts.get(line.account) { Some(Open(account)) => account.debit.can_add(line.amount), Some(NotOpened) | None => false })";

/// A question a fact asks of a whole table (`members.any(..)`), or of a table for each element of a
/// list the command carries (`command.lines.all(|line: Line| match accounts.get(line.account) {
/// .. })`), which the store answers through a named method of the context's port, the best its
/// database has: the method's name, its parameters (the command's key and the command, each where
/// the question reads it), the formula its `ensures` holds the answer to, and its body in the port
/// that holds the context in memory, which walks every aggregate, or the list and a read by key
/// for each element.
pub struct Question {
    /// The walk in the author's text, which the code through the port replaces by the call.
    call: *const (),
    pub name: Ident,
    pub doc: String,
    pub parameters: TokenStream,
    pub arguments: TokenStream,
    /// What `found`, the answer, equals: the walk's formula over what the store shows, inside
    /// each read by key the walk stands in, which the question re-reads by the same key.
    pub ensures: TokenStream,
    /// The body of the method in the port that holds the context in memory.
    pub held: TokenStream,
}

impl Question {
    /// A question a context opens to the contexts tied to it, which no fact of its own asks: a
    /// method of its port, with what it takes, its `ensures` and its body in the port that holds
    /// the context in memory.
    pub(crate) fn opened(
        name: Ident,
        doc: String,
        parameters: TokenStream,
        arguments: TokenStream,
        ensures: TokenStream,
        held: TokenStream,
    ) -> Question {
        Question {
            call: std::ptr::null(),
            name,
            doc,
            parameters,
            arguments,
            ensures,
            held,
        }
    }
}

/// The answer of a question, as its signature and its `ensures` name it.
pub fn answer() -> Ident {
    Ident::new("found", proc_macro2::Span::mixed_site())
}

/// How the fact is written: as a formula over a context, as a formula or code over the tables of
/// the port that holds the context in memory, or as code through the context's port.
#[derive(Clone, Copy)]
enum How<'q> {
    /// A formula over a context: each table and each aggregate alone read as `<at>.<name>`.
    Formula(&'q TokenStream),
    /// A formula over tables held in memory, `self.<name>@`, and each aggregate alone as
    /// `self.<name>`: what the code over them proves each walk against.
    Held,
    /// Code over tables held in memory, `self.<name>`, a `Table`: the port that holds the context
    /// in memory.
    HeldCode,
    /// Code through the context's port: `self.port.<read>(..)` for a read by key, each question
    /// by its name, and each aggregate alone as the local its function read first.
    Port(&'q [Question], &'q std::cell::RefCell<Vec<Ident>>),
    /// Inside the closure of a walk of a list, in the port that holds the context in memory: each
    /// table and each aggregate alone read through a local of the block's own of its name, which
    /// the closure captures (`accounts`, `&self.accounts`), as a formula (`accounts@`) or as code
    /// (`accounts.get(..)`), since a closure does not hold the port itself.
    Local(Mode),
}

impl How<'_> {
    fn mode(self) -> Mode {
        match self {
            How::Formula(_) | How::Held => Mode::Formula,
            How::HeldCode | How::Port(_, _) => Mode::Code,
            How::Local(mode) => mode,
        }
    }
}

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

/// The local of the block's own through which the closure of a walk of a list reads a table or an
/// aggregate alone, in the port that holds the context in memory: of the same name, at the site
/// of the macro, where the author's text cannot name it.
fn local(name: &Ident) -> Ident {
    Ident::new(&name.to_string(), proc_macro2::Span::mixed_site())
}

/// The first table of keys a text names, if it names one.
fn names_a_table<'a>(tokens: &TokenStream, tables: &'a [Readable<'a>]) -> Option<&'a Readable<'a>> {
    tables
        .iter()
        .find(|t| t.key.is_some() && uses(tokens, t.name))
}

/// The example of a question written by hand, for the messages.
pub(crate) const BY_HAND: &str = "(command.fit == Fit::Yes) == spec_fits(accounts, command), with `spec fn spec_fits(accounts: Map<AccountId, Account>, command: Write) -> bool` and its code `fn fits(accounts: &Table<AccountId, Account>, command: Write) -> (out: bool) ensures out == spec_fits(accounts@, command)` written by hand in `verus!`";

/// A question written by hand: a call of a helper formula, `spec_fits(accounts, command)`, that
/// names a table of keys among its arguments. Its name without `spec_`, its code's name, and its
/// arguments; or why it is not one.
fn by_hand<'e>(
    call: &'e syn::ExprCall,
    tables: &[Readable<'_>],
) -> Option<syn::Result<(Ident, &'e syn::punctuated::Punctuated<Expr, syn::Token![,]>)>> {
    let Expr::Path(func) = call.func.as_ref() else {
        return None;
    };
    let formula = func.path.get_ident()?;
    let tokens = call.args.to_token_stream();
    names_a_table(&tokens, tables)?;
    let Some(code) = formula
        .to_string()
        .strip_prefix("spec_")
        .map(str::to_string)
    else {
        return Some(Err(syn::Error::new(
            formula.span(),
            format!(
                "a fact that reads a table through a formula written by hand calls a `spec fn` \
                 whose name begins with `spec_`, beside its code of the same name without it, \
                 as in `{BY_HAND}`"
            ),
        )));
    };
    Some(Ok((Ident::new(&code, formula.span()), &call.args)))
}

/// Refuses an argument of a question written by hand that is not a table, an aggregate alone,
/// `command` or the command's key, each by its name.
fn by_hand_arguments(
    arguments: &syn::punctuated::Punctuated<Expr, syn::Token![,]>,
    tables: &[Readable<'_>],
    key: Option<&Ident>,
) -> syn::Result<()> {
    for argument in arguments {
        let named = match argument {
            Expr::Path(path) => path.path.get_ident(),
            _ => None,
        };
        let fits = named.is_some_and(|name| {
            name == "command" || key == Some(name) || tables.iter().any(|t| t.name == name)
        });
        if !fits {
            return Err(syn::Error::new_spanned(
                argument,
                format!(
                    "a formula written by hand that a fact asks of the store takes each table it \
                     reads, each aggregate alone, `command` and the command's key, each by its \
                     name, and nothing else, so that the store answers it from what it shows: \
                     read anything else inside the formula, as in `{BY_HAND}`"
                ),
            ));
        }
    }
    Ok(())
}

/// The arguments of a question written by hand, each as `how` reads it: a table and an aggregate
/// alone from the context (`self.accounts`), held in memory as its formula (`self.accounts@`) or
/// for its code (`&self.accounts`, `self.book`), and `command` and the key as they are.
fn by_hand_read(
    arguments: &syn::punctuated::Punctuated<Expr, syn::Token![,]>,
    tables: &[Readable<'_>],
    how: How<'_>,
) -> Vec<TokenStream> {
    arguments
        .iter()
        .map(|argument| {
            let table = match argument {
                Expr::Path(path) => path
                    .path
                    .get_ident()
                    .and_then(|name| tables.iter().find(|t| t.name == name)),
                _ => None,
            };
            match (table, how) {
                (Some(table), How::Formula(at)) => {
                    let name = table.name;
                    quote_spanned! {name.span()=> #at.#name }
                }
                (Some(table), How::Held) => {
                    let name = table.name;
                    match table.key {
                        Some(_) => quote_spanned! {name.span()=> self.#name@ },
                        None => quote_spanned! {name.span()=> self.#name },
                    }
                }
                (Some(table), _) => {
                    let name = table.name;
                    match table.key {
                        Some(_) => quote_spanned! {name.span()=> &self.#name },
                        None => quote_spanned! {name.span()=> self.#name },
                    }
                }
                (None, _) => argument.to_token_stream(),
            }
        })
        .collect()
}

/// Whether a call is a walk of a list that reads a table: `all` or `any` of one argument that
/// names a table of keys, on anything but a table. What it walks is held to a list the command
/// carries by `list_walked`.
fn reads_for_each(call: &syn::ExprMethodCall, tables: &[Readable<'_>]) -> bool {
    (call.method == "all" || call.method == "any")
        && call.args.len() == 1
        && table_named(&call.receiver, tables).is_none()
        && names_a_table(&call.args[0].to_token_stream(), tables).is_some()
}

/// The closure of a walk of a list in a fact, its element and its type, and the field of the
/// command it walks: the walk is of a list the command carries, `command.lines`, and its closure
/// binds one element, its type written.
fn list_walked(
    call: &syn::ExprMethodCall,
) -> syn::Result<(&Ident, &syn::PatIdent, &syn::Type, &Expr)> {
    let method = &call.method;
    let Some(field) = command_field(&call.receiver) else {
        return Err(syn::Error::new_spanned(
            &call.receiver,
            format!(
                "a fact reads a table for each element of a list the command carries,                  `command.<field>.{method}(..)`, and this walks something else: a list held by                  an aggregate, or a list made in the fact, is read by no question of the store;                  walk a field of the command, as in `{LIST_WALK}`"
            ),
        ));
    };
    let message = || {
        syn::Error::new_spanned(
            &call.args[0],
            format!(
                "`command.{field}.{method}` takes the condition on one element as `|line: Line|                  ..`, one name with the type of the list's elements written, as in `{LIST_WALK}`"
            ),
        )
    };
    let Expr::Closure(closure) = &call.args[0] else {
        return Err(message());
    };
    match closure.inputs.iter().collect::<Vec<_>>().as_slice() {
        [Pat::Type(typed)] => match typed.pat.as_ref() {
            Pat::Ident(bound) if bound.subpat.is_none() && bound.by_ref.is_none() => {
                Ok((field, bound, typed.ty.as_ref(), closure.body.as_ref()))
            }
            _ => Err(message()),
        },
        _ => Err(message()),
    }
}

/// Where a walk stands inside another that it may not: inside the closure of a walk of a list, a
/// table is read by its key alone, and inside the closure of a walk of a whole table, no list
/// reads a table. The walk found, with what to write instead.
fn walk_inside(body: &Expr, tables: &[Readable<'_>], in_list: bool) -> Option<syn::Error> {
    let inner = |expr: &Expr| walk_inside(expr, tables, in_list);
    match body {
        Expr::MethodCall(call) => {
            if in_list
                && let Some(table) = table_named(&call.receiver, tables)
                && call.method == "any"
            {
                return Some(syn::Error::new(
                    call.method.span(),
                    format!(
                        "inside the closure of a list, a fact reads a table by its key alone, \
                         `match {}.get(..) {{ .. }}`, and walks no whole table: a walk of `{}` \
                         for each element is no question a store answers in one query; write it \
                         outside the list, as in `{LIST_WALK}`",
                        table.name, table.name
                    ),
                ));
            }
            if reads_for_each(call, tables) {
                let message = if in_list {
                    format!(
                        "inside the closure of a list, a fact walks no other list that reads a \
                         table: one walk of a list the command carries, reading a table by key \
                         for each element, as in `{LIST_WALK}`"
                    )
                } else {
                    format!(
                        "inside the closure of a walk of a whole table, a fact walks no list \
                         that reads a table: a walk of a list the command carries stands \
                         outside, as in `{LIST_WALK}`"
                    )
                };
                return Some(syn::Error::new(call.method.span(), message));
            }
            inner(&call.receiver).or_else(|| call.args.iter().find_map(inner))
        }
        Expr::Unary(unary) => inner(&unary.expr),
        Expr::Binary(binary) => inner(&binary.left).or_else(|| inner(&binary.right)),
        Expr::Paren(paren) => inner(&paren.expr),
        Expr::Group(group) => inner(&group.expr),
        Expr::Field(field) => inner(&field.base),
        Expr::Closure(closure) => inner(&closure.body),
        Expr::Call(call) => {
            if by_hand(call, tables).is_some() {
                return Some(syn::Error::new_spanned(
                    &call.func,
                    format!(
                        "a formula written by hand that reads a table is a question of its own, \
                         asked of the store once, and stands inside no walk: call it outside, \
                         and walk inside it what it needs, as in `{BY_HAND}`"
                    ),
                ));
            }
            call.args.iter().find_map(inner)
        }
        Expr::Match(matched) => {
            inner(&matched.expr).or_else(|| matched.arms.iter().find_map(|arm| inner(&arm.body)))
        }
        Expr::If(branch) => inner(&branch.cond)
            .or_else(|| {
                branch.then_branch.stmts.iter().find_map(|stmt| match stmt {
                    syn::Stmt::Expr(expr, _) => inner(expr),
                    _ => None,
                })
            })
            .or_else(|| branch.else_branch.as_ref().and_then(|(_, e)| inner(e))),
        Expr::Block(block) => block.block.stmts.iter().find_map(|stmt| match stmt {
            syn::Stmt::Expr(expr, _) => inner(expr),
            _ => None,
        }),
        _ => None,
    }
}

/// `command.lines.all(|line: Line| ..)` or `.any(..)`, where the closure reads a table by key: as
/// a formula over a context (`spec_all`), or, in the port that holds the context in memory, as the
/// code that walks the list with the frame's `all` or `any`, each element's condition read
/// through the locals the closure captures, and proved against its formula.
fn over_list(
    call: &syn::ExprMethodCall,
    tables: &[Readable<'_>],
    how: How<'_>,
) -> syn::Result<TokenStream> {
    let (field, bound, ty, body) = list_walked(call)?;
    if let Some(inside) = walk_inside(body, tables, true) {
        return Err(inside);
    }
    let receiver = quote_spanned! {field.span()=> command.#field };
    let method = &call.method;
    let element = &bound.ident;
    match how {
        How::Formula(_) | How::Held | How::Local(Mode::Formula) => {
            let formula = written_in(body, tables, how)?;
            let spec = Ident::new(&format!("spec_{method}"), method.span());
            Ok(quote_spanned! {method.span()=>
                (#receiver.#spec(|#element: #ty| #formula))
            })
        }
        How::HeldCode => {
            let formula = written_in(body, tables, How::Local(Mode::Formula))?;
            let code = written_in(body, tables, How::Local(Mode::Code))?;
            // The closure captures each table and each aggregate alone it reads, through a local.
            let read = body.to_token_stream();
            let captured = tables.iter().filter(|t| uses(&read, t.name)).map(|t| {
                let (name, own) = (t.name, local(t.name));
                match t.key {
                    Some(_) => quote! { let #own = &self.#name; },
                    None => quote! { let #own = self.#name; },
                }
            });
            let found = Ident::new("found", proc_macro2::Span::mixed_site());
            Ok(quote_spanned! {method.span()=>
                {
                    #(#captured)*
                    #receiver.#method(
                        |#element: #ty| -> (#found: bool)
                            ensures #found == (#formula),
                        { #code },
                        Ghost(|#element: #ty| #formula),
                    )
                }
            })
        }
        How::Local(Mode::Code) | How::Port(_, _) => {
            unreachable!(
                "a walk of a list is written through the port as its question, and inside no closure"
            )
        }
    }
}

/// The text with each aggregate alone it names by its name read as `how` reads it: from the
/// context (`self.book`, `old(self).shows().book`), or, through the port, as the local its
/// function read first (`book`), which it records. A name after a `.` is a field, and stays.
fn alone_read(tokens: &TokenStream, tables: &[Readable<'_>], how: How<'_>) -> TokenStream {
    use proc_macro2::TokenTree;
    let mut out: Vec<TokenTree> = Vec::new();
    for tree in tokens.clone() {
        let after_dot = matches!(out.last(), Some(TokenTree::Punct(p)) if p.as_char() == '.');
        match tree {
            TokenTree::Ident(word)
                if !after_dot && tables.iter().any(|t| t.key.is_none() && *t.name == word) =>
            {
                match how {
                    How::Formula(at) => out.extend(quote_spanned! {word.span()=> #at.#word }),
                    How::Held | How::HeldCode => {
                        out.extend(quote_spanned! {word.span()=> self.#word });
                    }
                    How::Local(_) => out.push(TokenTree::Ident(local(&word))),
                    How::Port(_, read) => {
                        if !read.borrow().contains(&word) {
                            read.borrow_mut().push(word.clone());
                        }
                        out.push(TokenTree::Ident(word));
                    }
                }
            }
            TokenTree::Group(group) => {
                let mut inner = proc_macro2::Group::new(
                    group.delimiter(),
                    alone_read(&group.stream(), tables, how),
                );
                inner.set_span(group.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other),
        }
    }
    out.into_iter().collect()
}

/// The fact as a formula about the context (`self`, a context) or as code over tables held in
/// memory (`self`, the port that holds the context in memory).
pub fn written(expr: &Expr, tables: &[Readable<'_>], mode: Mode) -> syn::Result<TokenStream> {
    let context = quote! { self };
    match mode {
        Mode::Formula => written_in(expr, tables, How::Formula(&context)),
        Mode::Code => written_in(expr, tables, How::HeldCode),
    }
}

/// The fact as code through the context's port, asking `questions` (`questions` gives them), and
/// the aggregates alone the code reads, each to be read through the port first, into a local of
/// its name.
pub fn through_port(
    expr: &Expr,
    tables: &[Readable<'_>],
    questions: &[Question],
) -> syn::Result<(TokenStream, Vec<Ident>)> {
    let read = std::cell::RefCell::new(Vec::new());
    let code = written_in(expr, tables, How::Port(questions, &read))?;
    Ok((code, read.into_inner()))
}

/// What one equality of a fact says of a field of its command: what it equals, `command.f ==
/// <value>`, or when it is one case, `(command.f == Case) == <condition>`, which on a choice of two
/// says the other where the condition is false.
enum Said<'e> {
    Value {
        field: &'e Ident,
        value: &'e Expr,
    },
    Case {
        field: &'e Ident,
        case: &'e Expr,
        condition: &'e Expr,
    },
}

impl Said<'_> {
    fn field(&self) -> &Ident {
        match self {
            Said::Value { field, .. } | Said::Case { field, .. } => field,
        }
    }
}

/// `expr` without the parentheses around it, and a block of one expression as that expression.
fn bare(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(paren) => expr = &paren.expr,
            Expr::Group(group) => expr = &group.expr,
            Expr::Block(braced) => match braced.block.stmts.as_slice() {
                [syn::Stmt::Expr(tail, None)] => expr = tail,
                _ => return expr,
            },
            _ => return expr,
        }
    }
}

/// The field of the command `expr` is, `command.f` alone.
fn command_field(expr: &Expr) -> Option<&Ident> {
    let Expr::Field(field) = bare(expr) else {
        return None;
    };
    let Expr::Path(base) = bare(&field.base) else {
        return None;
    };
    match &field.member {
        syn::Member::Named(name) if base.path.is_ident("command") => Some(name),
        _ => None,
    }
}

/// What an equality says of a field of the command, where its left side is that field or that
/// field compared with a case.
fn said(binary: &syn::ExprBinary) -> Option<Said<'_>> {
    if !matches!(binary.op, syn::BinOp::Eq(_)) {
        return None;
    }
    if let Some(field) = command_field(&binary.left) {
        return Some(Said::Value {
            field,
            value: &binary.right,
        });
    }
    match bare(&binary.left) {
        Expr::Binary(compared) if matches!(compared.op, syn::BinOp::Eq(_)) => {
            command_field(&compared.left).map(|field| Said::Case {
                field,
                case: &compared.right,
                condition: &binary.right,
            })
        }
        _ => None,
    }
}

/// The `match` of a fact on what a table holds under a key: its table and its key.
fn read_by_key<'a, 'e>(
    matched: &'e syn::ExprMatch,
    tables: &'a [Readable<'a>],
) -> Option<(&'a Readable<'a>, &'e Expr)> {
    match matched.expr.as_ref() {
        Expr::MethodCall(call) => table_named(&call.receiver, tables)
            .filter(|_| call.method == "get" && call.args.len() == 1)
            .map(|table| (table, &call.args[0])),
        _ => None,
    }
}

/// The forms of a fact the unit of work reads, for the messages.
pub(crate) const READ_FORMS: &str = "an equality that says what the field equals, `command.f == \
     <value>` or, on a choice of two, `(command.f == Case) == <condition>`, alone or under `&&`, \
     parentheses, an arm of a `match` or a branch of `if`, as in `(command.card_use == \
     CardUse::Taken) == members.any(..)`";

/// Where a pattern starts.
fn first_pattern(pat: &Pat) -> proc_macro2::Span {
    pat.to_token_stream()
        .into_iter()
        .next()
        .map_or_else(proc_macro2::Span::call_site, |t| t.span())
}

/// The fields `command.f` that each way through a fact says what they equal, in the order said;
/// or where it says nothing of one of them, says one twice, or says something the unit of work
/// cannot read. A fact determines its fields only where every way through it, under `&&`, each arm
/// of a `match` and each branch of an `if`, says what each equals, once: so that the unit of work
/// reads one value of each, which makes the fact true. `true` as an arm says nothing, and leaves
/// every field free in the states of the arm.
pub(crate) fn determined(expr: &Expr) -> Result<Vec<Ident>, (proc_macro2::Span, String)> {
    let first_span = |expr: &Expr| {
        expr.to_token_stream()
            .into_iter()
            .next()
            .map_or_else(proc_macro2::Span::call_site, |t| t.span())
    };
    let fields = |names: &[Ident]| {
        let shown: Vec<String> = names.iter().map(|f| format!("`command.{f}`")).collect();
        match shown.as_slice() {
            [] => "the fields `from facts`".to_string(),
            [one] => one.clone(),
            [init @ .., last] => format!("{} and {last}", init.join(", ")),
        }
    };
    // Each way through the fact: the fields every arm or branch says, and none says more.
    // Each arm or branch with where it starts.
    let ways = |bodies: Vec<(proc_macro2::Span, &Expr)>| -> Result<Vec<Ident>, (proc_macro2::Span, String)> {
        let mut each = Vec::new();
        for (_, body) in &bodies {
            each.push(determined(body));
        }
        let mut all: Vec<Ident> = Vec::new();
        for said in each.iter().flatten() {
            for field in said {
                if !all.contains(field) {
                    all.push(field.clone());
                }
            }
        }
        // An arm that says nothing, or what the unit of work cannot read, first; then an arm
        // that leaves out a field another says.
        for ((_, body), said) in bodies.iter().zip(&each) {
            if let Err(found) = said {
                    let silent = matches!(bare(body), Expr::Lit(syn::ExprLit { lit: syn::Lit::Bool(holds), .. }) if holds.value);
                    if silent {
                        return Err((
                            first_span(body),
                            format!(
                                "`true` here says nothing of {}, which the unit of work reads from \
                                 the context: on every way through the fact, in each arm of a \
                                 `match`, it says what each field `from facts` equals, so that one \
                                 value of each is true and is read; where the command is rejected \
                                 in these states whatever the field holds, say still what it \
                                 equals there, with the `match` on the side of the value, as in \
                                 `(command.open_loans == OpenLoans::HasOne) == match \
                                 applications.get(id) {{ Some(Offered(application)) => \
                                 loans.any(..), Some(NotApplied) | None => false }}`",
                                fields(&all)
                            ),
                        ));
                    }
                    return Err(found.clone());
            }
        }
        for ((starts, _), said) in bodies.iter().zip(&each) {
            if let Ok(said) = said {
                    let missing: Vec<Ident> =
                        all.iter().filter(|f| !said.contains(f)).cloned().collect();
                    if !missing.is_empty() {
                        return Err((
                            *starts,
                            format!(
                                "this arm says nothing of {}, which the fact says in another: on \
                                 every way through the fact, in each arm of a `match` and each \
                                 branch of an `if`, it says what each field `from facts` equals, \
                                 so that one value of each is true and the unit of work reads it; \
                                 say what it equals here too, or with the `match` on the side of \
                                 the value, as in `(command.room == BookRoom::HasRoom) == match \
                                 applications.get(id) {{ Some(Offered(application)) => \
                                 book.cash.credit.can_add(application.terms.principal), \
                                 Some(NotApplied) | None => true }}`",
                                fields(&missing)
                            ),
                        ));
                    }
            }
        }
        Ok(all)
    };
    match bare(expr) {
        Expr::Binary(binary) if matches!(binary.op, syn::BinOp::And(_)) => {
            let mut left = determined(&binary.left)?;
            for field in determined(&binary.right)? {
                if left.contains(&field) {
                    return Err((
                        field.span(),
                        format!(
                            "the fact says what `command.{field}` equals twice on one way through \
                             it: where the two say different values none is true, and the unit \
                             of work cannot read one; say it once, {READ_FORMS}"
                        ),
                    ));
                }
                left.push(field);
            }
            Ok(left)
        }
        Expr::Binary(binary) if let Some(said) = said(binary) => Ok(vec![said.field().clone()]),
        Expr::Match(matched) => ways(
            matched
                .arms
                .iter()
                .map(|arm| (first_pattern(&arm.pat), arm.body.as_ref()))
                .collect(),
        ),
        Expr::If(branch) => {
            let then = Expr::Block(syn::ExprBlock {
                attrs: Vec::new(),
                label: None,
                block: branch.then_branch.clone(),
            });
            match &branch.else_branch {
                Some((_, otherwise)) => ways(vec![
                    (first_span(&then), &then),
                    (first_span(otherwise), otherwise.as_ref()),
                ]),
                None => Err((
                    first_span(expr),
                    format!("an `if` in a fact has an `else`: {READ_FORMS}"),
                )),
            }
        }
        other => Err((
            first_span(other),
            format!(
                "the unit of work reads each field `from facts` from what the fact says it \
                 equals, and this part says no field: {READ_FORMS}"
            ),
        )),
    }
}

/// Each field a fact says is one case where a condition holds, `(command.f == Case) ==
/// <condition>`, with the case, on every way through it: what the unit of work reads as the other
/// variant where the condition is false, which a choice of two alone has.
pub(crate) fn cases<'e>(expr: &'e Expr) -> Vec<(&'e Ident, &'e Expr)> {
    let mut out = Vec::new();
    let mut each = |expr: &'e Expr| out.extend(cases(expr));
    match bare(expr) {
        Expr::Binary(binary) if matches!(binary.op, syn::BinOp::And(_)) => {
            each(&binary.left);
            each(&binary.right);
        }
        Expr::Binary(binary) => {
            if let Some(Said::Case { field, case, .. }) = said(binary) {
                return vec![(field, case)];
            }
        }
        Expr::Match(matched) => {
            for arm in &matched.arms {
                each(&arm.body);
            }
        }
        Expr::If(branch) => {
            if let [syn::Stmt::Expr(tail, None)] = branch.then_branch.stmts.as_slice() {
                each(tail);
            }
            if let Some((_, otherwise)) = &branch.else_branch {
                each(otherwise);
            }
        }
        _ => {}
    }
    out
}

/// The reading of a fact through the context's port: code that sets each field of `reading`, the
/// command as it came, to what the fact says it equals, asking each question the fact asks of a
/// whole table by its name (`questions` gives them), with the aggregates alone it reads, each to
/// be read through the port first, into a local of its name. The fact is one `determined` holds.
pub fn reading(
    expr: &Expr,
    tables: &[Readable<'_>],
    questions: &[Question],
    reading: &Ident,
) -> syn::Result<(TokenStream, Vec<Ident>)> {
    let read = std::cell::RefCell::new(Vec::new());
    let code = read_in(expr, tables, How::Port(questions, &read), reading)?;
    Ok((code, read.into_inner()))
}

/// The code that reads the fields one part of a fact says.
fn read_in(
    expr: &Expr,
    tables: &[Readable<'_>],
    how: How<'_>,
    reading: &Ident,
) -> syn::Result<TokenStream> {
    let unread = |expr: &Expr| {
        syn::Error::new_spanned(
            expr,
            format!(
                "the unit of work reads each field `from facts` from what the fact says it equals: {READ_FORMS}"
            ),
        )
    };
    match bare(expr) {
        Expr::Binary(binary) if matches!(binary.op, syn::BinOp::And(_)) => {
            let left = read_in(&binary.left, tables, how, reading)?;
            let right = read_in(&binary.right, tables, how, reading)?;
            Ok(quote! { #left #right })
        }
        Expr::Binary(binary) => match said(binary) {
            Some(Said::Value { field, value }) => {
                let value = written_in(value, tables, how)?;
                Ok(quote! { #reading.#field = #value; })
            }
            Some(Said::Case {
                field,
                case,
                condition,
            }) => {
                let at = syn::spanned::Spanned::span(case);
                let condition = written_in(condition, tables, how)?;
                let case = written_in(case, tables, how)?;
                let other = quote_spanned! {at=>
                    ::trustbelt_domain::decider::ChoiceOfTwo::other(#case)
                };
                Ok(quote! { #reading.#field = if #condition { #case } else { #other }; })
            }
            None => Err(unread(expr)),
        },
        Expr::Match(matched) => {
            let Some((table, key)) = read_by_key(matched, tables) else {
                return Err(syn::Error::new_spanned(
                    &matched.expr,
                    format!("a `match` in a fact reads one aggregate by its key; {FORMS}"),
                ));
            };
            let mut arms = Vec::new();
            for arm in &matched.arms {
                let body = read_in(&arm.body, tables, how, reading)?;
                arms.extend(arm_written(
                    arm,
                    table.aggregate,
                    &body,
                    &arm.body.to_token_stream(),
                )?);
            }
            let key = twin(&alone_read(&key.to_token_stream(), tables, how), how.mode());
            let method = &table.read;
            let name = table.name;
            if let Some(across) = table.across {
                let (ask, right, question) = (&across.ask, &across.right, &across.question);
                return Ok(quote_spanned! {name.span()=>
                    match (#ask::ask(#right, #question { key: #key })) { #(#arms)* }
                });
            }
            Ok(quote_spanned! {name.span()=> match (self.port.#method(#key)) { #(#arms)* } })
        }
        Expr::If(branch) => {
            let condition = written_in(&branch.cond, tables, how)?;
            let then = match branch.then_branch.stmts.as_slice() {
                [syn::Stmt::Expr(tail, None)] => read_in(tail, tables, how, reading)?,
                _ => return Err(unread(expr)),
            };
            let Some((_, otherwise)) = &branch.else_branch else {
                return Err(unread(expr));
            };
            let otherwise = read_in(otherwise, tables, how, reading)?;
            Ok(quote! { if #condition { #then } else { #otherwise } })
        }
        other => Err(unread(other)),
    }
}

/// The fact as `how` writes it.
fn written_in(expr: &Expr, tables: &[Readable<'_>], how: How<'_>) -> syn::Result<TokenStream> {
    let written = |expr: &Expr| written_in(expr, tables, how);
    match expr {
        Expr::Unary(unary) => {
            let op = &unary.op;
            let inner = written(&unary.expr)?;
            Ok(quote! { #op #inner })
        }
        Expr::Binary(binary) => {
            let op = &binary.op;
            let left = written(&binary.left)?;
            let right = written(&binary.right)?;
            Ok(quote! { (#left) #op (#right) })
        }
        Expr::Paren(paren) => {
            let inner = written(&paren.expr)?;
            Ok(quote_spanned! {paren.paren_token.span.join()=> (#inner) })
        }
        Expr::MethodCall(call) if table_named(&call.receiver, tables).is_some() => {
            let table = table_named(&call.receiver, tables).expect("checked above");
            match (call.method.to_string().as_str(), call.args.len()) {
                ("any", 1) => match how {
                    How::Port(questions, _) => {
                        let asked = questions
                            .iter()
                            .find(|q| {
                                std::ptr::eq(q.call, (call as *const syn::ExprMethodCall).cast())
                            })
                            .expect("every walk of the fact is a question it asks");
                        let (name, arguments) = (&asked.name, &asked.arguments);
                        Ok(quote_spanned! {call.method.span()=> self.port.#name(#arguments) })
                    }
                    How::Formula(_) | How::Held | How::HeldCode => {
                        any(table, &call.args[0], tables, how)
                    }
                    How::Local(_) => {
                        Err(walk_inside(&Expr::MethodCall(call.clone()), tables, true)
                            .expect("a walk of a whole table inside a list is refused"))
                    }
                },
                _ => Err(syn::Error::new(call.method.span(), FORMS)),
            }
        }
        Expr::Call(call) if let Some((table, asked)) = opened_call(call, tables) => {
            opened_written(call, table, asked, tables, how)
        }
        Expr::Call(call) if let Some(found) = by_hand(call, tables) => {
            let (code, arguments) = found?;
            match how {
                How::Port(questions, _) => {
                    let asked = questions
                        .iter()
                        .find(|q| std::ptr::eq(q.call, (call as *const syn::ExprCall).cast()))
                        .expect("every question of the fact is one it asks");
                    let (name, arguments) = (&asked.name, &asked.arguments);
                    Ok(quote_spanned! {code.span()=> self.port.#name(#arguments) })
                }
                How::Formula(_) | How::Held => {
                    let func = &call.func;
                    let read = by_hand_read(arguments, tables, how);
                    Ok(quote_spanned! {code.span()=> #func(#(#read),*) })
                }
                How::HeldCode => {
                    let read = by_hand_read(arguments, tables, how);
                    Ok(quote_spanned! {code.span()=> #code(#(#read),*) })
                }
                How::Local(_) => Err(walk_inside(&Expr::Call(call.clone()), tables, true)
                    .expect("a question written by hand inside a list is refused")),
            }
        }
        Expr::MethodCall(call) if reads_for_each(call, tables) => match how {
            How::Port(questions, _) => {
                list_walked(call)?;
                let asked = questions
                    .iter()
                    .find(|q| std::ptr::eq(q.call, (call as *const syn::ExprMethodCall).cast()))
                    .expect("every walk of the fact is a question it asks");
                let (name, arguments) = (&asked.name, &asked.arguments);
                Ok(quote_spanned! {call.method.span()=> self.port.#name(#arguments) })
            }
            How::Formula(_) | How::Held | How::HeldCode | How::Local(_) => {
                over_list(call, tables, how)
            }
        },
        Expr::MethodCall(call)
            if ["sum", "without", "replacing"].contains(&call.method.to_string().as_str())
                && table_named(&call.receiver, tables).is_none()
                && names_a_table(&call.to_token_stream(), tables).is_some() =>
        {
            Err(syn::Error::new(
                call.method.span(),
                format!(
                    "a fact reads a table for each element of a list with the frame's `all` or \
                     `any` alone, a condition on each element: `{}` makes a value of the list, \
                     which no question of the store gives; say what the decision needs as a \
                     condition, as in `{LIST_WALK}`",
                    call.method
                ),
            ))
        }
        Expr::Match(matched) => {
            let read = match matched.expr.as_ref() {
                Expr::MethodCall(call) => table_named(&call.receiver, tables)
                    .filter(|_| call.method == "get" && call.args.len() == 1)
                    .map(|table| (table, &call.args[0])),
                _ => None,
            };
            match read {
                Some((table, key)) => by_key(table, key, &matched.arms, tables, how),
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
            Ok(twin(&alone_read(&tokens, tables, how), how.mode()))
        }
    }
}

/// A walk the fact makes of a whole table (`table`, its index) or of a list the command carries
/// that reads a table for each element (`None`), where it stands: the reads by key around it,
/// outermost first, each its table, its key and the arm the walk stands in.
struct Walk<'e> {
    over: Over<'e>,
    around: Vec<(usize, &'e Expr, &'e syn::Arm)>,
}

/// What a question asks: a walk of a whole table (its index), a walk of a list the command
/// carries, or a formula written by hand.
enum Over<'e> {
    Table(usize, &'e syn::ExprMethodCall),
    List(&'e syn::ExprMethodCall),
    Hand(&'e syn::ExprCall),
}

impl Over<'_> {
    /// Where the question stands in the author's text, which the code through the port replaces
    /// by its call.
    fn at(&self) -> *const () {
        match self {
            Over::Table(_, call) | Over::List(call) => (*call as *const syn::ExprMethodCall).cast(),
            Over::Hand(call) => (*call as *const syn::ExprCall).cast(),
        }
    }

    fn tokens(&self) -> TokenStream {
        match self {
            Over::Table(_, call) | Over::List(call) => call.to_token_stream(),
            Over::Hand(call) => call.to_token_stream(),
        }
    }
}

/// Each walk of a whole table, and each walk of a list that reads a table, the fact makes, in the
/// order written; a walk inside the condition of another is part of that one's question.
fn walks<'e>(
    expr: &'e Expr,
    tables: &[Readable<'_>],
    around: &mut Vec<(usize, &'e Expr, &'e syn::Arm)>,
    out: &mut Vec<Walk<'e>>,
) {
    let index = |found: &Readable<'_>| {
        tables
            .iter()
            .position(|t| t.name == found.name)
            .expect("a table of the context")
    };
    match expr {
        Expr::Unary(unary) => walks(&unary.expr, tables, around, out),
        Expr::Binary(binary) => {
            walks(&binary.left, tables, around, out);
            walks(&binary.right, tables, around, out);
        }
        Expr::Paren(paren) => walks(&paren.expr, tables, around, out),
        Expr::MethodCall(call) if reads_for_each(call, tables) => out.push(Walk {
            over: Over::List(call),
            around: around.clone(),
        }),
        Expr::MethodCall(call) if call.method == "any" && call.args.len() == 1 => {
            if let Some(table) = table_named(&call.receiver, tables) {
                out.push(Walk {
                    over: Over::Table(index(table), call),
                    around: around.clone(),
                });
            }
        }
        Expr::Call(call) if opened_call(call, tables).is_some() => {}
        Expr::Call(call) if by_hand(call, tables).is_some() => out.push(Walk {
            over: Over::Hand(call),
            around: around.clone(),
        }),
        Expr::If(branch) => {
            walks(&branch.cond, tables, around, out);
            if let [syn::Stmt::Expr(tail, None)] = branch.then_branch.stmts.as_slice() {
                walks(tail, tables, around, out);
            }
            if let Some((_, otherwise)) = &branch.else_branch {
                walks(otherwise, tables, around, out);
            }
        }
        Expr::Block(block) => {
            if let [syn::Stmt::Expr(tail, None)] = block.block.stmts.as_slice() {
                walks(tail, tables, around, out);
            }
        }
        Expr::Match(matched) => {
            let read = match matched.expr.as_ref() {
                Expr::MethodCall(call) => table_named(&call.receiver, tables)
                    .filter(|_| call.method == "get" && call.args.len() == 1)
                    .map(|table| (index(table), &call.args[0])),
                _ => None,
            };
            if let Some((table, key)) = read {
                for arm in &matched.arms {
                    around.push((table, key, arm));
                    walks(&arm.body, tables, around, out);
                    around.pop();
                }
            }
        }
        _ => {}
    }
}

/// The questions a fact of the command `command` asks of the store: one for each walk it writes,
/// of a whole table, named after the command and the table (`join_any_member`), or of a list the
/// command carries that reads a table for each element, named after the command, the walk and the
/// list (`write_all_lines`); numbered where the fact walks the same again
/// (`accept_offer_any_loan_2`). Each takes the command's key (`key`, its name and type) and the
/// command, each where the walk, or a read by key it stands in, reads it; a walk inside the arm of
/// a read by key is asked with that read's key, and its `ensures` reads the aggregate again under
/// it.
pub fn questions(
    command: &Ident,
    key: Option<(&Ident, &syn::Type)>,
    expr: &Expr,
    tables: &[Readable<'_>],
) -> syn::Result<Vec<Question>> {
    let mut found = Vec::new();
    walks(expr, tables, &mut Vec::new(), &mut found);
    let mut out: Vec<Question> = Vec::new();
    let mut asked: Vec<(String, usize)> = Vec::new();
    let the_command = Ident::new("command", command.span());
    let shown = quote! { ::vstd::prelude::old(self).shows() };
    for walk in found {
        let base = match &walk.over {
            Over::Table(table, _) => {
                format!("{}_any_{}", snake_of(command), tables[*table].singular)
            }
            Over::List(call) => {
                let (field, ..) = list_walked(call)?;
                format!("{}_{}_{field}", snake_of(command), call.method)
            }
            Over::Hand(call) => {
                let (code, arguments) = by_hand(call, tables).expect("a question by hand")?;
                by_hand_arguments(arguments, tables, key.map(|(k, _)| k))?;
                format!("{}_{code}", snake_of(command))
            }
        };
        let count = match asked.iter_mut().find(|(b, _)| *b == base) {
            Some((_, count)) => {
                *count += 1;
                *count
            }
            None => {
                asked.push((base.clone(), 1));
                1
            }
        };
        let name = if count == 1 {
            Ident::new(&base, command.span())
        } else {
            Ident::new(&format!("{base}_{count}"), command.span())
        };
        // What the question reads: the keys of the reads around it and the walk.
        let keys = walk.around.iter().map(|(_, key, _)| key);
        let call = walk.over.tokens();
        let read = quote! { #(#keys)* #call };
        let mut parameters = Vec::new();
        let mut arguments = Vec::new();
        if let Some((key_name, key_type)) = key
            && uses(&read, key_name)
        {
            parameters.push(quote! { #key_name: #key_type });
            arguments.push(quote! { #key_name });
        }
        if uses(&read, &the_command) {
            parameters.push(quote! { #the_command: #command });
            arguments.push(quote! { #the_command });
        }
        let found_name = answer();
        let (mut ensures, mut held) = match &walk.over {
            Over::Table(table, call) => {
                let (table, condition) = (&tables[*table], &call.args[0]);
                let formula = any(table, condition, tables, How::Formula(&shown))?;
                (
                    quote! { #found_name == #formula },
                    any(table, condition, tables, How::HeldCode)?,
                )
            }
            Over::List(call) => {
                let formula = over_list(call, tables, How::Formula(&shown))?;
                (
                    quote! { #found_name == #formula },
                    over_list(call, tables, How::HeldCode)?,
                )
            }
            Over::Hand(call) => {
                let expr = Expr::Call((*call).clone());
                let formula = written_in(&expr, tables, How::Formula(&shown))?;
                (
                    quote! { #found_name == #formula },
                    written_in(&expr, tables, How::HeldCode)?,
                )
            }
        };
        // Inside out, each read by key around the walk, with the arm it stands in, and true
        // (in the code, false) where the aggregate is in no state of that arm.
        let mut inner = quote! { #call };
        for (index, key, arm) in walk.around.iter().rev() {
            let around = &tables[*index];
            let (name_of, aggregate) = (around.name, around.aggregate);
            let key_formula = twin(
                &alone_read(&key.to_token_stream(), tables, How::Formula(&shown)),
                Mode::Formula,
            );
            let key_code = twin(
                &alone_read(&key.to_token_stream(), tables, How::HeldCode),
                Mode::Code,
            );
            let held_found = Ident::new("found", proc_macro2::Span::mixed_site());
            let read_found = Ident::new("read", proc_macro2::Span::mixed_site());
            let patterns = arm_patterns(arm, aggregate, &inner)?;
            let formula_read = quote! {
                (if #shown.#name_of.contains_key(#key_formula) { Some(#shown.#name_of[#key_formula]) } else { None })
            };
            ensures = if_each(&formula_read, &patterns, &ensures, &quote! { true });
            let tests = if_each(&quote! { #read_found }, &patterns, &held, &quote! { false });
            held = quote! {
                {
                    let #read_found = match self.#name_of.get(&#key_code) { Some(#held_found) => Some(*#held_found), None => None };
                    #tests
                }
            };
            inner = quote! { #key #inner };
        }
        let what = match &walk.over {
            Over::Table(table, _) => format!(
                "whether some aggregate of `{}` satisfies the condition the fact writes over the \
                 whole table",
                tables[*table].name
            ),
            Over::Hand(call) => {
                let func = &call.func;
                format!(
                    "what the formula written by hand `{}` says of what the store shows, which \
                     the port that holds the context in memory answers with its code",
                    func.to_token_stream()
                )
            }
            Over::List(call) => {
                let (field, ..) = list_walked(call)?;
                let some = if call.method == "all" {
                    "every"
                } else {
                    "some"
                };
                let read: Vec<String> = tables
                    .iter()
                    .filter(|t| t.key.is_some() && uses(&call.args[0].to_token_stream(), t.name))
                    .map(|t| format!("`{}`", t.name))
                    .collect();
                format!(
                    "whether {some} element of `command.{field}` satisfies the condition the \
                     fact writes over it, which reads {} by key for each",
                    read.join(" and ")
                )
            }
        };
        let doc = if walk.around.is_empty() {
            format!(" The fact of `{command}`: {what}.")
        } else {
            format!(
                " The fact of `{command}`: {what}, where it reads one aggregate by its key first \
                 and stands in the arm the `ensures` names."
            )
        };
        out.push(Question {
            call: walk.over.at(),
            name,
            doc,
            parameters: quote! { #(#parameters),* },
            arguments: quote! { #(#arguments),* },
            ensures,
            held,
        });
    }
    Ok(out)
}

/// A name written in Rust's way for a function: `AcceptOffer` is `accept_offer`.
fn snake_of(name: &Ident) -> String {
    let mut out = String::new();
    for (at, c) in name.to_string().chars().enumerate() {
        if c.is_uppercase() {
            if at > 0 {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    out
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
        // A walk of a list binds its element, which hides no name seen and no table: the
        // closure reads a table by its name.
        Expr::MethodCall(call) => {
            bindings(&call.receiver, tables, seen)?;
            for argument in &call.args {
                let Expr::Closure(closure) = argument else {
                    continue;
                };
                let mut inner = seen.to_vec();
                for input in &closure.inputs {
                    let mut bound = Vec::new();
                    crate::fields::bound_in(input, &mut bound);
                    if let Some(table) = bound
                        .iter()
                        .find(|name| tables.iter().any(|t| t.name == *name))
                    {
                        return Err(syn::Error::new(
                            table.span(),
                            format!(
                                "`{table}` is a table of the context, and this closure binds an \
                                 element by its name, which would hide the table from what the \
                                 closure reads: give the element a name of its own, as in \
                                 `{LIST_WALK}`"
                            ),
                        ));
                    }
                    crate::fields::binds(&mut inner, input)?;
                }
                bindings(&closure.body, tables, &inner)?;
            }
            Ok(())
        }
        Expr::Match(matched) => arms_bind(&matched.arms, seen, true),
        Expr::If(branch) => {
            bindings(&branch.cond, tables, seen)?;
            if let [syn::Stmt::Expr(tail, None)] = branch.then_branch.stmts.as_slice() {
                bindings(tail, tables, seen)?;
            }
            match &branch.else_branch {
                Some((_, otherwise)) => bindings(otherwise, tables, seen),
                None => Ok(()),
            }
        }
        _ => Ok(()),
    }
}

/// `t.any(|x| match x { .. })`: whether some aggregate of the table satisfies the condition, as a
/// formula over a context or over tables held in memory, or as the code that walks a table held in
/// memory with the frame's `Table::any`.
fn any(
    table: &Readable<'_>,
    argument: &Expr,
    tables: &[Readable<'_>],
    how: How<'_>,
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
    if let Some(inside) = walk_inside(&closure.body, tables, false) {
        return Err(inside);
    }
    let (name, aggregate) = (table.name, table.aggregate);
    let key = table
        .key
        .expect("a table walked holds its aggregates by key");
    // The names the block invents are its own: at the site of the macro, where the author's text
    // cannot name them, so that a command's key or a field of that name is never taken for them.
    let stored_key = Ident::new("stored_key", proc_macro2::Span::mixed_site());
    let found = Ident::new("found", proc_macro2::Span::mixed_site());
    let arms = |how: How<'_>| -> syn::Result<Vec<TokenStream>> {
        matched
            .arms
            .iter()
            .map(|arm| {
                refuse_guard(arm)?;
                let states = states_of(arm.pat.to_token_stream())?;
                let body = written_in(&arm.body, tables, how)?;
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
    let formula = |how: How<'_>, table: TokenStream| -> syn::Result<TokenStream> {
        let formula = arms(how)?;
        Ok(quote_spanned! {name.span()=>
            (exists|#stored_key: #key| #[trigger] #table.contains_key(#stored_key)
                && (match #table[#stored_key] { #(#formula)* }))
        })
    };
    match how {
        How::Formula(at) => formula(how, quote_spanned! {name.span()=> #at.#name }),
        How::Held => formula(how, quote_spanned! {name.span()=> self.#name@ }),
        How::HeldCode => {
            // The formula inside the code reads the tables held in memory.
            let formula = arms(How::Held)?;
            let code = arms(How::HeldCode)?;
            Ok(quote_spanned! {name.span()=>
                self.#name.any(
                    |#bound: &#aggregate| -> (#found: bool)
                        ensures #found == (match *#bound { #(#formula)* }),
                    { match *#bound { #(#code)* } },
                    Ghost(|#bound: #aggregate| match #bound { #(#formula)* }),
                )
            })
        }
        How::Port(_, _) => unreachable!("a walk through the port is the question it asks"),
        How::Local(_) => unreachable!("no walk of a whole table stands inside a list"),
    }
}

/// The arm of a read by key with its body written: `Some(State) => { body }`, or one arm for each
/// state where an arm of several states reads what it binds (`read` holds what it may read).
fn arm_written(
    arm: &syn::Arm,
    aggregate: &Ident,
    body: &TokenStream,
    read: &TokenStream,
) -> syn::Result<Vec<TokenStream>> {
    Ok(arm_patterns(arm, aggregate, read)?
        .into_iter()
        .map(|pattern| quote! { #pattern => { #body } })
        .collect())
}

/// The patterns of an arm of a read by key: `Some(State)`, alternatives joined by `|`, or one
/// pattern for each state where an arm of several states reads what it binds (`read` holds what
/// it may read).
fn arm_patterns(
    arm: &syn::Arm,
    aggregate: &Ident,
    read: &TokenStream,
) -> syn::Result<Vec<TokenStream>> {
    refuse_guard(arm)?;
    let alternatives = found_or_none(arm.pat.to_token_stream())?;
    // An arm of several states that reads what it binds is written once for each; it stands for
    // no `None`, which `bindings` refuses.
    let states: Vec<StatePat> = alternatives.iter().flatten().cloned().collect();
    if alternatives.len() > 1
        && alternatives.iter().all(Option::is_some)
        && reads_binding(&states, read)
    {
        return Ok(states
            .iter()
            .map(|state| {
                let pattern = state.pattern_for(aggregate, read);
                quote! { Some(#pattern) }
            })
            .collect());
    }
    let patterns = alternatives.iter().map(|alternative| match alternative {
        Some(state) => {
            let state = if alternatives.len() > 1 {
                state.ignoring(aggregate)
            } else {
                state.pattern_for(aggregate, read)
            };
            quote! { Some(#state) }
        }
        None => quote! { None },
    });
    Ok(vec![quote! { #(#patterns)|* }])
}

/// `if let` for each pattern in turn, each giving `body`, and `otherwise` where none matches: a
/// read by key around a question, which holds nothing where the aggregate is in no state of the
/// arm the question stands in, with no arm that catches every other case.
fn if_each(
    found: &TokenStream,
    patterns: &[TokenStream],
    body: &TokenStream,
    otherwise: &TokenStream,
) -> TokenStream {
    let tests = patterns
        .iter()
        .map(|pattern| quote! { if let #pattern = #found { #body } });
    quote! { #(#tests)else* else { #otherwise } }
}

/// `match t.get(key) { Some(State) => .., None => .. }`: what one aggregate says, or that there
/// is none; through the port, what its named method reads under the key.
fn by_key(
    table: &Readable<'_>,
    key: &Expr,
    arms: &[syn::Arm],
    tables: &[Readable<'_>],
    how: How<'_>,
) -> syn::Result<TokenStream> {
    let (name, aggregate) = (table.name, table.aggregate);
    let mut written_arms = Vec::new();
    for arm in arms {
        let body = written_in(&arm.body, tables, how)?;
        written_arms.extend(arm_written(
            arm,
            aggregate,
            &body,
            &arm.body.to_token_stream(),
        )?);
    }
    let key = twin(&alone_read(&key.to_token_stream(), tables, how), how.mode());
    let found = Ident::new("found", proc_macro2::Span::mixed_site());
    let read = match (how, table.across) {
        (How::Formula(_), Some(across)) => {
            let part = &across.part;
            quote_spanned! {name.span()=>
                if (#part).#name.contains_key(#key) { Some((#part).#name[#key]) } else { None }
            }
        }
        (How::Port(_, _), Some(across)) => {
            let (ask, right, question) = (&across.ask, &across.right, &across.question);
            quote_spanned! {name.span()=> #ask::ask(#right, #question { key: #key }) }
        }
        (how, _) => match how {
            How::Formula(at) => quote_spanned! {name.span()=>
                if #at.#name.contains_key(#key) { Some(#at.#name[#key]) } else { None }
            },
            How::Held => quote_spanned! {name.span()=>
                if self.#name@.contains_key(#key) { Some(self.#name@[#key]) } else { None }
            },
            How::HeldCode => quote_spanned! {name.span()=>
                match self.#name.get(&#key) { Some(#found) => Some(*#found), None => None }
            },
            How::Port(_, _) => {
                let method = &table.read;
                quote_spanned! {name.span()=> self.port.#method(#key) }
            }
            How::Local(Mode::Formula) => {
                let own = local(name);
                quote_spanned! {name.span()=>
                    if #own@.contains_key(#key) { Some(#own@[#key]) } else { None }
                }
            }
            How::Local(Mode::Code) => {
                let own = local(name);
                quote_spanned! {name.span()=>
                    match #own.get(&#key) { Some(#found) => Some(*#found), None => None }
                }
            }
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
