//! A fact an external command carries about other aggregates, written once and written out as
//! `truthful` (a formula about the context), as `checks` (code over the unit of work's tables), and
//! as the reading of each field `from facts` it says what it equals (`work::ReadsFacts`), which
//! only a fact that determines its fields has.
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
/// `None` for an aggregate alone; and the names the context's port reads it by: `read`, the named
/// method that reads one aggregate by its key (`member`) or the aggregate alone (`book`), and
/// `singular`, what a question over the whole table is named after (`join_any_member`).
pub struct Readable<'a> {
    pub name: &'a Ident,
    pub aggregate: &'a Ident,
    pub key: Option<&'a syn::Type>,
    pub read: Ident,
    pub singular: String,
}

pub(crate) const FORMS: &str = "a fact reads a table in one of two ways: one aggregate by its key, \
                     `match members.get(command.member) { Some(Joined) => true, Some(NotJoined) | None => false }`, \
                     or every aggregate, `members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false })`; \
                     an aggregate alone is read by its name, `book.cash.debit.can_add(command.amount)`";

/// A question a fact asks of a whole table (`members.any(..)`), which the store answers through a
/// named method of the context's port, the best its database has: the method's name, its
/// parameters (the command's key and the command, each where the question reads it), the formula
/// its `ensures` holds the answer to, and its body in the port that holds the context in memory,
/// which walks every aggregate.
pub struct Question {
    /// The walk in the author's text, which the code through the port replaces by the call.
    call: *const syn::ExprMethodCall,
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
}

impl How<'_> {
    fn mode(self) -> Mode {
        match self {
            How::Formula(_) | How::Held => Mode::Formula,
            How::HeldCode | How::Port(_, _) => Mode::Code,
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
                            .find(|q| std::ptr::eq(q.call, call))
                            .expect("every walk of the fact is a question it asks");
                        let (name, arguments) = (&asked.name, &asked.arguments);
                        Ok(quote_spanned! {call.method.span()=> self.port.#name(#arguments) })
                    }
                    How::Formula(_) | How::Held | How::HeldCode => {
                        any(table, &call.args[0], tables, how)
                    }
                },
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

/// A walk the fact makes of a whole table, where it stands: the reads by key around it, outermost
/// first, each its table, its key and the arm the walk stands in.
struct Walk<'e> {
    call: &'e syn::ExprMethodCall,
    table: usize,
    around: Vec<(usize, &'e Expr, &'e syn::Arm)>,
}

/// Each walk of a whole table the fact makes, in the order written; a walk inside the condition
/// of another is part of that one's question.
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
        Expr::MethodCall(call) if call.method == "any" && call.args.len() == 1 => {
            if let Some(table) = table_named(&call.receiver, tables) {
                out.push(Walk {
                    call,
                    table: index(table),
                    around: around.clone(),
                });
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

/// The questions a fact of the command `command` asks of whole tables: one for each walk it
/// writes, named after the command and the table (`join_any_member`), numbered where the fact
/// walks the same table again (`accept_offer_any_loan_2`). Each takes the command's key (`key`,
/// its name and type) and the command, each where the walk, or a read by key it stands in, reads
/// it; a walk inside the arm of a read by key is asked with that read's key, and its `ensures`
/// reads the aggregate again under it.
pub fn questions(
    command: &Ident,
    key: Option<(&Ident, &syn::Type)>,
    expr: &Expr,
    tables: &[Readable<'_>],
) -> syn::Result<Vec<Question>> {
    let mut found = Vec::new();
    walks(expr, tables, &mut Vec::new(), &mut found);
    let mut out: Vec<Question> = Vec::new();
    let mut asked: Vec<(usize, usize)> = Vec::new();
    let the_command = Ident::new("command", command.span());
    let shown = quote! { ::vstd::prelude::old(self).shows() };
    for walk in found {
        let table = &tables[walk.table];
        let count = match asked.iter_mut().find(|(t, _)| *t == walk.table) {
            Some((_, count)) => {
                *count += 1;
                *count
            }
            None => {
                asked.push((walk.table, 1));
                1
            }
        };
        let base = format!("{}_any_{}", snake_of(command), table.singular);
        let name = if count == 1 {
            Ident::new(&base, command.span())
        } else {
            Ident::new(&format!("{base}_{count}"), command.span())
        };
        // What the question reads: the keys of the reads around it and the walk.
        let keys = walk.around.iter().map(|(_, key, _)| key);
        let call = walk.call;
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
        let condition = &call.args[0];
        let mut ensures = {
            let formula = any(table, condition, tables, How::Formula(&shown))?;
            quote! { #found_name == #formula }
        };
        let mut held = any(table, condition, tables, How::HeldCode)?;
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
        let doc = if walk.around.is_empty() {
            format!(
                " The fact of `{command}`: whether some aggregate of `{}` satisfies the \
                 condition the fact writes over the whole table.",
                table.name
            )
        } else {
            format!(
                " The fact of `{command}`: whether some aggregate of `{}` satisfies the \
                 condition the fact writes over the whole table, where it reads one aggregate by \
                 its key first and stands in the arm the `ensures` names.",
                table.name
            )
        };
        out.push(Question {
            call: walk.call,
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
        Expr::Match(matched) => arms_bind(&matched.arms, seen, true),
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
    let read = match how {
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
