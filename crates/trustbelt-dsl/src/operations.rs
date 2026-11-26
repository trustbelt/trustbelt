//! An operation called on a value that does not have it, found before the compiler (the rule
//! `known` of the tool).
//!
//! The compiler says `no method named .. found` at the call, in its own words. This reads the
//! blocks of a crate together, knows the operations each value of `value_objects!` declares and
//! those the frame gives a list, and says at the author's word which value it is, that it has no
//! such operation, the ones it has, and how one is declared; of a text, that nothing looks into
//! one.
//!
//! Precision before coverage: a receiver is read only where its type is known without inference,
//! from a name whose type the blocks state (`command`, the name a state binds, a field of a state
//! in its invariant, `self` and the parameters of an operation, a closure's parameter with its
//! type written), through fields and calls whose declared types are values of the crate. Where a
//! type is not known so, nothing is said, and the compiler speaks.

use syn::{Expr, Ident, Member, Pat, Stmt, Type};

use crate::across::Crossed;
use crate::aggregate::{Aggregate, Target};
use crate::command::Command;
use crate::document::Block;
use crate::read::Parsed;
use crate::state::StatePat;
use crate::tree::Tree;
use crate::value_objects::{Number, Value};

/// What Rust and the frame give every value of the block (its derives, `Key`, `PartialOrd` of a
/// number, and the blanket traits of `std`): no finding names them, whatever the value.
const EVERY_VALUE: [&str; 20] = [
    "clone",
    "clone_from",
    "clone_into",
    "to_owned",
    "eq",
    "ne",
    "fmt",
    "same_key",
    "partial_cmp",
    "lt",
    "le",
    "gt",
    "ge",
    "into",
    "try_into",
    "borrow",
    "borrow_mut",
    "type_id",
    "assert_receiver_is_total_eq",
    "view",
];

/// The operations the frame gives every list, as a list of the block writes them.
const LIST: [&str; 11] = [
    "with",
    "first",
    "without",
    "replacing",
    "count",
    "is_empty",
    "is_full",
    "has",
    "all",
    "any",
    "sum",
];

/// A name of a method of Rust's integers an operation of a number may share: inside an
/// operation, a call of it on the number held is the integer's, and nothing is said.
fn of_an_integer(method: &str) -> bool {
    const NAMES: [&str; 16] = [
        "min",
        "max",
        "clamp",
        "abs",
        "pow",
        "signum",
        "abs_diff",
        "midpoint",
        "isqrt",
        "cmp",
        "div_euclid",
        "rem_euclid",
        "count_ones",
        "count_zeros",
        "swap_bytes",
        "reverse_bits",
    ];
    const PREFIXES: [&str; 14] = [
        "checked_",
        "saturating_",
        "wrapping_",
        "overflowing_",
        "unchecked_",
        "strict_",
        "to_",
        "from_",
        "is_",
        "ilog",
        "leading_",
        "trailing_",
        "next_",
        "rotate_",
    ];
    NAMES.contains(&method) || PREFIXES.iter().any(|p| method.starts_with(p))
}

/// What a name, a field or a call is known to be.
#[derive(Clone)]
enum Known<'a> {
    Unknown,
    /// A value of the crate's `value_objects!`, by its name.
    Value(&'a Ident),
    /// What holds fields read with `.`: the command, or a state its binding names.
    Holder(Vec<(&'a Ident, &'a Type)>),
    /// Inside an operation of a number, `self` or a parameter of a number: the integer it holds,
    /// with the number.
    Integer(&'a Number),
}

/// The names in scope, the last first: a name bound again (a closure's parameter, a pattern)
/// hides what it named before.
struct Scope<'a>(Vec<(String, Known<'a>)>);

impl<'a> Scope<'a> {
    fn get(&self, name: &str) -> Known<'a> {
        self.0
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map_or(Known::Unknown, |(_, k)| k.clone())
    }

    fn bind(&mut self, name: String, known: Known<'a>) {
        self.0.push((name, known));
    }

    /// Hides every name a pattern binds.
    fn hide(&mut self, pat: &Pat) {
        let mut names = Vec::new();
        pattern_names(pat, &mut names);
        for name in names {
            self.bind(name, Known::Unknown);
        }
    }
}

/// Every name a pattern may bind, read wide: a name hidden that the pattern does not bind only
/// makes the reader say less.
fn pattern_names(pat: &Pat, out: &mut Vec<String>) {
    match pat {
        Pat::Ident(ident) => {
            out.push(ident.ident.to_string());
            if let Some((_, sub)) = &ident.subpat {
                pattern_names(sub, out);
            }
        }
        Pat::Or(or) => or.cases.iter().for_each(|p| pattern_names(p, out)),
        Pat::Paren(paren) => pattern_names(&paren.pat, out),
        Pat::Reference(reference) => pattern_names(&reference.pat, out),
        Pat::Slice(slice) => slice.elems.iter().for_each(|p| pattern_names(p, out)),
        Pat::Struct(strukt) => strukt
            .fields
            .iter()
            .for_each(|f| pattern_names(&f.pat, out)),
        Pat::Tuple(tuple) => tuple.elems.iter().for_each(|p| pattern_names(p, out)),
        Pat::TupleStruct(tuple) => tuple.elems.iter().for_each(|p| pattern_names(p, out)),
        Pat::Type(typed) => pattern_names(&typed.pat, out),
        _ => {}
    }
}

/// The values of the crate, by name.
struct Values<'a>(Vec<&'a Value>);

impl<'a> Values<'a> {
    fn get(&self, name: &Ident) -> Option<&'a Value> {
        self.0.iter().copied().find(|v| name_of(v) == name)
    }

    /// A type written as one name of a value of the crate.
    fn of(&self, ty: &'a Type) -> Known<'a> {
        let Type::Path(path) = ty else {
            return Known::Unknown;
        };
        if path.qself.is_some() || path.path.leading_colon.is_some() {
            return Known::Unknown;
        }
        let [segment] = path.path.segments.iter().collect::<Vec<_>>()[..] else {
            return Known::Unknown;
        };
        if !segment.arguments.is_none() {
            return Known::Unknown;
        }
        match self.get(&segment.ident) {
            Some(value) => Known::Value(name_of(value)),
            None => Known::Unknown,
        }
    }
}

fn name_of(value: &Value) -> &Ident {
    match value {
        Value::Number(number) => &number.name,
        Value::Choice { name, .. }
        | Value::Record { name, .. }
        | Value::Text { name, .. }
        | Value::List { name, .. } => name,
    }
}

/// Each call of an operation on a value of the crate that does not have it, at the operation's
/// name; none when a block does not parse.
pub fn missing_operations(blocks: &[Block]) -> Vec<Crossed> {
    let mut read_values = Vec::new();
    let mut aggregates = Vec::new();
    let mut commands = Vec::new();
    let mut policies = Vec::new();
    // The tables of the context, each with its aggregate, and the rows of `commands` of each
    // block of it, whose facts are read.
    let mut tables: Vec<(Ident, Ident)> = Vec::new();
    let mut routed: Vec<(usize, Vec<crate::bounded_context::CommandDecl>)> = Vec::new();
    for (at, block) in blocks.iter().enumerate() {
        match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::ValueObjects(Ok(read)) => read_values.push((at, read)),
            Parsed::Aggregate(Ok(aggregate)) => aggregates.push((at, aggregate)),
            Parsed::Command(Ok(command)) => commands.push((at, command)),
            Parsed::Declaring { read: Ok(read), .. } => {
                tables.extend(
                    read.tables
                        .iter()
                        .map(|t| (t.name.clone(), t.aggregate.clone())),
                );
                routed.push((at, read.entries.commands));
                policies.push((at, read.entries.policies));
            }
            Parsed::Part { read: Ok(read), .. } => {
                routed.push((at, read.entries.commands));
                policies.push((at, read.entries.policies));
            }
            Parsed::Scenario(Ok(_)) | Parsed::Other => {}
            Parsed::ValueObjects(Err(_))
            | Parsed::Aggregate(Err(_))
            | Parsed::Command(Err(_))
            | Parsed::Scenario(Err(_))
            | Parsed::Declaring { read: Err(_), .. }
            | Parsed::Part { read: Err(_), .. }
            | Parsed::Gathered(_)
            | Parsed::Headless(_) => return Vec::new(),
        }
    }
    let values = Values(
        read_values
            .iter()
            .flat_map(|(_, read)| read.items.iter())
            .collect(),
    );
    let mut found = Vec::new();
    for (block, read) in &read_values {
        for value in &read.items {
            if let Value::Number(number) = value {
                for operation in &number.operations {
                    let mut scope = Scope(vec![("self".to_string(), Known::Integer(number))]);
                    for (parameter, ty) in &operation.parameters {
                        let known = match values.of(ty) {
                            Known::Value(name) => match values.get(name) {
                                Some(Value::Number(other)) => Known::Integer(other),
                                Some(_) => Known::Value(name),
                                None => Known::Unknown,
                            },
                            other => other,
                        };
                        scope.bind(parameter.to_string(), known);
                    }
                    let body = &operation.body;
                    if let Ok(expr) = syn::parse2::<Expr>(quote::quote! { { #body } }) {
                        let mut reader = Reader {
                            values: &values,
                            block: *block,
                            found: &mut found,
                        };
                        reader.expr(&expr, &mut scope);
                    }
                }
            }
        }
    }
    for (block, aggregate) in &aggregates {
        let mut reader = Reader {
            values: &values,
            block: *block,
            found: &mut found,
        };
        reader.aggregate(aggregate);
    }
    for (block, command) in &commands {
        let aggregate = aggregates
            .iter()
            .map(|(_, a)| a)
            .find(|a| a.name == command.aggregate);
        let mut reader = Reader {
            values: &values,
            block: *block,
            found: &mut found,
        };
        reader.command(command, aggregate.map(|a| &**a));
    }
    // Each fact: what it reads of the command, of each aggregate a `match` binds, and of each
    // element of a list it walks.
    let read_tables: Vec<(&Ident, Option<&Aggregate>)> = tables
        .iter()
        .map(|(table, aggregate)| {
            (
                table,
                aggregates
                    .iter()
                    .map(|(_, a)| &**a)
                    .find(|a| a.name == *aggregate),
            )
        })
        .collect();
    for (block, rows) in &routed {
        for row in rows {
            let Some(fact) = &row.facts else {
                continue;
            };
            let command = commands
                .iter()
                .map(|(_, c)| &**c)
                .find(|c| c.name == row.name);
            let mut scope = Scope(Vec::new());
            if let Some(command) = command {
                let fields: Vec<(&Ident, &Type)> =
                    command.fields.iter().map(|(_, f, t)| (f, t)).collect();
                scope.bind("command".to_string(), Known::Holder(fields));
            }
            let mut reader = Reader {
                values: &values,
                block: *block,
                found: &mut found,
            };
            reader.fact(fact, &mut scope, &read_tables, command);
        }
    }
    for (block, groups) in &policies {
        for group in groups {
            for (routed, event, _, thens) in &group.rows {
                for then in thens {
                    if let crate::bounded_context::Then::Each(each) = then {
                        let command = commands.iter().map(|(_, c)| c).find(|c| c.name == *routed);
                        each_read(
                            &values,
                            *block,
                            command.map(|c| &**c),
                            event,
                            each,
                            &mut found,
                        );
                    }
                }
            }
        }
    }
    found
}

/// What a row that issues a command for each element of a list reads of other blocks: the field
/// it names is a list of `value_objects!`, its closure names the type of that list's elements,
/// and what it reads of an element is a field of it, or an operation it has. Said where the types
/// are known, and nothing where they are not.
fn each_read(
    values: &Values<'_>,
    block: usize,
    command: Option<&Command>,
    event: &Ident,
    each: &crate::bounded_context::Each,
    found: &mut Vec<Crossed>,
) {
    let Some(command) = command else {
        return;
    };
    let Some(ty) = command
        .arrows
        .iter()
        .filter(|a| a.event == *event)
        .flat_map(|a| a.fields.iter())
        .find(|(field, _)| *field == each.list)
        .map(|(_, ty)| ty)
    else {
        return;
    };
    let mut say = |at: proc_macro2::Span, message: String| {
        found.push(Crossed { block, at, message });
    };
    let shown = |ty: &Type| quote::ToTokens::to_token_stream(ty).to_string();
    let list = match values.of(ty) {
        Known::Value(name) => values.get(name),
        Known::Holder(_) | Known::Integer(_) | Known::Unknown => None,
    };
    let element = match list {
        Some(Value::List { element, .. }) => element,
        Some(other) => {
            say(
                each.list.span(),
                format!(
                    "`each {}` walks a list, and `{}` of `{}::{event}` is `{}`, which \
                     `value_objects!` declares as no list: a command for each element walks a \
                     field of the event whose value is a list, `Attendees(List<MemberId>, at most \
                     8);`",
                    each.list,
                    each.list,
                    command.name,
                    name_of(other)
                ),
            );
            return;
        }
        None => return,
    };
    if shown(element) != shown(&each.ty) {
        say(
            quote::ToTokens::to_token_stream(&each.ty)
                .into_iter()
                .next()
                .map_or(each.element.span(), |t| t.span()),
            format!(
                "the closure of `each {}` binds a `{}`, and the elements of `{}` are `{}`: write \
                 `|{}: {}|`",
                each.list,
                shown(&each.ty),
                shown(ty),
                shown(element),
                each.element,
                shown(element)
            ),
        );
        return;
    }
    // Each field read of the element, `attendee.card`: one its record declares.
    let fields: Option<Vec<&Ident>> = match values.of(element) {
        Known::Value(name) => match values.get(name) {
            Some(Value::Record { fields, .. }) => Some(fields.iter().map(|(_, f, _)| f).collect()),
            Some(_) => Some(Vec::new()),
            None => None,
        },
        Known::Holder(_) | Known::Integer(_) | Known::Unknown => None,
    };
    let Some(fields) = fields else {
        return;
    };
    let read: proc_macro2::TokenStream = each
        .key
        .iter()
        .map(quote::ToTokens::to_token_stream)
        .chain(std::iter::once(each.value.clone()))
        .collect();
    let mut wrong = None;
    element_fields(&read, &each.element, &mut |field| {
        if wrong.is_none() && !fields.contains(&field) {
            wrong = Some(field.clone());
        }
    });
    if let Some(field) = wrong {
        let has = if fields.is_empty() {
            format!("a `{}` has no fields", shown(element))
        } else {
            format!(
                "its fields are {}",
                fields
                    .iter()
                    .map(|f| format!("`{f}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        say(
            field.span(),
            format!(
                "the closure of `each {}` reads `{}.{field}`, and `{}` has no field `{field}`: {has}",
                each.list,
                each.element,
                shown(element)
            ),
        );
    }
}

/// Each field read of `element` in `tokens`, `element.field` not followed by the arguments of a
/// call.
fn element_fields(
    tokens: &proc_macro2::TokenStream,
    element: &Ident,
    out: &mut impl FnMut(&Ident),
) {
    use proc_macro2::TokenTree;
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(name) if name == element => {
                let dot =
                    matches!(trees.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == '.');
                let called = matches!(
                    trees.get(at + 3),
                    Some(TokenTree::Group(g)) if g.delimiter() == proc_macro2::Delimiter::Parenthesis
                );
                if let (true, Some(TokenTree::Ident(field)), false) =
                    (dot, trees.get(at + 2), called)
                {
                    out(field);
                }
            }
            TokenTree::Group(group) => element_fields(&group.stream(), element, out),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// The fields a binding of these states names: those every state holds, of one type written
/// alike; none when a state is not one of the aggregate's.
fn bound<'a>(aggregate: Option<&'a Aggregate>, states: &[&Ident]) -> Known<'a> {
    let Some(aggregate) = aggregate else {
        return Known::Unknown;
    };
    let mut common: Option<Vec<(&'a Ident, &'a Type)>> = None;
    for state in states {
        let held = if aggregate.one_state && **state == aggregate.name {
            aggregate.states.first()
        } else {
            aggregate.states.iter().find(|s| s.name == **state)
        };
        let Some(fields) = held.and_then(|s| s.fields.as_ref()) else {
            return Known::Unknown;
        };
        let fields: Vec<(&Ident, &Type)> = fields.iter().map(|(f, t)| (f, t)).collect();
        common = Some(match common {
            None => fields,
            Some(before) => before
                .into_iter()
                .filter(|(f, t)| {
                    fields.iter().any(|(g, u)| {
                        f == g && quote::quote!(#t).to_string() == quote::quote!(#u).to_string()
                    })
                })
                .collect(),
        });
    }
    common.map_or(Known::Unknown, Known::Holder)
}

/// The name a row of states binds, and the fields it names.
fn row_binding<'a>(aggregate: Option<&'a Aggregate>, states: &[StatePat], scope: &mut Scope<'a>) {
    for state in states {
        if let Some(binding) = &state.binding {
            let names: Vec<&Ident> = states
                .iter()
                .filter(|s| s.binding.as_ref() == Some(binding))
                .map(|s| &s.name)
                .collect();
            scope.bind(binding.to_string(), bound(aggregate, &names));
        }
    }
}

struct Reader<'r, 'a> {
    values: &'r Values<'a>,
    block: usize,
    found: &'r mut Vec<Crossed>,
}

impl<'a> Reader<'_, 'a> {
    fn aggregate(&mut self, aggregate: &'a Aggregate) {
        for state in &aggregate.states {
            if let Some(invariant) = &state.invariant {
                let mut scope = Scope(Vec::new());
                for (field, ty) in state.fields.iter().flatten() {
                    scope.bind(field.to_string(), self.values.of(ty));
                }
                self.expr(&invariant.formula, &mut scope);
            }
        }
        for (states, measure) in aggregate.steps_left.iter().flatten() {
            let mut scope = Scope(Vec::new());
            row_binding(Some(aggregate), states, &mut scope);
            self.expr(measure, &mut scope);
        }
        for transition in &aggregate.transitions {
            let Some(keeps) = &transition.keeps else {
                continue;
            };
            let mut scope = Scope(Vec::new());
            row_binding(Some(aggregate), &transition.from, &mut scope);
            for target in &transition.to {
                let (binding, states): (&Option<Ident>, Vec<&Ident>) = match target {
                    Target::State(state) => (&state.binding, vec![&state.name]),
                    Target::Itself { binding, .. } => {
                        (binding, transition.from.iter().map(|s| &s.name).collect())
                    }
                };
                if let Some(binding) = binding {
                    // Bound in several targets, it names the fields they share.
                    let mut named = states;
                    for other in &transition.to {
                        match other {
                            Target::State(state) if state.binding.as_ref() == Some(binding) => {
                                named.push(&state.name);
                            }
                            Target::Itself {
                                binding: Some(b), ..
                            } if b == binding => {
                                named.extend(transition.from.iter().map(|s| &s.name));
                            }
                            Target::State(_) | Target::Itself { .. } => {}
                        }
                    }
                    scope.bind(binding.to_string(), bound(Some(aggregate), &named));
                }
            }
            self.expr(keeps, &mut scope);
        }
    }

    fn command(&mut self, command: &'a Command, aggregate: Option<&'a Aggregate>) {
        let fields: Vec<(&Ident, &Type)> = command.fields.iter().map(|(_, f, t)| (f, t)).collect();
        for arrow in &command.arrows {
            let mut scope = Scope(Vec::new());
            row_binding(aggregate, std::slice::from_ref(&arrow.from), &mut scope);
            for (_, value) in arrow.to.fields.iter().flatten() {
                self.expr(value, &mut scope);
            }
        }
        for (states, tree) in &command.decide {
            let mut scope = Scope(vec![("command".to_string(), Known::Holder(fields.clone()))]);
            row_binding(aggregate, states, &mut scope);
            self.tree(tree, &mut scope);
        }
    }

    fn tree(&mut self, tree: &'a Tree, scope: &mut Scope<'a>) {
        match tree {
            Tree::If {
                condition,
                then,
                otherwise,
            } => {
                self.expr(condition, scope);
                self.tree(then, scope);
                self.tree(otherwise, scope);
            }
            Tree::Match { on, arms } => {
                self.expr(on, scope);
                for (pat, arm) in arms {
                    let depth = scope.0.len();
                    scope.hide(pat);
                    self.tree(arm, scope);
                    scope.0.truncate(depth);
                }
            }
            Tree::Event(_, fields) | Tree::Reject(_, fields) => {
                for (_, value) in fields {
                    self.expr(value, scope);
                }
            }
            Tree::Nothing(_) => {}
        }
    }

    /// Reads a fact: an expression as `expr` reads one, where a `match` on what a table holds
    /// under a key, and the `match` of a walk of a whole table, bind the fields of the states they
    /// name, and a walk of a list the command carries binds its element by the type written; of
    /// the element, what it reads is a field the element has.
    fn fact(
        &mut self,
        expr: &'a Expr,
        scope: &mut Scope<'a>,
        tables: &[(&'a Ident, Option<&'a Aggregate>)],
        command: Option<&'a Command>,
    ) {
        let table = |expr: &Expr| -> Option<Option<&'a Aggregate>> {
            let Expr::Path(path) = expr else {
                return None;
            };
            let name = path.path.get_ident()?;
            tables
                .iter()
                .find(|(t, _)| *t == name)
                .map(|(_, aggregate)| *aggregate)
        };
        match expr {
            Expr::Match(matched) => {
                let by_key = match matched.expr.as_ref() {
                    Expr::MethodCall(call) if call.method == "get" => {
                        table(&call.receiver).map(|aggregate| (aggregate, call))
                    }
                    _ => None,
                };
                let Some((aggregate, call)) = by_key else {
                    self.expr(expr, scope);
                    return;
                };
                for argument in &call.args {
                    self.expr(argument, scope);
                }
                for arm in &matched.arms {
                    let depth = scope.0.len();
                    match crate::fact::found_or_none(quote::ToTokens::to_token_stream(&arm.pat)) {
                        Ok(found) => {
                            let states: Vec<StatePat> = found.into_iter().flatten().collect();
                            row_binding(aggregate, &states, scope);
                        }
                        Err(_) => scope.hide(&arm.pat),
                    }
                    self.fact(&arm.body, scope, tables, command);
                    scope.0.truncate(depth);
                }
            }
            Expr::MethodCall(call) => {
                let closure = match call.args.first() {
                    Some(Expr::Closure(closure)) if call.args.len() == 1 => closure,
                    _ => {
                        self.expr(expr, scope);
                        return;
                    }
                };
                if let Some(aggregate) = table(&call.receiver) {
                    // A walk of a whole table: its closure binds the aggregate, and its `match`
                    // each state's fields.
                    let Expr::Match(matched) = closure.body.as_ref() else {
                        self.expr(expr, scope);
                        return;
                    };
                    for arm in &matched.arms {
                        let depth = scope.0.len();
                        match crate::fact::states_of(quote::ToTokens::to_token_stream(&arm.pat)) {
                            Ok(states) => row_binding(aggregate, &states, scope),
                            Err(_) => scope.hide(&arm.pat),
                        }
                        self.fact(&arm.body, scope, tables, command);
                        scope.0.truncate(depth);
                    }
                    return;
                }
                self.call(call, scope);
                self.expr(&call.receiver, scope);
                self.list_walked(call, closure, command);
                let depth = scope.0.len();
                for input in &closure.inputs {
                    match input {
                        Pat::Type(typed) => match &*typed.pat {
                            Pat::Ident(ident) if ident.subpat.is_none() => {
                                scope.bind(ident.ident.to_string(), self.values.of(&typed.ty));
                            }
                            other => scope.hide(other),
                        },
                        other => scope.hide(other),
                    }
                }
                self.fact(&closure.body, scope, tables, command);
                scope.0.truncate(depth);
            }
            Expr::Binary(binary) => {
                self.fact(&binary.left, scope, tables, command);
                self.fact(&binary.right, scope, tables, command);
            }
            Expr::Unary(unary) => self.fact(&unary.expr, scope, tables, command),
            Expr::Paren(paren) => self.fact(&paren.expr, scope, tables, command),
            Expr::If(branch) => {
                self.fact(&branch.cond, scope, tables, command);
                match branch.then_branch.stmts.as_slice() {
                    [Stmt::Expr(tail, None)] => self.fact(tail, scope, tables, command),
                    _ => self.block(&branch.then_branch, scope),
                }
                if let Some((_, otherwise)) = &branch.else_branch {
                    self.fact(otherwise, scope, tables, command);
                }
            }
            Expr::Block(block) => match block.block.stmts.as_slice() {
                [Stmt::Expr(tail, None)] => self.fact(tail, scope, tables, command),
                _ => self.block(&block.block, scope),
            },
            other => self.expr(other, scope),
        }
    }

    /// What a walk of a list a fact makes reads of other blocks: it walks a field of the command
    /// that is a list of `value_objects!`, its closure names the type of that list's elements,
    /// and what it reads of an element is a field of it. Said where the types are known.
    fn list_walked(
        &mut self,
        call: &'a syn::ExprMethodCall,
        closure: &'a syn::ExprClosure,
        command: Option<&'a Command>,
    ) {
        let (Some(command), Expr::Field(field)) = (command, call.receiver.as_ref()) else {
            return;
        };
        let (Member::Named(name), Expr::Path(base)) = (&field.member, field.base.as_ref()) else {
            return;
        };
        if !base.path.is_ident("command") {
            return;
        }
        let Some((_, _, ty)) = command.fields.iter().find(|(_, f, _)| f == name) else {
            return;
        };
        let [Pat::Type(typed)] = closure.inputs.iter().collect::<Vec<_>>()[..] else {
            return;
        };
        let Pat::Ident(element) = typed.pat.as_ref() else {
            return;
        };
        let shown = |ty: &Type| quote::ToTokens::to_token_stream(ty).to_string();
        let method = &call.method;
        let at = |span: proc_macro2::Span, message: String| Crossed {
            block: self.block,
            at: span,
            message,
        };
        let list = match self.values.of(ty) {
            Known::Value(value) => self.values.get(value),
            Known::Holder(_) | Known::Integer(_) | Known::Unknown => None,
        };
        let held = match list {
            Some(Value::List { element, .. }) => element,
            Some(other) => {
                let found = at(
                    name.span(),
                    format!(
                        "`command.{name}.{method}` walks a list, and `{name}` of `{}` is `{}`, \
                         which `value_objects!` declares as no list: a fact walks a field of the \
                         command whose value is a list, `Lines(List<Line>, at most 8);`",
                        command.name,
                        name_of(other)
                    ),
                );
                self.found.push(found);
                return;
            }
            None => return,
        };
        if shown(held) != shown(&typed.ty) {
            let span = quote::ToTokens::to_token_stream(&typed.ty)
                .into_iter()
                .next()
                .map_or(element.ident.span(), |t| t.span());
            let found = at(
                span,
                format!(
                    "the closure of `command.{name}.{method}` binds a `{}`, and the elements of \
                     `{}` are `{}`: write `|{}: {}|`",
                    shown(&typed.ty),
                    shown(ty),
                    shown(held),
                    element.ident,
                    shown(held)
                ),
            );
            self.found.push(found);
            return;
        }
        let fields: Option<Vec<&Ident>> = match self.values.of(held) {
            Known::Value(value) => match self.values.get(value) {
                Some(Value::Record { fields, .. }) => {
                    Some(fields.iter().map(|(_, f, _)| f).collect())
                }
                Some(_) => Some(Vec::new()),
                None => None,
            },
            Known::Holder(_) | Known::Integer(_) | Known::Unknown => None,
        };
        let Some(fields) = fields else {
            return;
        };
        let mut wrong = None;
        element_fields(
            &quote::ToTokens::to_token_stream(&closure.body),
            &element.ident,
            &mut |field| {
                if wrong.is_none() && !fields.contains(&field) {
                    wrong = Some(field.clone());
                }
            },
        );
        if let Some(field) = wrong {
            let has = if fields.is_empty() {
                format!("a `{}` has no fields", shown(held))
            } else {
                format!(
                    "its fields are {}",
                    fields
                        .iter()
                        .map(|f| format!("`{f}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let found = at(
                field.span(),
                format!(
                    "the closure of `command.{name}.{method}` reads `{}.{field}`, and `{}` has no \
                     field `{field}`: {has}",
                    element.ident,
                    shown(held)
                ),
            );
            self.found.push(found);
        }
    }

    /// What an expression is known to be, without saying anything of it.
    fn known(&self, expr: &'a Expr, scope: &Scope<'a>) -> Known<'a> {
        match expr {
            Expr::Path(path) if path.qself.is_none() => {
                let segments: Vec<&Ident> = path.path.segments.iter().map(|s| &s.ident).collect();
                match segments[..] {
                    [name] => scope.get(&name.to_string()),
                    // A constant of a number, or a list's `EMPTY`.
                    [value, constant] => match self.values.get(value) {
                        Some(Value::Number(number))
                            if number.constants.iter().any(|(_, c, _)| c == constant) =>
                        {
                            Known::Value(value)
                        }
                        Some(Value::List { .. }) if constant == "EMPTY" => Known::Value(value),
                        Some(_) | None => Known::Unknown,
                    },
                    _ => Known::Unknown,
                }
            }
            Expr::Paren(paren) => self.known(&paren.expr, scope),
            Expr::Group(group) => self.known(&group.expr, scope),
            Expr::Field(field) => {
                let Member::Named(name) = &field.member else {
                    return Known::Unknown;
                };
                match self.known(&field.base, scope) {
                    Known::Holder(fields) => fields
                        .iter()
                        .find(|(f, _)| *f == name)
                        .map_or(Known::Unknown, |(_, ty)| self.values.of(ty)),
                    Known::Value(value) => match self.values.get(value) {
                        Some(Value::Record { fields, .. }) => fields
                            .iter()
                            .find(|(_, f, _)| f == name)
                            .map_or(Known::Unknown, |(_, _, ty)| self.values.of(ty)),
                        Some(_) | None => Known::Unknown,
                    },
                    Known::Integer(_) | Known::Unknown => Known::Unknown,
                }
            }
            Expr::MethodCall(call) => {
                let Known::Value(value) = self.known(&call.receiver, scope) else {
                    return Known::Unknown;
                };
                match self.values.get(value) {
                    Some(Value::Number(number)) => number
                        .operations
                        .iter()
                        .find(|o| o.name == call.method)
                        .map_or(Known::Unknown, |o| self.values.of(&o.gives)),
                    Some(Value::List { .. })
                        if call.method == "with"
                            || call.method == "without"
                            || call.method == "replacing" =>
                    {
                        Known::Value(value)
                    }
                    Some(Value::List { element, .. }) if call.method == "first" => {
                        self.values.of(element)
                    }
                    Some(Value::List { .. }) if call.method == "sum" => call
                        .args
                        .first()
                        .map_or(Known::Unknown, |start| self.known(start, scope)),
                    Some(_) | None => Known::Unknown,
                }
            }
            _ => Known::Unknown,
        }
    }

    /// Reads an expression and each one inside it, and says where an operation is called on a
    /// value that does not have it.
    fn expr(&mut self, expr: &'a Expr, scope: &mut Scope<'a>) {
        match expr {
            Expr::MethodCall(call) => {
                self.call(call, scope);
                self.expr(&call.receiver, scope);
                for arg in &call.args {
                    self.expr(arg, scope);
                }
            }
            Expr::Closure(closure) => {
                let depth = scope.0.len();
                for input in &closure.inputs {
                    match input {
                        Pat::Type(typed) => {
                            let known = self.values.of(&typed.ty);
                            match &*typed.pat {
                                Pat::Ident(ident) if ident.subpat.is_none() => {
                                    scope.bind(ident.ident.to_string(), known);
                                }
                                other => scope.hide(other),
                            }
                        }
                        other => scope.hide(other),
                    }
                }
                self.expr(&closure.body, scope);
                scope.0.truncate(depth);
            }
            Expr::Match(matched) => {
                self.expr(&matched.expr, scope);
                for arm in &matched.arms {
                    let depth = scope.0.len();
                    scope.hide(&arm.pat);
                    if let Some((_, guard)) = &arm.guard {
                        self.expr(guard, scope);
                    }
                    self.expr(&arm.body, scope);
                    scope.0.truncate(depth);
                }
            }
            Expr::Block(block) => self.block(&block.block, scope),
            Expr::If(branch) => {
                let depth = scope.0.len();
                self.expr(&branch.cond, scope);
                self.block(&branch.then_branch, scope);
                scope.0.truncate(depth);
                if let Some((_, otherwise)) = &branch.else_branch {
                    self.expr(otherwise, scope);
                }
            }
            Expr::Let(binding) => {
                self.expr(&binding.expr, scope);
                scope.hide(&binding.pat);
            }
            Expr::Binary(binary) => {
                self.expr(&binary.left, scope);
                self.expr(&binary.right, scope);
            }
            Expr::Unary(unary) => self.expr(&unary.expr, scope),
            Expr::Paren(paren) => self.expr(&paren.expr, scope),
            Expr::Group(group) => self.expr(&group.expr, scope),
            Expr::Field(field) => self.expr(&field.base, scope),
            Expr::Cast(cast) => self.expr(&cast.expr, scope),
            Expr::Reference(reference) => self.expr(&reference.expr, scope),
            Expr::Index(index) => {
                self.expr(&index.expr, scope);
                self.expr(&index.index, scope);
            }
            Expr::Call(call) => {
                self.expr(&call.func, scope);
                for arg in &call.args {
                    self.expr(arg, scope);
                }
            }
            Expr::Tuple(tuple) => tuple.elems.iter().for_each(|e| self.expr(e, scope)),
            Expr::Array(array) => array.elems.iter().for_each(|e| self.expr(e, scope)),
            Expr::Struct(strukt) => {
                for field in &strukt.fields {
                    self.expr(&field.expr, scope);
                }
                if let Some(rest) = &strukt.rest {
                    self.expr(rest, scope);
                }
            }
            _ => {}
        }
    }

    fn block(&mut self, block: &'a syn::Block, scope: &mut Scope<'a>) {
        let depth = scope.0.len();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(local) => {
                    if let Some(init) = &local.init {
                        self.expr(&init.expr, scope);
                    }
                    scope.hide(&local.pat);
                }
                Stmt::Expr(expr, _) => self.expr(expr, scope),
                Stmt::Item(_) | Stmt::Macro(_) => {}
            }
        }
        scope.0.truncate(depth);
    }

    /// Says whether the value a call is made on has the operation it calls.
    fn call(&mut self, call: &'a syn::ExprMethodCall, scope: &Scope<'a>) {
        let method = call.method.to_string();
        if method.starts_with("spec_") || EVERY_VALUE.contains(&method.as_str()) {
            return;
        }
        let receiver = written(&call.receiver);
        let message = match self.known(&call.receiver, scope) {
            Known::Value(name) => match self.values.get(name) {
                Some(value) => missing(self.values, value, &method, &receiver),
                None => None,
            },
            Known::Integer(number) => {
                let own = number.operations.iter().any(|o| o.name == call.method);
                (own && !of_an_integer(&method)).then(|| called_inside(number, &method, &receiver))
            }
            Known::Holder(_) | Known::Unknown => None,
        };
        if let Some(message) = message {
            self.found.push(Crossed {
                block: self.block,
                at: call.method.span(),
                message,
            });
        }
    }
}

/// The receiver as the author wrote it, when it is a name or a chain of fields; `..` otherwise.
fn written(expr: &Expr) -> String {
    match expr {
        Expr::Path(path) if path.qself.is_none() => path
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        Expr::Field(field) => match &field.member {
            Member::Named(name) => format!("{}.{name}", written(&field.base)),
            Member::Unnamed(index) => format!("{}.{}", written(&field.base), index.index),
        },
        Expr::Paren(paren) => written(&paren.expr),
        _ => "..".to_string(),
    }
}

/// `` `a`, `b` and `c` ``, or with `or`.
fn listed(names: &[String], or: bool) -> String {
    let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    let word = if or { "or" } else { "and" };
    match names.as_slice() {
        [] => "none".to_string(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} {word} {last}", init.join(", ")),
    }
}

/// How one more operation is declared, in the braces of a number.
fn declared_so(number: &str, holds: &str, method: &str) -> String {
    format!(
        "an operation of a value is declared in `value_objects!`, in the braces of its number, \
         with a doc comment: `{number}({holds}) {{ /// What it says. fn {method}(self) -> bool \
         {{ .. }} }}`, `-> bool` for a condition, `-> nat` for a measure, or a value of the block"
    )
}

/// What to write where `value` is asked `method`, which it does not have; `None` where it has it.
fn missing(values: &Values<'_>, value: &Value, method: &str, receiver: &str) -> Option<String> {
    match value {
        Value::Number(number) => {
            if number.operations.iter().any(|o| o.name == method) {
                return None;
            }
            let name = &number.name;
            let holds = &number.holds;
            let holds = quote::quote!(#holds).to_string();
            let has: Vec<String> = number
                .operations
                .iter()
                .map(|o| o.name.to_string())
                .collect();
            let has = if has.is_empty() {
                format!("`{name}` declares none")
            } else {
                format!("those of `{name}` are {}", listed(&has, false))
            };
            Some(format!(
                "`{receiver}` is of type `{name}`, and `{name}` has no operation `{method}`: {has}; \
                 {}",
                declared_so(&name.to_string(), &holds, method)
            ))
        }
        Value::Record { name, fields, .. } => {
            let held: Vec<String> = fields.iter().map(|(_, f, _)| f.to_string()).collect();
            // A number one of its fields holds, to show the declaration on: one that declares
            // operations first.
            let numbers: Vec<&Number> = fields
                .iter()
                .filter_map(|(_, _, ty)| match values.of(ty) {
                    Known::Value(field) => match values.get(field) {
                        Some(Value::Number(number)) => Some(&**number),
                        Some(_) | None => None,
                    },
                    Known::Holder(_) | Known::Integer(_) | Known::Unknown => None,
                })
                .collect();
            let number = numbers
                .iter()
                .find(|n| !n.operations.is_empty())
                .or(numbers.first());
            let declared = match number {
                Some(number) => {
                    let holds = &number.holds;
                    declared_so(
                        &number.name.to_string(),
                        &quote::quote!(#holds).to_string(),
                        method,
                    )
                }
                None => declared_so("Amount", "u64", method),
            };
            Some(format!(
                "`{receiver}` is of type `{name}`, a record of `value_objects!`, and a record has no \
                 operations, so no `{method}`: read one of its fields, {}, and ask an operation \
                 of the value it holds; {declared}",
                listed(&held, true),
            ))
        }
        Value::Choice { name, variants, .. } => {
            // What Verus may give an enum by its variants' names.
            let by_variant = variants.iter().any(|(_, v, _)| {
                let v = v.to_string();
                method == format!("is_{v}")
                    || method.starts_with(&format!("get_{v}"))
                    || method.starts_with(&format!("arrow_{v}"))
            });
            if by_variant {
                return None;
            }
            let first = variants
                .first()
                .map_or("..".to_string(), |(_, v, _)| v.to_string());
            Some(format!(
                "`{receiver}` is of type `{name}`, a choice of `value_objects!`, and a choice has no \
                 operations, so no `{method}`: compare it with one of its variants, `{receiver} \
                 == {name}::{first}`, or `match` it"
            ))
        }
        Value::Text { name, .. } => Some(format!(
            "`{receiver}` is of type `{name}`, a text, and a text has no operations, so no `{method}`: \
             a domain stores a text, copies it and compares it for equality (`{receiver} == ..`, \
             `!=`), and nothing looks into one, no length, no characters, nothing read in it; \
             what a decision needs to know of it, the command carries as a value of its own, a \
             choice or a number of `value_objects!`"
        )),
        Value::List {
            name,
            element,
            most,
            ..
        } => {
            if LIST.contains(&method) {
                return None;
            }
            let element = quote::quote!(#element).to_string();
            let one = element.to_lowercase();
            Some(format!(
                "`{receiver}` is of type `{name}`, a list of `{element}` that holds at most {most}, and \
                 a list has no operation `{method}`: a list is asked `is_empty()`, `is_full()`, \
                 `has({one})`, `all(|{one}: {element}| ..)`, `any(|{one}: {element}| ..)`, \
                 `sum(start, |total: .., {one}: {element}| ..)` and `count()` (a measure), gives \
                 one element with `first(|{one}: {element}| .., otherwise)`, the first that \
                 satisfies the condition or what the decision writes where none does, and \
                 grows with `with({one})` from `{name}::EMPTY`, loses elements with \
                 `without(|{one}: {element}| ..)` and has them replaced with \
                 `replacing(|{one}: {element}| .., |{one}: {element}| ..)`; nothing else looks \
                 into one, no element at a place, no last: ask what the decision needs \
                 with one of \
                 these, as in `{receiver}.all(|{one}: {element}| ..)`"
            ))
        }
    }
}

/// What to write where an operation of a number calls one of its operations on the number it
/// holds.
fn called_inside(number: &Number, method: &str, receiver: &str) -> String {
    let name = &number.name;
    let holds = &number.holds;
    let holds = quote::quote!(#holds).to_string();
    format!(
        "inside an operation of `{name}`, `{receiver}` stands for the `{holds}` it holds, and \
         `{method}` is an operation of `{name}`, not of the `{holds}`: an operation reads the \
         numbers it is given and calls no operation of a number; write what `{method}` says on \
         `{receiver}` itself, with the operators and the constants of `{name}`"
    )
}
