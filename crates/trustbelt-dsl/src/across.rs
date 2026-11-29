//! The names one block uses of another, read over every block of a crate together.
//!
//! A block is a procedural macro and sees only its own text: `command!` does not know the states
//! of its aggregate, `bounded_context!` the events of its commands, `scenario!` the actors, the
//! requests and the tables of its context. A name one of them uses and another declares, wrongly,
//! is found by the compiler, in its own words and often at another block, or by Verus. This reads
//! the blocks as their own parsers read them and says, at the line of the author's text, what is
//! wrong in the words of the blocks and what to write (the rule `known` of the tool). It reads
//! nothing a block does not hold, and finds nothing in a crate one of whose blocks does not parse:
//! the rule `unparsed` reports that block.

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use quote::{ToTokens, quote};
use syn::{Expr, Ident};

use crate::aggregate::Aggregate;
use crate::bounded_context::{
    ActorDecl, CommandDecl, ContextValue, Declaring, Held, Idle, Invariant, Kind, Part, Policies,
    Request, Said, SentBy, Table, Then, Wait,
};
use crate::command::Command;
use crate::document::Block;
use crate::read::Parsed;
use crate::scenario::{Ending, Given, Scenario};
use crate::state::{StateExpr, StatePat};

/// What is wrong between two blocks: the block it is found in (its place in the list given), the
/// author's text it is found at, and what to write.
#[derive(Debug, Clone)]
pub struct Crossed {
    pub block: usize,
    pub at: Span,
    pub message: String,
}

/// The reasons a command is put off, the frame's `policy::Deferral`. A test holds them to the
/// frame's enum.
pub const DEFERRALS: [&str; 2] = ["HotAggregate", "UnboundedFanOut"];

/// A part of the bounded context, or the block that declares it, with the block it stands in.
struct Piece<'a> {
    block: usize,
    commands: &'a [CommandDecl],
    requests: &'a [Request],
    waiting: &'a [Wait],
    idle: &'a [Idle],
    /// How each field of the entries is written, with its word: where `waiting` stands.
    said: &'a [Said],
    policies: &'a [Policies],
    invariants: &'a [Invariant],
}

/// The bounded context, read from the block that declares it and from each of its parts.
struct Context<'a> {
    block: usize,
    name: &'a Ident,
    tables: &'a [Table],
    actors: &'a [ActorDecl],
    pieces: Vec<Piece<'a>>,
}

impl Context<'_> {
    fn commands(&self) -> impl Iterator<Item = &CommandDecl> {
        self.pieces.iter().flat_map(|p| p.commands.iter())
    }

    fn command(&self, name: &Ident) -> Option<&CommandDecl> {
        self.commands().find(|c| c.name == *name)
    }

    fn table_of(&self, aggregate: &Ident) -> Option<&Table> {
        self.tables.iter().find(|t| t.aggregate == *aggregate)
    }

    fn table(&self, name: &Ident) -> Option<&Table> {
        self.tables.iter().find(|t| t.name == *name)
    }

    /// The key of a command, its name and the type of its table's keys: a command names its key
    /// by its name alone, and its table says the type.
    fn key_of<'b>(&'b self, routed: &'b CommandDecl) -> Option<(&'b Ident, &'b syn::Type)> {
        let ty = self.table(&routed.table)?.key.as_ref()?;
        Some((routed.key.as_ref()?, ty))
    }

    fn requests(&self) -> impl Iterator<Item = (&Ident, usize)> {
        self.pieces
            .iter()
            .flat_map(|p| p.requests.iter())
            .map(|request| (&request.name, request.types.len()))
    }

    fn waits(&self) -> impl Iterator<Item = &Wait> {
        self.pieces.iter().flat_map(|p| p.waiting.iter())
    }
}

/// Every block of the crate, as its parser reads it, with its place in the list.
struct Crate<'a> {
    blocks: &'a [Block],
    aggregates: Vec<(usize, Aggregate)>,
    commands: Vec<(usize, Command)>,
    scenarios: Vec<(usize, Scenario)>,
    /// The values the crate's `value_objects!` declare.
    values: Vec<crate::value_objects::Value>,
}

impl Crate<'_> {
    fn aggregate(&self, name: &Ident) -> Option<&Aggregate> {
        self.aggregates
            .iter()
            .map(|(_, a)| a)
            .find(|a| a.name == *name)
    }

    fn command(&self, name: &Ident) -> Option<&Command> {
        self.commands
            .iter()
            .map(|(_, c)| c)
            .find(|c| c.name == *name)
    }

    fn at(&self, block: usize) -> &str {
        &self.blocks[block].at
    }

    /// Where the `command!` of a command stands.
    fn command_at(&self, name: &Ident) -> &str {
        self.commands
            .iter()
            .find(|(_, c)| c.name == *name)
            .map_or("", |(block, _)| self.at(*block))
    }
}

/// The findings, each with the block it stands in; none when a block does not parse, and none in
/// a crate without a `bounded_context!`, as the rule `reached` reads it.
pub fn across(blocks: &[Block]) -> Vec<Crossed> {
    let mut read = Crate {
        blocks,
        aggregates: Vec::new(),
        commands: Vec::new(),
        scenarios: Vec::new(),
        values: Vec::new(),
    };
    let mut declaring: Option<(usize, Box<Declaring>)> = None;
    let mut parts: Vec<(usize, Box<Part>)> = Vec::new();
    for (at, block) in blocks.iter().enumerate() {
        let parsed = match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::ValueObjects(values) => values.map(|v| read.values.extend(v.items)),
            Parsed::Other => Ok(()),
            Parsed::Tie(tie) => tie.map(|_| ()),
            Parsed::Joins(joins) => joins.map(|_| ()),
            Parsed::Aggregate(aggregate) => aggregate.map(|a| read.aggregates.push((at, *a))),
            Parsed::Command(command) => command.map(|c| read.commands.push((at, *c))),
            Parsed::Scenario(scenario) => scenario.map(|s| read.scenarios.push((at, *s))),
            Parsed::Declaring { read: whole, .. } => whole.map(|d| {
                if declaring.is_none() {
                    declaring = Some((at, d));
                }
            }),
            Parsed::Part { read: whole, .. } => whole.map(|p| parts.push((at, p))),
            // The form only the blocks write, which the rule `blocks` refuses.
            Parsed::Gathered(_) => Ok(()),
            Parsed::Headless(error) => Err(error),
        };
        if parsed.is_err() {
            return Vec::new();
        }
    }
    let context = declaring.as_ref().map(|(at, d)| {
        let mut pieces = vec![Piece {
            block: *at,
            commands: &d.entries.commands,
            requests: &d.entries.requests,
            waiting: &d.entries.waiting,
            idle: &d.entries.idle,
            said: &d.entries.said,
            policies: &d.entries.policies,
            invariants: &d.entries.invariants,
        }];
        for (block, part) in parts.iter().filter(|(_, p)| p.of == d.name) {
            pieces.push(Piece {
                block: *block,
                commands: &part.entries.commands,
                requests: &part.entries.requests,
                waiting: &part.entries.waiting,
                idle: &part.entries.idle,
                said: &part.entries.said,
                policies: &part.entries.policies,
                invariants: &part.entries.invariants,
            });
        }
        Context {
            block: *at,
            name: &d.name,
            tables: &d.tables,
            actors: &d.actors,
            pieces,
        }
    });
    // A crate without a bounded context is no domain yet, and is read as `reached` reads it.
    let Some(context) = &context else {
        return Vec::new();
    };
    let mut found = Findings(Vec::new());
    field_types(&read, context, &mut found);
    commands_and_aggregates(&read, &mut found);
    for (block, command) in &read.commands {
        if let Some(aggregate) = read.aggregate(&command.aggregate) {
            let met = initial_met(&read, context, aggregate);
            states_of_a_command(*block, command, aggregate, met, &mut found);
            arrows_are_ways(&read, *block, command, aggregate, &mut found);
        }
    }
    tables_and_routes(&read, context, &mut found);
    policies(&read, context, &mut found);
    context_entries(&read, context, &mut found);
    permits_read(&read, context, &mut found);
    fields_from_facts(&read, context, &mut found);
    // A part of another context is not joined, and the rows it holds are not read: the rule
    // `parts` reports it.
    if parts
        .iter()
        .all(|(_, part)| declaring.as_ref().is_some_and(|(_, d)| part.of == d.name))
    {
        every_state_waits(&read, context, &mut found);
    }
    for (block, scenario) in &read.scenarios {
        scenario_names(&read, context, *block, scenario, &mut found);
    }
    found.0
}

struct Findings(Vec<Crossed>);

impl Findings {
    fn at(&mut self, block: usize, span: Span, message: String) {
        self.0.push(Crossed {
            block,
            at: span,
            message,
        });
    }
}

/// `` `A`, `B` and `C` ``.
fn listed<T: std::fmt::Display>(names: impl IntoIterator<Item = T>) -> String {
    let names: Vec<String> = names.into_iter().map(|n| format!("`{n}`")).collect();
    match names.as_slice() {
        [] => "none".to_string(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// The names of the fields written in braces, `{ a: x, b }`, at the top of the group: each piece
/// between commas, by its first name. `None` when the tokens are not one group in braces.
fn braced_fields(tokens: &TokenStream) -> Option<Vec<Ident>> {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let group = trees.iter().rev().find_map(|tree| match tree {
        TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => Some(group.clone()),
        TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
            None
        }
    })?;
    Some(field_names(&group.stream()))
}

/// The first name of each piece between the commas of a stream: the fields a value names, `a: x,
/// b`. `..` names none.
fn field_names(stream: &TokenStream) -> Vec<Ident> {
    let mut out = Vec::new();
    let mut first = true;
    for tree in stream.clone() {
        match &tree {
            TokenTree::Punct(p) if p.as_char() == ',' => first = true,
            TokenTree::Ident(ident) if first => {
                out.push(ident.clone());
                first = false;
            }
            TokenTree::Ident(_)
            | TokenTree::Punct(_)
            | TokenTree::Group(_)
            | TokenTree::Literal(_) => {
                first = false;
            }
        }
    }
    out
}

/// How many values a group in parentheses holds, `(a, b)`: the pieces between its commas.
pub(crate) fn arguments(tokens: &TokenStream) -> usize {
    let stream = match tokens.clone().into_iter().collect::<Vec<_>>().as_slice() {
        [TokenTree::Group(group)] if group.delimiter() == Delimiter::Parenthesis => group.stream(),
        _ => tokens.clone(),
    };
    let mut count = 0;
    let mut piece = false;
    for tree in stream {
        match &tree {
            TokenTree::Punct(p) if p.as_char() == ',' => {
                count += usize::from(piece);
                piece = false;
            }
            TokenTree::Punct(_)
            | TokenTree::Ident(_)
            | TokenTree::Group(_)
            | TokenTree::Literal(_) => {
                piece = true;
            }
        }
    }
    count + usize::from(piece)
}

/// The fields of the state of this name, `None` for a state that holds nothing; `Err` for no
/// state of that name.
fn held_by<'a>(
    aggregate: &'a Aggregate,
    state: &Ident,
) -> Result<Option<&'a [(Ident, syn::Type)]>, ()> {
    aggregate
        .states
        .iter()
        .find(|s| s.name == *state)
        .map(|s| s.fields.as_deref())
        .ok_or(())
}

/// How the states of an aggregate are written in a pattern where nothing of them is read, for the
/// messages: `NotPlaced`, `Open`, `Paid`.
fn patterns_of(aggregate: &Aggregate) -> String {
    listed(aggregate.states.iter().map(|s| s.name.to_string()))
}

/// A state as a value, written with its fields, for the messages: `Open { buyer: .., attempts: .. }`.
fn value_of(state: &Ident, fields: Option<&[(Ident, syn::Type)]>) -> String {
    match fields {
        Some(fields) => format!(
            "{state} {{ {} }}",
            fields
                .iter()
                .map(|(f, _)| format!("{f}: .."))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        None => state.to_string(),
    }
}

/// What is wrong with a state as a pattern names it: a state the aggregate does not have, or one
/// that holds nothing with a binding. `where_` names the place, for the message: "`decide` of
/// `Cancel`".
fn pattern_refused(aggregate: &Aggregate, state: &StatePat, where_: &str) -> Option<String> {
    let name = &state.name;
    let Ok(fields) = held_by(aggregate, name) else {
        return Some(format!(
            "{where_} names `{name}`, and `{}` has no state `{name}`: its states are {}; write one \
             of them, or declare `{name}` in `aggregate!` `{}`",
            aggregate.name,
            patterns_of(aggregate),
            aggregate.name
        ));
    };
    if aggregate.one_state {
        return None;
    }
    match (fields, &state.binding) {
        (None, Some(_)) => Some(format!(
            "{where_} writes `{name}` with a binding, and `{name}` of `{}` holds nothing: write \
             `{name}`",
            aggregate.name
        )),
        (Some(_), Some(_)) | (None, None) | (Some(_), None) => None,
    }
}

/// What is wrong with a state as a value writes it: a state the aggregate does not have, or the
/// fields written not the fields it holds.
pub(crate) fn value_refused(
    aggregate: &Aggregate,
    value: &StateExpr,
    where_: &str,
) -> Option<(Span, String)> {
    let name = &value.name;
    if let Some(written) = &value.aggregate
        && *written != aggregate.name
    {
        return Some((
            written.span(),
            format!(
                "{where_} writes a state of `{written}`, and holds `{}` there: write a state of \
                 `{}`, one of {}, as `{}::{}`",
                aggregate.name,
                aggregate.name,
                listed(aggregate.states.iter().map(|s| &s.name)),
                aggregate.name,
                aggregate
                    .states
                    .first()
                    .map(|s| s.name.to_string())
                    .unwrap_or_default()
            ),
        ));
    }
    let Ok(fields) = held_by(aggregate, name) else {
        return Some((
            name.span(),
            format!(
                "{where_} writes `{name}`, and `{}` has no state `{name}`: its states are {}",
                aggregate.name,
                listed(aggregate.states.iter().map(|s| &s.name))
            ),
        ));
    };
    let written: Option<Vec<&Ident>> = value
        .fields
        .as_ref()
        .map(|f| f.iter().map(|(f, _)| f).collect());
    match (fields, written) {
        (None, None) => None,
        (None, Some(_)) => Some((
            name.span(),
            format!(
                "{where_} writes `{name}` with fields, and `{name}` of `{}` holds nothing: write \
                 `{name}`",
                aggregate.name
            ),
        )),
        (Some(fields), None) => Some((
            name.span(),
            format!(
                "{where_} writes `{name}` alone, and `{name}` of `{}` holds {}: a value of it \
                 gives each, `{}`",
                aggregate.name,
                listed(fields.iter().map(|(f, _)| f)),
                value_of(name, Some(fields))
            ),
        )),
        (Some(fields), Some(written)) => {
            let missing: Vec<&Ident> = fields
                .iter()
                .map(|(f, _)| f)
                .filter(|f| !written.contains(f))
                .collect();
            let unknown: Vec<&&Ident> = written
                .iter()
                .filter(|w| !fields.iter().any(|(f, _)| f == **w))
                .collect();
            if let Some(field) = unknown.first() {
                return Some((
                    field.span(),
                    format!(
                        "{where_} gives `{name}` a field `{field}`, and `{name}` of `{}` holds no \
                         `{field}`: it holds {}, `{}`",
                        aggregate.name,
                        listed(fields.iter().map(|(f, _)| f)),
                        value_of(name, Some(fields))
                    ),
                ));
            }
            // `..before` keeps every field not written, and something.
            if let Some(before) = &value.before {
                return missing.is_empty().then(|| {
                    (
                        before.span(),
                        format!(
                            "{where_} writes every field of `{name}` beside `..before`, which then \
                             keeps nothing: delete `..before`"
                        ),
                    )
                });
            }
            (!missing.is_empty()).then(|| {
                (
                    name.span(),
                    format!(
                        "{where_} writes `{name}` without {}, which `{name}` of `{}` holds: a \
                         value of it gives each of its fields, `{}`",
                        listed(&missing),
                        aggregate.name,
                        value_of(name, Some(fields))
                    ),
                )
            })
        }
    }
}

/// What is wrong with the fields a row reads through the name it binds: a field one of its states
/// does not hold, or holds with another type than another of them. `body` is what the row says.
fn reads_refused(
    aggregate: &Aggregate,
    states: &[StatePat],
    body: &TokenStream,
    where_: &str,
) -> Option<(Span, String)> {
    let bound = states.iter().find_map(StatePat::bound)?;
    let mut reads = Vec::new();
    crate::aggregate::field_reads(body, &bound, &mut reads);
    for field in reads.into_iter().flatten() {
        let mut first: Option<(&Ident, String)> = None;
        for state in states {
            let Ok(fields) = held_by(aggregate, &state.name) else {
                return None;
            };
            let held = fields
                .and_then(|fields| fields.iter().find(|(f, _)| *f == field))
                .map(|(_, ty)| quote! { #ty }.to_string());
            let several = if states.len() > 1 {
                format!(
                    "; a row of several states reads only fields each of them holds with one type: \
                     give `{}` a row of its own",
                    state.name
                )
            } else {
                String::new()
            };
            let Some(ty) = held else {
                let holds = match fields {
                    Some(fields) => format!("it holds {}", listed(fields.iter().map(|(f, _)| f))),
                    None => "it holds nothing".to_string(),
                };
                return Some((
                    field.span(),
                    format!(
                        "{where_} reads `{bound}.{field}`, and `{}` of `{}` holds no `{field}`: \
                         {holds}{several}",
                        state.name, aggregate.name
                    ),
                ));
            };
            match &first {
                Some((other, held)) if *held != ty => {
                    return Some((
                        field.span(),
                        format!(
                            "{where_} reads `{bound}.{field}`, which `{other}` holds as `{held}` \
                             and `{}` as `{ty}`{several}",
                            state.name
                        ),
                    ));
                }
                Some(_) => {}
                None => first = Some((&state.name, ty)),
            }
        }
    }
    None
}

/// The type of each field of a state, a command, an event and an error is a value: not an
/// aggregate, a command or the bounded context of the crate, which a value would carry whole as a
/// claim nothing checks. Another crate's values come by imports the blocks do not read, so a type
/// is refused only where it names a block of this crate.
fn field_types(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let blocks: Vec<(&Ident, &str)> = read
        .aggregates
        .iter()
        .map(|(_, a)| (&a.name, "an aggregate"))
        .chain(read.commands.iter().map(|(_, c)| (&c.name, "a command")))
        .chain(std::iter::once((context.name, "the bounded context")))
        .collect();
    let mut check = |block: usize, field: &Ident, ty: &syn::Type, of: String| {
        let named = ty
            .to_token_stream()
            .into_iter()
            .find_map(|tree| match tree {
                proc_macro2::TokenTree::Ident(word) => {
                    blocks.iter().find(|(name, _)| **name == word).copied()
                }
                proc_macro2::TokenTree::Group(_)
                | proc_macro2::TokenTree::Punct(_)
                | proc_macro2::TokenTree::Literal(_) => None,
            });
        if let Some((name, what)) = named {
            found.at(
                block,
                field.span(),
                format!(
                    "the field `{field}` of {of} is of type `{name}`, {what} of this crate: a field \
                     holds a value of `value_objects!`, never a block whole, which nothing would \
                     check; carry what is needed of it as a value (its key, as `member: MemberId`), \
                     and let the command read the aggregate where it meets it, or in a fact"
                ),
            );
        }
    };
    for (block, aggregate) in &read.aggregates {
        for state in &aggregate.states {
            for (field, ty) in state.fields.iter().flatten() {
                check(
                    *block,
                    field,
                    ty,
                    format!("the state `{}` of `{}`", state.name, aggregate.name),
                );
            }
        }
    }
    for (block, command) in &read.commands {
        for (_, field, ty) in &command.fields {
            check(*block, field, ty, format!("the command `{}`", command.name));
        }
        let mut events: Vec<&Ident> = Vec::new();
        for arrow in &command.arrows {
            if events.contains(&&arrow.event) {
                continue;
            }
            events.push(&arrow.event);
            for (field, ty) in &arrow.fields {
                check(
                    *block,
                    field,
                    ty,
                    format!("the event `{}` of `{}`", arrow.event, command.name),
                );
            }
        }
        for (_, error, fields) in &command.errors {
            for (field, ty) in fields {
                check(
                    *block,
                    field,
                    ty,
                    format!("the error `{error}` of `{}`", command.name),
                );
            }
        }
    }
}

/// The names Rust and the frame give a type a field may be written with around a value: none of
/// them is a value of the domain, and the compiler and the other rules judge them.
const NOT_VALUES: [&str; 9] = [
    "Self", "Option", "Seq", "Map", "Set", "Vec", "Box", "String", "Text",
];

/// Each field of a block whose type names a value no `value_objects!` declares, neither one of
/// the crate's nor one of the crates of shared values it depends on (`shared`, their names): the
/// compiler would say only that it cannot find the type, at the field. A type written with a path
/// (`values::Money`) names where it stands, and the compiler judges it; so does a type of a word
/// written small (`u64`), which the block refuses as bare. None when a block does not parse.
pub fn undeclared_types(blocks: &[Block], shared: &[String]) -> Vec<Crossed> {
    let mut values: Vec<String> = shared.to_vec();
    let mut blocks_named: Vec<String> = Vec::new();
    let mut fields: Vec<(usize, &Ident, &syn::Type, String)> = Vec::new();
    let mut read_values = Vec::new();
    let mut aggregates = Vec::new();
    let mut commands = Vec::new();
    for (at, block) in blocks.iter().enumerate() {
        match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::ValueObjects(Ok(read)) => read_values.push((at, read)),
            Parsed::Aggregate(Ok(aggregate)) => aggregates.push((at, aggregate)),
            Parsed::Command(Ok(command)) => commands.push((at, command)),
            Parsed::Declaring {
                name, read: Ok(_), ..
            } => blocks_named.push(name.to_string()),
            Parsed::Part { read: Ok(_), .. }
            | Parsed::Scenario(Ok(_))
            | Parsed::Other
            | Parsed::Tie(Ok(_))
            | Parsed::Joins(Ok(_)) => {}
            Parsed::Tie(Err(_)) | Parsed::Joins(Err(_)) => return Vec::new(),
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
    for (at, read) in &read_values {
        for value in &read.items {
            let name = match value {
                crate::value_objects::Value::Number(number) => &number.name,
                crate::value_objects::Value::Choice { name, variants, .. } => {
                    for (_, variant, carried) in variants {
                        for (field, ty) in carried {
                            fields.push((
                                *at,
                                field,
                                ty,
                                format!("the variant `{variant}` of the value `{name}`"),
                            ));
                        }
                    }
                    name
                }
                crate::value_objects::Value::Record {
                    name, fields: held, ..
                } => {
                    for (_, field, ty) in held {
                        fields.push((*at, field, ty, format!("the value `{name}`")));
                    }
                    name
                }
                crate::value_objects::Value::Text { name, .. }
                | crate::value_objects::Value::List { name, .. } => name,
            };
            values.push(name.to_string());
        }
    }
    for (at, aggregate) in &aggregates {
        blocks_named.push(aggregate.name.to_string());
        for state in &aggregate.states {
            for (field, ty) in state.fields.iter().flatten() {
                fields.push((
                    *at,
                    field,
                    ty,
                    format!("the state `{}` of `{}`", state.name, aggregate.name),
                ));
            }
        }
    }
    for (at, command) in &commands {
        blocks_named.push(command.name.to_string());
        for (_, field, ty) in &command.fields {
            fields.push((*at, field, ty, format!("the command `{}`", command.name)));
        }
        for arrow in &command.arrows {
            for (field, ty) in &arrow.fields {
                fields.push((
                    *at,
                    field,
                    ty,
                    format!("the event `{}` of `{}`", arrow.event, command.name),
                ));
            }
        }
        for (_, error, carried) in &command.errors {
            for (field, ty) in carried {
                fields.push((
                    *at,
                    field,
                    ty,
                    format!("the error `{error}` of `{}`", command.name),
                ));
            }
        }
    }
    let mut found = Findings(Vec::new());
    let mut seen: Vec<(usize, String)> = Vec::new();
    for (block, field, ty, of) in fields {
        let mut named = Vec::new();
        single_names(ty, &mut named);
        for word in named {
            let written = word.to_string();
            if values.contains(&written)
                || blocks_named.contains(&written)
                || NOT_VALUES.contains(&written.as_str())
                || !written.starts_with(|c: char| c.is_ascii_uppercase())
            {
                continue;
            }
            // An event written in several arrows is one event.
            let place = (block, format!("{of} {field}"));
            if seen.contains(&place) {
                continue;
            }
            seen.push(place);
            found.at(
                block,
                word.span(),
                undeclared_type(field, &of, &written, &values),
            );
        }
    }
    found.0
}

/// The names a type is written with, each a path of one word (`Paise`, and `PersonId` of
/// `Option<PersonId>`); a path of several words names where it stands, and is passed over.
fn single_names<'a>(ty: &'a syn::Type, out: &mut Vec<&'a Ident>) {
    let syn::Type::Path(path) = ty else {
        return;
    };
    if path.qself.is_some() || path.path.segments.len() != 1 || path.path.leading_colon.is_some() {
        return;
    }
    let segment = &path.path.segments[0];
    out.push(&segment.ident);
    if let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments {
        for argument in &arguments.args {
            if let syn::GenericArgument::Type(inner) = argument {
                single_names(inner, out);
            }
        }
    }
}

/// What to write for a field of a type no `value_objects!` declares: declare it, in one of the
/// forms of a value, or write a value declared, the nearest first.
fn undeclared_type(field: &Ident, of: &str, written: &str, values: &[String]) -> String {
    let small = written.to_lowercase();
    let near: Vec<&String> = values
        .iter()
        .filter(|value| {
            let value = value.to_lowercase();
            value.len() > 2 && (small.contains(&value) || value.contains(&small))
        })
        .collect();
    let mut sorted: Vec<&String> = values.iter().collect();
    sorted.sort();
    sorted.dedup();
    let declared = if let Some(first) = near.first() {
        format!("; or, if you meant the value `{first}`, write `{field}: {first}`")
    } else if sorted.is_empty() {
        String::new()
    } else if sorted.len() <= 12 {
        format!("; or write one of the values declared: {}", listed(sorted))
    } else {
        "; or write a value `value_objects!` declares".to_string()
    };
    format!(
        "the field `{field}` of {of} is of type `{written}`, which no `value_objects!` of this \
         crate declares, nor a crate of shared values it depends on: a field holds a value of the \
         domain. Declare `{written}` in `value_objects!`, as a choice (`{written} {{ Succeeded, \
         Failed }}`), a number (`{written}(u64);`) or a record (`{written} {{ amount: Paise }}`), \
         with a doc comment{declared}"
    )
}

/// Each command and the aggregate it changes: the aggregate is an `aggregate!` of the crate and
/// names the command in `handles`; each command `handles` names is a `command!` of the crate that
/// changes it.
fn commands_and_aggregates(read: &Crate<'_>, found: &mut Findings) {
    let aggregates = || listed(read.aggregates.iter().map(|(_, a)| &a.name));
    for (block, command) in &read.commands {
        let (name, changed) = (&command.name, &command.aggregate);
        match read.aggregate(changed) {
            None => found.at(
                *block,
                changed.span(),
                format!(
                    "`{name}` changes `{changed}`, and no `aggregate!` of this crate is `{changed}`: \
                     a command changes one aggregate of the crate, one of {}; write it after \
                     `changes`, as in `{name} {{ .. }} changes {};`",
                    aggregates(),
                    read.aggregates
                        .first()
                        .map(|(_, a)| a.name.to_string())
                        .unwrap_or_else(|| "Order".to_string())
                ),
            ),
            Some(aggregate) if !aggregate.commands.contains(name) => {
                let at = read
                    .aggregates
                    .iter()
                    .find(|(_, a)| a.name == *changed)
                    .map(|(b, _)| read.at(*b))
                    .unwrap_or_default();
                let mut handles: Vec<String> =
                    aggregate.commands.iter().map(ToString::to_string).collect();
                handles.push(name.to_string());
                found.at(
                    *block,
                    changed.span(),
                    format!(
                        "`{name}` changes `{changed}`, and `{changed}` does not name it in \
                         `handles` (`aggregate!` at {at}): an aggregate names every command that \
                         changes it, and its events are theirs; write `handles: {},`",
                        handles.join(", ")
                    ),
                );
            }
            Some(_) => {}
        }
    }
    for (block, aggregate) in &read.aggregates {
        for handled in &aggregate.commands {
            match read.command(handled) {
                None => found.at(
                    *block,
                    handled.span(),
                    format!(
                        "`{}` names `{handled}` in `handles`, and no `command!` of this crate is \
                         `{handled}`: write the command, `command! {{ /// What it does.\n    \
                         {handled} {{ .. }} changes {}; .. }}`, or take it out of `handles`",
                        aggregate.name, aggregate.name
                    ),
                ),
                // One that changes no aggregate of the crate is refused at its `changes`.
                Some(command)
                    if command.aggregate != aggregate.name
                        && read.aggregate(&command.aggregate).is_some() =>
                {
                    found.at(
                    *block,
                    handled.span(),
                    format!(
                        "`{}` names `{handled}` in `handles`, and `{handled}` changes `{}`: take it \
                         out of `handles` of `{}`, or write `{handled} {{ .. }} changes {};`",
                        aggregate.name, command.aggregate, aggregate.name, aggregate.name
                    ),
                    );
                }
                Some(_) => {}
            }
        }
    }
}

/// The states a command names of its aggregate: `decide` names each once, and each state of
/// `decide`, of an arrow and of an example is one the aggregate has, written as it holds; and a
/// row reads, through the name it binds, only the fields its states hold.
fn states_of_a_command(
    block: usize,
    command: &Command,
    aggregate: &Aggregate,
    initial_met: bool,
    found: &mut Findings,
) {
    let name = &command.name;
    let decide = format!("`decide` of `{name}`");
    for (states, tree) in &command.decide {
        for state in states {
            if let Some(message) = pattern_refused(aggregate, state, &decide) {
                found.at(block, state.name.span(), message);
            }
        }
        if let Some((at, message)) = reads_refused(aggregate, states, &tree.tokens(), &decide) {
            found.at(block, at, message);
        }
        command_reads(block, command, &tree.tokens(), "`decide`", found);
    }
    // A command that creates is decided in one state, the one `initial` gives; the block refuses
    // any other row.
    if command.creates {
        let initial = &aggregate.initial.name;
        if let Some((states, _)) = command.decide.first()
            && let Some(state) = states.first()
            && state.name != *initial
            && held_by(aggregate, &state.name).is_ok()
        {
            found.at(
                block,
                state.name.span(),
                format!(
                    "{decide} names `{}`, and `{name}` creates `{}`, whose state before anything \
                     happened to it is `{initial}` (`initial`): the frame decides a command that \
                     creates only there, where no `{}` stands under its key yet; write the row of \
                     `{initial}`, `{initial} => ..`, its arrows from `{initial}` and its examples \
                     `given {initial}`",
                    state.name, aggregate.name, aggregate.name
                ),
            );
        }
        return arrows_and_examples(block, command, aggregate, found);
    }
    // A command that changes is decided only on an aggregate that stands under its key; where
    // none stands in the initial state, the block writes its arm, and `decide`, the arrows and the
    // examples name it nowhere.
    let initial = &aggregate.initial.name;
    if !initial_met {
        never_initial(block, command, aggregate, found);
    }
    let named: Vec<&Ident> = command
        .decide
        .iter()
        .flat_map(|(s, _)| s.iter().map(|p| &p.name))
        .collect();
    let at = command
        .decide
        .first()
        .and_then(|(states, _)| states.first())
        .map_or(command.name.span(), |p| p.name.span());
    for state in &aggregate.states {
        if !named.contains(&&state.name) && (initial_met || state.name != *initial) {
            let written = state.name.to_string();
            let several = match aggregate
                .states
                .iter()
                .find(|s| s.name != state.name && (initial_met || s.name != *initial))
            {
                Some(other) => {
                    let other = other.name.to_string();
                    format!(
                        ", or name it in a row of several states, `{other} | {written} => nothing,`"
                    )
                }
                None => String::new(),
            };
            found.at(
                block,
                at,
                format!(
                    "{decide} says nothing of `{}`, a state of `{}`: the decision is written for \
                     every state, so write a row for it, `{written} => nothing,`{several}",
                    state.name, aggregate.name
                ),
            );
        }
    }
    arrows_and_examples(block, command, aggregate, found);
}

/// Whether a command that changes `aggregate` can meet it in its initial state: where it has one
/// state, where the context holds it alone (it starts at its initial value), or where an arrow of
/// a command leads to the initial state, so that an aggregate stored under a key stands in it.
fn initial_met(read: &Crate<'_>, context: &Context<'_>, aggregate: &Aggregate) -> bool {
    let initial = &aggregate.initial.name;
    aggregate.one_state
        || aggregate.states.len() < 2
        || context
            .table_of(&aggregate.name)
            .is_some_and(|table| table.key.is_none())
        || read.commands.iter().any(|(_, c)| {
            c.aggregate == aggregate.name && c.arrows.iter().any(|a| a.to.name == *initial)
        })
}

/// Refuses, in a command that changes an aggregate never met in its initial state, a row of
/// `decide`, an arrow and an example that name that state: the frame rejects the command where
/// nothing stands under its key, and no arrow leads back to the initial state.
fn never_initial(block: usize, command: &Command, aggregate: &Aggregate, found: &mut Findings) {
    let (name, initial) = (&command.name, &aggregate.initial.name);
    let why = format!(
        "`{name}` changes `{}`, and the frame rejects it where no `{}` stands under its key; \
         one that stands there is never in `{initial}`, the state `initial` gives, since no arrow \
         leads back to it",
        aggregate.name, aggregate.name
    );
    for (states, tree) in &command.decide {
        let Some(state) = states.iter().find(|p| p.name == *initial) else {
            continue;
        };
        let rest: Vec<String> = states
            .iter()
            .filter(|p| p.name != *initial)
            .map(|p| match &p.binding {
                Some(bound) => format!("{}({bound})", p.name),
                None => p.name.to_string(),
            })
            .collect();
        let write = if rest.is_empty() {
            "delete the row; the block writes the arm of the initial state, which is never read"
                .to_string()
        } else {
            let body = tree.tokens().to_string();
            let body = if body.is_empty() {
                "nothing".to_string()
            } else if body.len() > 40 {
                "..".to_string()
            } else {
                body
            };
            format!(
                "delete `{initial}` from this row, `{} => {body},`; the block writes the arm of \
                 the initial state, which is never read",
                rest.join(" | ")
            )
        };
        found.at(
            block,
            state.name.span(),
            format!("`decide` of `{name}` names `{initial}`: {why}; {write}"),
        );
    }
    for arrow in &command.arrows {
        if arrow.from.name == *initial {
            found.at(
                block,
                arrow.from.name.span(),
                format!(
                    "the arrow of `{}` starts from `{initial}`: {why}; start it from a state an \
                     aggregate stands in, or let a command that `creates` `{}` give it",
                    arrow.event, aggregate.name
                ),
            );
        }
    }
    for example in &command.examples {
        if example.aggregate.name == *initial {
            found.at(
                block,
                example.aggregate.name.span(),
                format!(
                    "the example of `{}` is given `{initial}`: {why}; give it a state an \
                     aggregate stands in",
                    example.name
                ),
            );
        }
    }
}

/// The states the arrows and the examples of a command name of its aggregate, and the fields of
/// the command each example writes.
fn arrows_and_examples(
    block: usize,
    command: &Command,
    aggregate: &Aggregate,
    found: &mut Findings,
) {
    for arrow in &command.arrows {
        let where_ = format!("the arrow of `{}`", arrow.event);
        if let Some(message) = pattern_refused(aggregate, &arrow.from, &where_) {
            found.at(block, arrow.from.name.span(), message);
        }
        if let Some((at, message)) = value_refused(aggregate, &arrow.to, &where_) {
            found.at(block, at, message);
        }
        let read = arrow.to.tokens();
        if let Some((at, message)) =
            reads_refused(aggregate, std::slice::from_ref(&arrow.from), &read, &where_)
        {
            found.at(block, at, message);
        }
    }
    for example in &command.examples {
        let where_ = format!("the example of `{}`", example.name);
        if let Some((at, message)) = value_refused(aggregate, &example.aggregate, &where_) {
            found.at(block, at, message);
        }
        let fields = braced_fields(&example.command.to_token_stream()).unwrap_or_default();
        command_fields(
            block,
            command,
            &fields,
            &example.command.to_token_stream(),
            &where_,
            found,
        );
    }
}

/// What is wrong with the fields a command is written with, `Cancel { by: BuyerId(1) }`: a field
/// the command does not have, or one of its fields left out.
fn command_fields(
    block: usize,
    command: &Command,
    written: &[Ident],
    tokens: &TokenStream,
    where_: &str,
    found: &mut Findings,
) {
    let name = &command.name;
    let fields: Vec<&Ident> = command.fields.iter().map(|(_, f, _)| f).collect();
    let shown = format!(
        "`{name} {{ {} }}`",
        fields
            .iter()
            .map(|f| format!("{f}: .."))
            .collect::<Vec<_>>()
            .join(", ")
    );
    if let Some(unknown) = written.iter().find(|w| !fields.contains(w)) {
        found.at(
            block,
            unknown.span(),
            format!(
                "{where_} gives `{name}` a field `{unknown}`, and the command `{name}` has no \
                 `{unknown}`: its fields are {}, {shown}",
                listed(&fields)
            ),
        );
        return;
    }
    let missing: Vec<&&Ident> = fields.iter().filter(|f| !written.contains(f)).collect();
    if !missing.is_empty() {
        let at = tokens
            .clone()
            .into_iter()
            .next()
            .map_or(Span::call_site(), |t| t.span());
        found.at(
            block,
            at,
            format!(
                "{where_} writes `{name}` without {}: a command is written with each of its \
                 fields, {shown}",
                listed(missing)
            ),
        );
    }
}

/// The rows of `policies`: each event of each command of an aggregate the context holds has its
/// row in the rows of that aggregate, and each row names a command of the crate that changes the
/// aggregate, one of its events, and only fields the event carries.
fn policies(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let groups: Vec<(usize, &Policies)> = context
        .pieces
        .iter()
        .flat_map(|p| p.policies.iter().map(move |g| (p.block, g)))
        .collect();
    let at = read.at(context.block).to_string();
    for (block, command) in &read.commands {
        let Some(table) = context.table_of(&command.aggregate) else {
            continue;
        };
        if read
            .aggregate(&command.aggregate)
            .is_none_or(|a| !a.commands.contains(&command.name))
        {
            continue;
        }
        let aggregate = &command.aggregate;
        let group = groups.iter().find(|(_, g)| g.aggregate == *aggregate);
        let mut events: Vec<&crate::command::Arrow> = Vec::new();
        for arrow in &command.arrows {
            if !events.iter().any(|e| e.event == arrow.event) {
                events.push(arrow);
            }
        }
        // A row of this command that names an event it does not have is reported at the row,
        // and its events are not reported as without a row: the row is most likely one of them,
        // misspelled.
        let misnamed = group.is_some_and(|(_, g)| {
            g.rows.iter().any(|(c, e, _, _)| {
                *c == command.name && !command.arrows.iter().any(|a| a.event == *e)
            })
        });
        if misnamed {
            continue;
        }
        for arrow in events {
            let event = &arrow.event;
            let row = group.is_some_and(|(_, g)| {
                g.rows
                    .iter()
                    .any(|(c, e, _, _)| *c == command.name && e == event)
            });
            if row {
                continue;
            }
            let pattern = format!("{}::{event}", command.name);
            let head = match &table.key {
                Some(_) => format!("{aggregate}(id)"),
                None => aggregate.to_string(),
            };
            let write = match group {
                Some(_) => format!("in the rows of `{head} {{ .. }}`: `{pattern} => nothing;`"),
                None => format!("a group for it: `{head} {{ {pattern} => nothing; }}`"),
            };
            found.at(
                *block,
                event.span(),
                format!(
                    "the event `{event}` of `{}` has no row in `policies` of `{}` \
                     (`bounded_context!` at {at}): every event of `{aggregate}` says what follows \
                     it, `nothing` or what it issues; write {write}, or what it issues, as \
                     `{pattern} => outside <a request>(..);`",
                    command.name, context.name
                ),
            );
        }
    }
    for (block, group) in &groups {
        let aggregate = &group.aggregate;
        // An aggregate no `aggregate!` declares is the compiler's, at the table that holds it.
        if read.aggregate(aggregate).is_none() {
            continue;
        }
        for (routed, event, fields, _) in &group.rows {
            let Some(command) = read.command(routed) else {
                found.at(
                    *block,
                    routed.span(),
                    format!(
                        "the row `{routed}::{event}` of `{aggregate}` names `{routed}`, and no \
                         `command!` of this crate is `{routed}`: a row names a command that \
                         changes `{aggregate}` and one of its events, as `{}::<event> => \
                         nothing;`",
                        read.aggregate(aggregate)
                            .and_then(|a| a.commands.first())
                            .map(ToString::to_string)
                            .unwrap_or_else(|| "<command>".to_string())
                    ),
                );
                continue;
            };
            // A command that changes no aggregate of the crate is refused at its `changes`.
            if read.aggregate(&command.aggregate).is_none() {
                continue;
            }
            if command.aggregate != *aggregate {
                found.at(
                    *block,
                    routed.span(),
                    format!(
                        "the row `{routed}::{event}` stands in the rows of `{aggregate}`, and \
                         `{routed}` changes `{}`: write it in the rows of `{}`",
                        command.aggregate, command.aggregate
                    ),
                );
                continue;
            }
            let Some(arrow) = command.arrows.iter().find(|a| a.event == *event) else {
                let mut events: Vec<&Ident> = Vec::new();
                for arrow in &command.arrows {
                    if !events.contains(&&arrow.event) {
                        events.push(&arrow.event);
                    }
                }
                found.at(
                    *block,
                    event.span(),
                    format!(
                        "the row `{routed}::{event}` names `{event}`, and `{routed}` has no event \
                         `{event}`: its events are {}; write the row of one of them, as \
                         `{routed}::{} => nothing;`",
                        listed(&events),
                        events.first().map(ToString::to_string).unwrap_or_default()
                    ),
                );
                continue;
            };
            let bound = braced_fields(fields).unwrap_or_default();
            if let Some(field) = bound
                .iter()
                .find(|f| !arrow.fields.iter().any(|(carried, _)| carried == *f))
            {
                found.at(
                    *block,
                    field.span(),
                    format!(
                        "the row `{routed}::{event}` names `{field}`, and `{event}` carries no \
                         `{field}`: it carries {}; name what the row reads of it, as in \
                         `{routed}::{event} {{ {} }}`, or nothing of it, `{routed}::{event}`",
                        listed(arrow.fields.iter().map(|(f, _)| f)),
                        arrow
                            .fields
                            .iter()
                            .map(|(f, _)| f.to_string())
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                );
            }
        }
    }
}

/// The names the entries of the context use of other blocks: the states each fact and each row of
/// `waiting` names of the aggregate of its table, and the fields their rows read; the fields of
/// the command a permit or a fact reads (`command.by`); the fields of each command a row of
/// `policies` issues; and the aggregates of each context an invariant refuses.
fn context_entries(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    for piece in &context.pieces {
        let block = piece.block;
        for routed in piece.commands {
            let command = read.command(&routed.name);
            if let SentBy::Listed(listed) = &routed.sent_by {
                for (actor, value) in listed {
                    if let (Some(value), Some(command)) = (value, command) {
                        command_reads(
                            block,
                            command,
                            &value.to_token_stream(),
                            "the permit",
                            found,
                        );
                        permit_type(context, block, routed, command, actor, value, found);
                    }
                }
            }
            if let Some(fact) = &routed.facts {
                if let Some(command) = command {
                    command_reads(block, command, &fact.to_token_stream(), "the fact", found);
                }
                let mut matches = Vec::new();
                fact_matches(fact, context, &mut matches);
                for (table, arms, by_key, at) in matches {
                    let Some(aggregate) = read.aggregate(&table.aggregate) else {
                        continue;
                    };
                    let where_ = format!("the fact of `{}`", routed.name);
                    let mut named: Vec<Ident> = Vec::new();
                    for (states, body) in &arms {
                        for state in states {
                            named.push(state.name.clone());
                            if let Some(message) = pattern_refused(aggregate, state, &where_) {
                                found.at(block, state.name.span(), message);
                            }
                        }
                        if let Some((at, message)) = reads_refused(aggregate, states, body, &where_)
                        {
                            found.at(block, at, message);
                        }
                    }
                    for state in &aggregate.states {
                        if !named.contains(&state.name) {
                            let pattern = state.name.to_string();
                            let arm = if by_key {
                                format!("Some({pattern}) => ..,")
                            } else {
                                format!("{pattern} => ..,")
                            };
                            found.at(
                                block,
                                at,
                                format!(
                                    "{where_} reads `{}` and says nothing of `{}`, a state of \
                                     `{}`: a `match` in a fact has an arm for every state, so \
                                     write `{arm}` or name it in an arm of several states",
                                    table.name, state.name, aggregate.name
                                ),
                            );
                        }
                    }
                }
            }
        }
        for wait in piece.waiting {
            let Some(table) = context.table_of(&wait.aggregate) else {
                continue;
            };
            let Some(aggregate) = read.aggregate(&table.aggregate) else {
                continue;
            };
            let where_ = format!("the row of `{}` in `waiting`", wait.name);
            for state in &wait.states {
                if let Some(message) = pattern_refused(aggregate, state, &where_) {
                    found.at(block, state.name.span(), message);
                }
            }
            let body: TokenStream = wait
                .values
                .iter()
                .map(ToTokens::to_token_stream)
                .chain(wait.asked.iter().map(|(_, a)| a.clone()))
                .collect();
            if let Some((at, message)) = reads_refused(aggregate, &wait.states, &body, &where_) {
                found.at(block, at, message);
            }
        }
        for group in piece.policies {
            for (routed, event, _, thens) in &group.rows {
                for then in thens.iter().map(Then::inner) {
                    let (issued, value) = match then {
                        Then::Now(issued, _, value)
                        | Then::Attempt(issued, _, value)
                        | Then::Later(issued, _, value, _) => (issued, value),
                        Then::Outside(_, _) | Then::Each(_) => continue,
                    };
                    if let Some(command) = read.command(issued) {
                        let fields = braced_fields(value).unwrap_or_default();
                        command_fields(
                            block,
                            command,
                            &fields,
                            value,
                            &format!("the row `{routed}::{event}`"),
                            found,
                        );
                    }
                }
            }
        }
        for invariant in piece.invariants {
            tables_read(
                read,
                context,
                block,
                &invariant.name,
                &invariant.formula,
                found,
            );
            written_out(
                read,
                context,
                block,
                &invariant.broken,
                &format!("the context `{}` refuses", invariant.name),
                found,
            );
        }
    }
}

/// Each arrow of a command is a way of `may become` of its aggregate: a way from the state it
/// starts at to the state it leads to, which a row names, or `itself` stands for, or a terminal
/// state to itself, the row the block writes.
fn arrows_are_ways(
    read: &Crate<'_>,
    block: usize,
    command: &Command,
    aggregate: &Aggregate,
    found: &mut Findings,
) {
    let goes = |from: &Ident, to: &Ident| {
        (aggregate.is_terminal(from) && from == to)
            || aggregate.transitions.iter().any(|row| {
                row.from.iter().any(|p| p.name == *from)
                    && row.to.iter().any(|target| match target {
                        crate::aggregate::Target::State(state) => state.name == *to,
                        crate::aggregate::Target::Itself { .. } => from == to,
                    })
            })
    };
    // A state the aggregate does not have is refused at the arrow, as a state of the aggregate.
    let has = |state: &Ident| aggregate.states.iter().any(|s| s.name == *state);
    let at = read
        .aggregates
        .iter()
        .find(|(_, a)| a.name == aggregate.name)
        .map(|(b, _)| read.at(*b))
        .unwrap_or_default();
    for arrow in &command.arrows {
        let (from, to) = (&arrow.from.name, &arrow.to.name);
        if !has(from) || !has(to) || goes(from, to) {
            continue;
        }
        if aggregate.is_terminal(from) {
            found.at(
                block,
                to.span(),
                format!(
                    "the arrow of `{}` leads from `{from}`, a terminal state of `{}` (`aggregate!` \
                     at {at}), which may become only itself, as it is: a process takes no further \
                     event there; start the arrow at a state that is not terminal, or take \
                     `{from}` out of `terminal`",
                    arrow.event, aggregate.name
                ),
            );
            continue;
        }
        let mut ways: Vec<Ident> = Vec::new();
        for state in &aggregate.states {
            if goes(from, &state.name) {
                ways.push(state.name.clone());
            }
        }
        found.at(
            block,
            to.span(),
            format!(
                "the arrow of `{}` leads from `{from}` to `{to}`, and `may become` of `{}` \
                 (`aggregate!` at {at}) has no way from `{from}` to `{to}`: from `{from}` an \
                 aggregate may become {}; lead the arrow to one of them, or, if `{}` may go \
                 there, add the way to `may become`, `{from} => {to},`",
                arrow.event,
                aggregate.name,
                listed(&ways),
                aggregate.name
            ),
        );
    }
}

/// Each table holds an aggregate of the crate, and each command is routed to a table of the
/// aggregate it changes.
fn tables_and_routes(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let aggregates = || listed(read.aggregates.iter().map(|(_, a)| &a.name));
    // A crate that declares no aggregate at all is read for its context alone (the rules' own
    // cases are such); what its tables hold is the compiler's, at the table.
    for table in context
        .tables
        .iter()
        .filter(|_| !read.aggregates.is_empty())
    {
        if read.aggregate(&table.aggregate).is_none() {
            let key = table
                .key
                .as_ref()
                .map(|key| format!(" by {}", quote! { #key }))
                .unwrap_or_default();
            found.at(
                context.block,
                table.aggregate.span(),
                format!(
                    "the table `{}` holds `{}`, and no `aggregate!` of this crate is `{}`: a table \
                     holds an aggregate of the crate, one of {}; declare it, `aggregate! {{ /// \
                     What it is.\n    {} {{ .. }}\n    handles: .., .. }}`, or hold another, `{}: \
                     <aggregate>{key},`",
                    table.name,
                    table.aggregate,
                    table.aggregate,
                    aggregates(),
                    table.aggregate,
                    table.name
                ),
            );
        }
    }
    for piece in &context.pieces {
        for routed in piece.commands {
            let (Some(command), Some(table)) =
                (read.command(&routed.name), context.table(&routed.table))
            else {
                continue;
            };
            if routed.creates != command.creates {
                let (said, wanted, instead) = if command.creates {
                    ("on", "creates", "changes")
                } else {
                    ("creates", "on", "creates")
                };
                found.at(
                    piece.block,
                    routed.table.span(),
                    format!(
                        "`{}` is routed `{said} {}` here, and its `command!` says `{} {}` (at {}): \
                         a command that creates its aggregate is routed `creates <table>`, one \
                         that changes an aggregate that stands under its key `on <table>`; write \
                         `{wanted} {}` here, or `{instead} {}` in its `command!`",
                        routed.name,
                        routed.table,
                        command.verb,
                        command.aggregate,
                        read.command_at(&routed.name),
                        routed.table,
                        command.aggregate
                    ),
                );
            }
            if read.aggregate(&command.aggregate).is_none()
                || read.aggregate(&table.aggregate).is_none()
                || table.aggregate == command.aggregate
            {
                continue;
            }
            let how = if routed.creates { "creates" } else { "on" };
            let tables: Vec<&Ident> = context
                .tables
                .iter()
                .filter(|t| t.aggregate == command.aggregate)
                .map(|t| &t.name)
                .collect();
            let write = match tables.first() {
                Some(other) => format!("route it to {}, `.. {how} {other}`", listed(&tables)),
                None => format!(
                    "hold `{}` in a table of the context, and route it there",
                    command.aggregate
                ),
            };
            found.at(
                piece.block,
                routed.table.span(),
                format!(
                    "`{}` changes `{}`, and `{}` holds `{}`: a command goes to a table of the \
                     aggregate it changes; {write}",
                    routed.name, command.aggregate, routed.table, table.aggregate
                ),
            );
        }
    }
}

/// The value a permit names of an actor, when it is a field of the command or the command's
/// key, is of the type the actor carries.
fn permit_type(
    context: &Context<'_>,
    block: usize,
    routed: &CommandDecl,
    command: &Command,
    actor: &Ident,
    value: &Expr,
    found: &mut Findings,
) {
    let Some(carried) = context
        .actors
        .iter()
        .find(|a| a.name == *actor)
        .and_then(|a| a.carries.as_ref())
    else {
        return;
    };
    let written = |ty: &syn::Type| quote! { #ty }.to_string();
    let given = match value {
        Expr::Field(field) => match (&*field.base, &field.member) {
            (Expr::Path(base), syn::Member::Named(name)) if base.path.is_ident("command") => {
                command
                    .fields
                    .iter()
                    .find(|(_, f, _)| f == name)
                    .map(|(_, _, ty)| (format!("`command.{name}`"), written(ty)))
            }
            _ => None,
        },
        Expr::Path(path) => context.key_of(routed).and_then(|(key, ty)| {
            path.path
                .is_ident(key)
                .then(|| (format!("the key `{key}`"), written(ty)))
        }),
        _ => None,
    };
    let Some((what, ty)) = given else {
        return;
    };
    let carried = written(carried);
    if ty == carried {
        return;
    }
    let holding: Vec<&Ident> = command
        .fields
        .iter()
        .filter(|(_, _, t)| written(t) == carried)
        .map(|(_, f, _)| f)
        .collect();
    let write = match holding.first() {
        Some(field) => format!("write `sent by {actor}(command.{field})`"),
        None => format!(
            "give `{}` a field that holds the `{carried}` of its sender, and name it here, `sent \
             by {actor}(command.by)`",
            command.name
        ),
    };
    found.at(
        block,
        syn::spanned::Spanned::span(value),
        format!(
            "the permit of `{}` names `{actor}` by {what}, a `{ty}`, and `{actor}` carries a \
             `{carried}` (`{actor}({carried})` in `actors`): the permit names the value the sender \
             carries; {write}",
            command.name
        ),
    );
}

/// A field of a command that a permit compares, `sent by Underwriter(command.by)`, is read by the
/// command's `decide` (in a condition, or in the value of an event) or by the fact on its row:
/// otherwise the sender names themselves, and the permit holds nothing.
fn permits_read(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let command_name = Ident::new("command", Span::call_site());
    for piece in &context.pieces {
        for routed in piece.commands {
            let (SentBy::Listed(listed), Some(command)) =
                (&routed.sent_by, read.command(&routed.name))
            else {
                continue;
            };
            let mut reads = Vec::new();
            for (_, tree) in &command.decide {
                crate::aggregate::field_reads(&tree.tokens(), &command_name, &mut reads);
            }
            if let Some(fact) = &routed.facts {
                crate::aggregate::field_reads(&fact.to_token_stream(), &command_name, &mut reads);
            }
            // A decision that reads the command whole reads every field of it.
            if reads.iter().any(Result::is_err) {
                continue;
            }
            for (actor, value) in listed {
                let Some(value) = value else {
                    continue;
                };
                let mut compared = Vec::new();
                crate::aggregate::field_reads(
                    &value.to_token_stream(),
                    &command_name,
                    &mut compared,
                );
                for field in compared.into_iter().flatten() {
                    let Some((_, _, ty)) = command.fields.iter().find(|(_, f, _)| *f == field)
                    else {
                        // A field the command does not have is `command_reads`'s.
                        continue;
                    };
                    if reads.iter().any(|r| r.as_ref().is_ok_and(|r| *r == field)) {
                        continue;
                    }
                    let event = command
                        .arrows
                        .first()
                        .map_or_else(|| "<Event>".to_string(), |a| a.event.to_string());
                    found.at(
                        piece.block,
                        field.span(),
                        format!(
                            "the permit of `{}` holds its sender to `command.{field}`, and nothing \
                             else reads `{field}`: no row of `decide`, which gives each event its \
                             values, and not the fact of this row; so any `{actor}` sends `{}` by \
                             naming themselves in `{field}`, and the permit holds nothing. Record \
                             it in an event, `{event} {{ {field}: command.{field}, .. }}` in \
                             `decide` with `{field}: {}` among what `{event}` carries, or compare \
                             it, `if command.{field} != .. {{ reject .. }}`",
                            command.name,
                            command.name,
                            quote! { #ty }
                        ),
                    );
                }
            }
        }
    }
}

/// Each state of an aggregate a table holds by key, but its initial state and its terminal
/// states, has a row of `waiting`, which names what it waits for or says `nothing`; and no row
/// names the initial state or a terminal one, which follow from the aggregate. A state without a
/// row is not reported where a row names a state the aggregate does not have, or stands under an
/// aggregate no table holds by key: that row is most likely the one misspelled.
fn every_state_waits(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let keyed = |aggregate: &Ident| {
        context
            .tables
            .iter()
            .any(|t| t.key.is_some() && t.aggregate == *aggregate)
    };
    let misplaced = context.pieces.iter().any(|piece| {
        piece
            .waiting
            .iter()
            .map(|w| &w.aggregate)
            .chain(piece.idle.iter().map(|i| &i.aggregate))
            .any(|aggregate| !keyed(aggregate))
    });
    let mut seen: Vec<&Ident> = Vec::new();
    for table in context.tables.iter().filter(|t| t.key.is_some()) {
        let Some(aggregate) = read.aggregate(&table.aggregate) else {
            continue;
        };
        if seen.contains(&&aggregate.name) {
            continue;
        }
        seen.push(&aggregate.name);
        let name = &aggregate.name;
        let initial = &aggregate.initial.name;
        // An `initial` that names no state of the aggregate is refused at its line, by the
        // aggregate: which states wait follows from the initial one, so nothing is said of them
        // until it names one.
        if !aggregate.states.iter().any(|s| s.name == *initial) {
            continue;
        }
        // Every row of the aggregate, in the block it stands in: its states, and the key its
        // group binds where the row names what it waits for.
        let mut rows: Vec<(usize, &[StatePat], Option<&Ident>)> = Vec::new();
        for piece in &context.pieces {
            for wait in piece.waiting.iter().filter(|w| w.aggregate == *name) {
                rows.push((piece.block, &wait.states, Some(&wait.key)));
            }
            for idle in piece.idle.iter().filter(|i| i.aggregate == *name) {
                rows.push((piece.block, &idle.states, None));
                let where_ = "a row of `waiting` that waits for nothing".to_string();
                for state in &idle.states {
                    if let Some(message) = pattern_refused(aggregate, state, &where_) {
                        found.at(piece.block, state.name.span(), message);
                    }
                }
            }
        }
        for (block, states, _) in &rows {
            for state in *states {
                let (what, field, why) = if state.name == *initial {
                    (
                        "the initial state",
                        "initial",
                        "nothing stands under its key yet, so nothing is awaited of it",
                    )
                } else if aggregate.is_terminal(&state.name) {
                    (
                        "a terminal state",
                        "terminal",
                        "nothing comes after it, so nothing is awaited of it",
                    )
                } else {
                    continue;
                };
                let cure = if states.len() > 1 {
                    format!("take `{}` out of the row", state.name)
                } else {
                    "delete the row".to_string()
                };
                found.at(
                    *block,
                    state.name.span(),
                    format!(
                        "`waiting` names `{}`, {what} of `{name}` (`{field}`): {why}, and what \
                         follows from the aggregate is not written; {cure}",
                        state.name
                    ),
                );
            }
        }
        let key = rows
            .iter()
            .find_map(|(_, _, key)| *key)
            .map_or_else(|| "id".to_string(), ToString::to_string);
        let key_type = table.key.as_ref().map(|ty| quote! { #ty }.to_string());
        let key_type = key_type.as_deref().unwrap_or("..");
        // Where the table of the aggregate is said: its first row; or the word `waiting` of the
        // block that routes a command to it, or of any block; or the table of the context.
        let routes = |piece: &Piece<'_>| {
            piece.commands.iter().any(|routed| {
                context
                    .table(&routed.table)
                    .is_some_and(|t| t.aggregate == *name)
            })
        };
        let word = |piece: &Piece<'_>| {
            piece.said.iter().find_map(|said| match said {
                Said::Body(word) | Said::Nothing(word) if word == "waiting" => {
                    Some((word.span(), matches!(said, Said::Nothing(_))))
                }
                _ => None,
            })
        };
        let first_row = context.pieces.iter().find_map(|piece| {
            let at = piece
                .waiting
                .iter()
                .find(|w| w.aggregate == *name)
                .map(|w| w.aggregate.span())
                .or_else(|| {
                    piece
                        .idle
                        .iter()
                        .find(|i| i.aggregate == *name)
                        .map(|i| i.aggregate.span())
                })?;
            Some((piece.block, at, false))
        });
        let (block, at, none) = first_row
            .or_else(|| {
                context
                    .pieces
                    .iter()
                    .filter(|p| routes(p))
                    .chain(context.pieces.iter())
                    .find_map(|p| word(p).map(|(at, none)| (p.block, at, none)))
            })
            .unwrap_or((context.block, table.name.span(), false));
        let named = |state: &Ident| {
            rows.iter()
                .any(|(_, states, _)| states.iter().any(|p| p.name == *state))
        };
        let misspelled = rows.iter().any(|(_, states, _)| {
            states
                .iter()
                .any(|p| !aggregate.states.iter().any(|s| s.name == p.name))
        });
        if misplaced || misspelled {
            continue;
        }
        for state in &aggregate.states {
            let state = &state.name;
            if state == initial || aggregate.is_terminal(state) || named(state) {
                continue;
            }
            let (said, none) = if none {
                (
                    "`waiting: none`",
                    "; `waiting: none` is written only where no aggregate has a state but its \
                     initial and its terminal ones",
                )
            } else {
                ("`waiting`", "")
            };
            found.at(
                block,
                at,
                format!(
                    "{said} says nothing of `{state}`, a state of `{name}` that is neither its \
                     initial state nor terminal: such a state waits for an answer or for nothing, \
                     and the table says which, so that a state added later is not taken to wait \
                     for nothing; write its row, `{name}({key}) {{ {state} => {state}({key}: \
                     {key_type}), asked by Ask{state}({key}); }}` with the request that brings \
                     the answer, or `{name}({key}) {{ {state} => nothing; }}`{none}"
                ),
            );
        }
    }
}

/// The tables an invariant of the context reads, `orders.has(id)` and `orders.at(id) is Paid`:
/// each name read so is a table of the context, and each state after `is` one of its aggregate.
fn tables_read(
    read: &Crate<'_>,
    context: &Context<'_>,
    block: usize,
    invariant: &Ident,
    tokens: &TokenStream,
    found: &mut Findings,
) {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let tables = || {
        listed(
            context
                .tables
                .iter()
                .filter(|t| t.key.is_some())
                .map(|t| &t.name),
        )
    };
    for (at, tree) in trees.iter().enumerate() {
        if let TokenTree::Group(group) = tree {
            tables_read(read, context, block, invariant, &group.stream(), found);
            continue;
        }
        let TokenTree::Ident(name) = tree else {
            continue;
        };
        let after_dot =
            at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
        let read_by = match (trees.get(at + 1), trees.get(at + 2), trees.get(at + 3)) {
            (
                Some(TokenTree::Punct(dot)),
                Some(TokenTree::Ident(method)),
                Some(TokenTree::Group(args)),
            ) if dot.as_char() == '.'
                && (method == "has" || method == "at")
                && args.delimiter() == Delimiter::Parenthesis =>
            {
                method.to_string()
            }
            _ => continue,
        };
        if after_dot {
            continue;
        }
        let Some(table) = context.table(name) else {
            found.at(
                block,
                name.span(),
                format!(
                    "the invariant `{invariant}` reads `{name}.{read_by}(..)`, and `{}` has no \
                     table `{name}`: its tables are {}; write one of them",
                    context.name,
                    tables()
                ),
            );
            continue;
        };
        let state = match (read_by.as_str(), trees.get(at + 4), trees.get(at + 5)) {
            ("at", Some(TokenTree::Ident(is)), Some(TokenTree::Ident(state))) if is == "is" => {
                state
            }
            _ => continue,
        };
        let Some(aggregate) = read.aggregate(&table.aggregate) else {
            continue;
        };
        if !aggregate.states.iter().any(|s| s.name == *state) {
            found.at(
                block,
                state.span(),
                format!(
                    "the invariant `{invariant}` reads `{name}.at(..) is {state}`, and `{}` has no \
                     state `{state}`: its states are {}, each written after `is` by its name \
                     alone; write one of them, or declare `{state}` in `aggregate!` `{}`",
                    aggregate.name,
                    listed(aggregate.states.iter().map(|s| &s.name)),
                    aggregate.name
                ),
            );
        }
    }
}

/// What is wrong with the fields of a command an expression reads, `command.by`: a field the
/// command does not have.
fn command_reads(
    block: usize,
    command: &Command,
    tokens: &TokenStream,
    what: &str,
    found: &mut Findings,
) {
    let mut reads = Vec::new();
    crate::aggregate::field_reads(
        tokens,
        &Ident::new("command", Span::call_site()),
        &mut reads,
    );
    for field in reads.into_iter().flatten() {
        if !command.fields.iter().any(|(_, f, _)| *f == field) {
            found.at(
                block,
                field.span(),
                format!(
                    "{what} of `{}` reads `command.{field}`, and the command `{}` has no \
                     `{field}`: its fields are {}",
                    command.name,
                    command.name,
                    listed(command.fields.iter().map(|(_, f, _)| f))
                ),
            );
        }
    }
}

/// A condition that holds a field `from facts` true, as an author writes one, for the messages.
const FACT_EXAMPLE: &str = "facts: (command.card_use == CardUse::Taken) == members.any(|member| match member { Joined(held) => held.card == command.card, NotJoined => false })";

/// The cure of a fact that reads no field `from facts`, in the lender's words, for the messages.
const FACT_CURE: &str = "carry the value as a field `from facts` and reject in `decide`, as the \
     lender does: `room: BookRoom from facts` in `command!`, the fact `(command.room == \
     BookRoom::HasRoom) == <the condition>`, and `if command.room == BookRoom::Full { reject \
     BookFull }` in `decide`, with its example `reject BookFull: given offered, when AcceptOffer { \
     room: BookRoom::Full, ..accept };`";

/// The fields of a command declared `from facts`: its row is `external`, says after `facts:` a
/// condition that reads each of them, and no row of `policies` issues it; facts enter only with an
/// external command an actor or the outside sends. The compiler holds the first and the last
/// through `decider::NoFieldFromFacts`; this says, at the row, which field. A fact holds true what
/// the command claims of the context, so it reads a field `from facts` and says what it equals
/// (`fact_says`): a condition on the context alone is a rejection written in no `decide`.
fn fields_from_facts(read: &Crate<'_>, context: &Context<'_>, found: &mut Findings) {
    let of = |name: &Ident| {
        read.command(name)
            .filter(|c| !c.from_facts.is_empty())
            .map(|c| &c.from_facts)
    };
    let fields = |from_facts: &[Ident]| {
        let shown: Vec<String> = from_facts.iter().map(|f| format!("command.{f}")).collect();
        listed(shown)
    };
    for piece in &context.pieces {
        let block = piece.block;
        for routed in piece.commands {
            let Some(from_facts) = of(&routed.name) else {
                if let (Kind::External, Some(fact)) = (&routed.kind, &routed.facts) {
                    reads_no_field_from_facts(read, block, &routed.name, fact, found);
                }
                continue;
            };
            // A tie states the fact of a row that says `tied`: of another context's tables, which
            // the tie's own block reads, and where the tie's fact is told.
            if routed.tied.is_some() && routed.kind == Kind::External {
                continue;
            }
            let name = &routed.name;
            let declared = format!(
                "`{name}` declares {} `from facts` (`command!` at {}): its value is read from the \
                 context, not sent, and the row of `{name}` holds it true",
                listed(from_facts),
                read.command_at(name)
            );
            match (&routed.kind, &routed.facts) {
                (Kind::Internal, _) => found.at(
                    block,
                    name.span(),
                    format!(
                        "{declared}; facts enter only with an external command an actor or \
                         the outside sends: route `{name}` `external` with its fact, `{FACT_EXAMPLE}`, \
                         or let the field be the sender's, without `from facts`"
                    ),
                ),
                (Kind::External, None) => found.at(
                    block,
                    name.span(),
                    format!(
                        "{declared}; the row says `facts: none`: write the condition that \
                         holds {} true, as in `{FACT_EXAMPLE}`",
                        fields(from_facts)
                    ),
                ),
                (Kind::External, Some(fact)) => {
                    let mut reads = Vec::new();
                    crate::aggregate::field_reads(
                        &fact.to_token_stream(),
                        &Ident::new("command", Span::call_site()),
                        &mut reads,
                    );
                    let reads: Vec<Ident> = reads.into_iter().flatten().collect();
                    // A fact that reads a field the command lacks is told so (`command_reads`),
                    // which is where a renamed field shows.
                    let lacking = read.command(name).is_some_and(|command| {
                        reads.iter().any(|r| !command.fields.iter().any(|(_, f, _)| f == r))
                    });
                    if lacking {
                        continue;
                    }
                    let unread: Vec<Ident> = from_facts
                        .iter()
                        .filter(|f| !reads.contains(f))
                        .cloned()
                        .collect();
                    if !unread.is_empty() {
                        let at = fact
                            .to_token_stream()
                            .into_iter()
                            .next()
                            .map_or(name.span(), |t| t.span());
                        found.at(
                            block,
                            at,
                            format!(
                                "{declared}; its fact does not read {}: the condition after \
                                 `facts:` holds each field `from facts` true, as in \
                                 `{FACT_EXAMPLE}`",
                                fields(&unread)
                            ),
                        );
                    } else {
                        let mut said = Vec::new();
                        fact_says(fact, from_facts, false, &mut said);
                        if said.is_empty() {
                            // Each field said in a form the unit of work reads: so that one value
                            // of each is true, which it reads.
                            match crate::fact::determined(fact) {
                                Err(refused) => said.push(refused),
                                Ok(_) => cases_of_two(read, name, fact, &mut said),
                            }
                        }
                        for (at, message) in said {
                            found.at(block, at, format!("{declared}; {message}"));
                        }
                    }
                }
            }
        }
        for group in piece.policies {
            for (_, _, _, thens) in &group.rows {
                for then in thens.iter().map(Then::inner) {
                    let routed = match then {
                        Then::Now(routed, ..)
                        | Then::Attempt(routed, ..)
                        | Then::Later(routed, ..) => routed,
                        Then::Outside(..) | Then::Each(_) => continue,
                    };
                    let Some(from_facts) = of(routed) else {
                        continue;
                    };
                    found.at(
                        piece.block,
                        routed.span(),
                        format!(
                            "`{routed}` declares {} `from facts`, read from the context and held \
                             true by its row after `facts:`, and a row of `policies` issues it: \
                             facts enter only with an external command an actor or the outside \
                             sends; ask the outside with a request that whoever answers sends \
                             `{routed}`, as in `outside AskPayment(id)`, or let the field be the \
                             sender's, without `from facts`",
                            listed(from_facts)
                        ),
                    );
                }
            }
        }
    }
}

/// A fact on a row of a command that declares no field `from facts`: refused at the condition, for
/// a condition on the context alone is a rejection written in no `decide`. A fact that reads a
/// field the command lacks is told so (`command_reads`) and not here.
fn reads_no_field_from_facts(
    read: &Crate<'_>,
    block: usize,
    name: &Ident,
    fact: &Expr,
    found: &mut Findings,
) {
    let Some(command) = read.command(name) else {
        return;
    };
    let mut reads = Vec::new();
    crate::aggregate::field_reads(
        &fact.to_token_stream(),
        &Ident::new("command", Span::call_site()),
        &mut reads,
    );
    if reads
        .into_iter()
        .flatten()
        .any(|r| !command.fields.iter().any(|(_, f, _)| *f == r))
    {
        return;
    }
    let at = fact
        .to_token_stream()
        .into_iter()
        .next()
        .map_or(name.span(), |t| t.span());
    found.at(
        block,
        at,
        format!(
            "the fact of `{name}` reads no field `from facts` (`command!` at {} declares none): a \
             fact holds true a value the command carries, which `decide` reads and an example \
             gives; a condition on the context alone is a rejection nobody reads, answered \
             `Untrue` with no error, no example and no scenario that says it, and no field the \
             application could read again; {FACT_CURE}",
            read.command_at(name)
        ),
    );
}

/// The first field `from facts` that `expr` reads, `command.f`.
fn read_from_facts(expr: &Expr, from_facts: &[Ident]) -> Option<Ident> {
    let mut reads = Vec::new();
    crate::aggregate::field_reads(
        &expr.to_token_stream(),
        &Ident::new("command", Span::call_site()),
        &mut reads,
    );
    reads
        .into_iter()
        .flatten()
        .find(|field| from_facts.contains(field))
}

/// `expr` without the parentheses around it.
fn bare(mut expr: &Expr) -> &Expr {
    loop {
        match expr {
            Expr::Paren(paren) => expr = &paren.expr,
            Expr::Group(group) => expr = &group.expr,
            _ => return expr,
        }
    }
}

/// The field `from facts` that `expr` is, `command.f` alone.
fn field_from_facts<'a>(expr: &'a Expr, from_facts: &[Ident]) -> Option<&'a Ident> {
    let Expr::Field(field) = bare(expr) else {
        return None;
    };
    let Expr::Path(base) = bare(&field.base) else {
        return None;
    };
    let syn::Member::Named(name) = &field.member else {
        return None;
    };
    (base.path.is_ident("command") && from_facts.contains(name)).then_some(name)
}

/// Whether `expr` reads a value: a name of the context, a binding or the command, and not a
/// constant alone (`CardUse::Free`, `Quantity(100)`, `true`). A name after `.` or `::` is a field,
/// a method or a case, read of a value before it.
fn reads_a_value(tokens: TokenStream) -> bool {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    trees.iter().enumerate().any(|(at, tree)| match tree {
        TokenTree::Group(group) => reads_a_value(group.stream()),
        TokenTree::Ident(word) => {
            let after = at > 0
                && matches!(&trees[at - 1], TokenTree::Punct(p) if matches!(p.as_char(), '.' | ':'));
            let text = word.to_string();
            !after
                && text.starts_with(|c: char| c.is_lowercase() || c == '_')
                && !matches!(
                    text.as_str(),
                    "true" | "false" | "match" | "if" | "else" | "move" | "as" | "let"
                )
        }
        TokenTree::Punct(_) | TokenTree::Literal(_) => false,
    })
}

/// The one block of a branch or arm in braces, `{ x }`, as its expression.
fn block_tail(block: &syn::Block) -> Option<&Expr> {
    match block.stmts.as_slice() {
        [syn::Stmt::Expr(expr, None)] => Some(expr),
        _ => None,
    }
}

/// What a fact says of each field `from facts` it reads, in the one way a fact writes it: an
/// equality that says what the field equals, `(command.f == Case) == <condition>` or
/// `command.f == <value>`, whose other side reads the context and no field `from facts`, alone or
/// under `&&`, parentheses, an arm of a `match` and a branch of `if`; `true` stands as a whole arm
/// of a `match` alone, for a state the command is rejected in. Anything else is told at the field,
/// or, where a part reads none, at the part. `arm` says that `expr` is the whole arm of a `match`.
fn fact_says(expr: &Expr, from_facts: &[Ident], arm: bool, said: &mut Vec<(Span, String)>) {
    let form = "(command.card_use == CardUse::Taken) == members.any(..)";
    let at_field = |field: &Ident, place: &str, said: &mut Vec<(Span, String)>| {
        said.push((
            field.span(),
            format!(
                "the fact must say exactly when `command.{field}` is which value, and here it \
                 stands {place}: write an equality that says what it equals, `(command.{field} == \
                 Case) == <condition>` or `command.{field} == <value>`, whose other side reads the \
                 context and no field `from facts`, alone or under `&&`, parentheses, an arm of a \
                 `match` or a branch of `if`, as in `{form}`"
            ),
        ));
    };
    let inner =
        |expr: &Expr, said: &mut Vec<(Span, String)>| fact_says(expr, from_facts, false, said);
    match expr {
        Expr::Paren(paren) => inner(&paren.expr, said),
        Expr::Group(group) => inner(&group.expr, said),
        Expr::Binary(binary) if matches!(binary.op, syn::BinOp::And(_)) => {
            inner(&binary.left, said);
            inner(&binary.right, said);
        }
        Expr::Match(matched) => {
            if let Some(field) = read_from_facts(&matched.expr, from_facts) {
                at_field(&field, "in what the `match` reads", said);
            }
            for case in &matched.arms {
                fact_says(&case.body, from_facts, true, said);
            }
        }
        Expr::If(branch) => {
            if let Some(field) = read_from_facts(&branch.cond, from_facts) {
                at_field(&field, "in the condition of the `if`", said);
            }
            match block_tail(&branch.then_branch) {
                Some(then) => inner(then, said),
                None => {
                    if let Some(field) = branch.then_branch.stmts.iter().find_map(|stmt| match stmt
                    {
                        syn::Stmt::Expr(expr, _) => read_from_facts(expr, from_facts),
                        _ => None,
                    }) {
                        at_field(&field, "in a block of statements", said);
                    }
                }
            }
            if let Some((_, otherwise)) = &branch.else_branch {
                inner(otherwise, said);
            }
        }
        Expr::Block(braced) if let Some(tail) = block_tail(&braced.block) => {
            fact_says(tail, from_facts, arm, said);
        }
        Expr::Binary(binary) if matches!(binary.op, syn::BinOp::Eq(_)) => {
            // `command.f == <value>`, or `(command.f == Case) == <condition>`.
            let (field, case, other) = match field_from_facts(&binary.left, from_facts) {
                Some(field) => (Some(field), None, &binary.right),
                None => match bare(&binary.left) {
                    Expr::Binary(eq) if matches!(eq.op, syn::BinOp::Eq(_)) => (
                        field_from_facts(&eq.left, from_facts),
                        Some(&eq.right),
                        &binary.right,
                    ),
                    _ => (None, None, &binary.right),
                },
            };
            let Some(field) = field else {
                match read_from_facts(expr, from_facts) {
                    Some(field) => at_field(&field, "on the right of `==`", said),
                    None => fact_says_nothing(expr, from_facts, arm, said),
                }
                return;
            };
            for side in case.into_iter().chain([other]) {
                if let Some(again) = read_from_facts(side, from_facts) {
                    let place = if again == *field {
                        "compared with itself".to_string()
                    } else {
                        format!("compared with `command.{again}`, another field `from facts`")
                    };
                    at_field(field, &place, said);
                    return;
                }
            }
            if !reads_a_value(other.to_token_stream()) {
                at_field(
                    field,
                    "compared with a constant alone, which reads nothing of the context",
                    said,
                );
            }
        }
        _ => match read_from_facts(expr, from_facts) {
            Some(field) => {
                let place = match expr {
                    Expr::Unary(unary) if matches!(unary.op, syn::UnOp::Not(_)) => {
                        "under `!`".to_string()
                    }
                    Expr::Binary(binary) => format!("under `{}`", binary.op.to_token_stream()),
                    _ => "outside an equality".to_string(),
                };
                at_field(&field, &place, said);
            }
            None => fact_says_nothing(expr, from_facts, arm, said),
        },
    }
}

/// A part of a fact that reads no field `from facts`: `true` as a whole arm of a `match` says
/// nothing where the command is rejected; `true` elsewhere leaves the fields free; anything else
/// is a rejection nobody reads.
fn fact_says_nothing(expr: &Expr, from_facts: &[Ident], arm: bool, said: &mut Vec<(Span, String)>) {
    let at = expr
        .to_token_stream()
        .into_iter()
        .next()
        .map_or_else(Span::call_site, |t| t.span());
    let fields = listed(from_facts.iter().map(|f| format!("command.{f}")));
    match bare(expr) {
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(holds),
            ..
        }) if holds.value && arm => {}
        Expr::Lit(syn::ExprLit {
            lit: syn::Lit::Bool(holds),
            ..
        }) if holds.value => said.push((
            at,
            format!(
                "`true` here says nothing of {fields}, which may then be any value: it stands as \
                 a whole arm of a `match` alone, for a state the command is rejected in; elsewhere \
                 the fact says exactly when each value is which, as in \
                 `(command.card_use == CardUse::Taken) == members.any(..)`"
            ),
        )),
        _ => said.push((
            at,
            format!(
                "this part of the fact reads no field `from facts`: a fact holds true a value the \
                 command carries, and a condition on the context alone is a rejection nobody \
                 reads, answered `Untrue` with no error, no example and no scenario that says it; \
                 {FACT_CURE}"
            ),
        )),
    }
}

/// Each field a fact says is one case where a condition holds, `(command.f == Case) ==
/// <condition>`, whose type is not a choice of two variants that carry nothing: where the
/// condition is false, the fact leaves the field any of the other values, or none, so it does not
/// say what the field is, and the unit of work cannot read it. Told at the field, with its type's
/// variants, and the forms that say what it equals in every case. A type of another crate is
/// judged by the compiler, at the case (`decider::ChoiceOfTwo`).
fn cases_of_two(read: &Crate<'_>, name: &Ident, fact: &Expr, said: &mut Vec<(Span, String)>) {
    let Some(command) = read.command(name) else {
        return;
    };
    for (field, case) in crate::fact::cases(fact) {
        let Some((_, _, ty)) = command.fields.iter().find(|(_, f, _)| f == field) else {
            continue;
        };
        let syn::Type::Path(path) = ty else {
            continue;
        };
        let Some(type_name) = path.path.segments.last().map(|s| &s.ident) else {
            continue;
        };
        let Some(value) = read.values.iter().find(|v| match v {
            crate::value_objects::Value::Number(number) => number.name == *type_name,
            crate::value_objects::Value::Choice { name, .. }
            | crate::value_objects::Value::Record { name, .. }
            | crate::value_objects::Value::Text { name, .. }
            | crate::value_objects::Value::List { name, .. } => name == type_name,
        }) else {
            continue;
        };
        let case = case.to_token_stream().to_string().replace(' ', "");
        let why = match value {
            crate::value_objects::Value::Choice { variants, .. } => {
                let names: Vec<&Ident> = variants.iter().map(|(_, v, _)| v).collect();
                let carrying: Vec<&Ident> = variants
                    .iter()
                    .filter(|(_, _, fields)| !fields.is_empty())
                    .map(|(_, v, _)| v)
                    .collect();
                match (names.len(), carrying.as_slice()) {
                    (2, []) => continue,
                    (1, _) => format!(
                        "`{type_name}` has one variant, {}: where the condition is false no value \
                         makes the fact true",
                        listed(&names)
                    ),
                    (2, carrying) => format!(
                        "`{type_name}` has two variants, {}, and {} carries values: where the \
                         condition is false the fact does not say which",
                        listed(&names),
                        listed(carrying)
                    ),
                    (count, _) => format!(
                        "`{type_name}` has {count} variants, {}: where the condition is false the \
                         field may be any of the others",
                        listed(&names)
                    ),
                }
            }
            crate::value_objects::Value::Number(_)
            | crate::value_objects::Value::Record { .. }
            | crate::value_objects::Value::Text { .. }
            | crate::value_objects::Value::List { .. } => format!(
                "`{type_name}` is not a choice, and where the condition is false the field may be \
                 any other value"
            ),
        };
        said.push((
            field.span(),
            format!(
                "`(command.{field} == {case}) == <condition>` says when `command.{field}` is \
                 `{case}`, and {why}, so the fact does not say what the field is and the unit of \
                 work cannot read it: say what it equals in every case, a value in each arm, \
                 `command.{field} == match t.get(k) {{ Some(State) => {case}, .. }}` or \
                 `command.{field} == if <condition> {{ {case} }} else {{ .. }}`; `(command.f == \
                 Case) == <condition>` is for a choice of two variants that carry nothing, as \
                 `CardUse {{ Free, Taken }}`"
            ),
        ));
    }
}

/// One `match` of a fact on what a table holds: the table, each arm's states and body, whether
/// it reads one aggregate by its key (`Some(State)` and `None`), and where it stands.
type FactMatch<'a> = (&'a Table, Vec<(Vec<StatePat>, TokenStream)>, bool, Span);

/// Each `match` of a fact on what a table holds, by key or in a walk.
fn fact_matches<'a>(expr: &Expr, context: &Context<'a>, out: &mut Vec<FactMatch<'a>>) {
    let table_of = |expr: &Expr| -> Option<&'a Table> {
        match expr {
            Expr::Path(path) => {
                let ident = path.path.get_ident()?;
                context.tables.iter().find(|t| t.name == *ident)
            }
            _ => None,
        }
    };
    match expr {
        Expr::Unary(unary) => fact_matches(&unary.expr, context, out),
        Expr::Binary(binary) => {
            fact_matches(&binary.left, context, out);
            fact_matches(&binary.right, context, out);
        }
        Expr::Paren(paren) => fact_matches(&paren.expr, context, out),
        Expr::MethodCall(call) => {
            if let Some(table) = table_of(&call.receiver)
                && call.method == "any"
                && let Some(Expr::Closure(closure)) = call.args.first()
                && let Expr::Match(matched) = closure.body.as_ref()
            {
                let mut arms = Vec::new();
                for arm in &matched.arms {
                    let Ok(states) = crate::fact::states_of(arm.pat.to_token_stream()) else {
                        return;
                    };
                    fact_matches(&arm.body, context, out);
                    arms.push((states, arm.body.to_token_stream()));
                }
                out.push((table, arms, false, call.method.span()));
            } else if table_of(&call.receiver).is_none() {
                // A walk of a list: what its closure reads of a table by key.
                for argument in &call.args {
                    if let Expr::Closure(closure) = argument {
                        fact_matches(&closure.body, context, out);
                    }
                }
            }
        }
        Expr::If(branch) => {
            fact_matches(&branch.cond, context, out);
            if let Some(tail) = block_tail(&branch.then_branch) {
                fact_matches(tail, context, out);
            }
            if let Some((_, otherwise)) = &branch.else_branch {
                fact_matches(otherwise, context, out);
            }
        }
        Expr::Match(matched) => {
            let Expr::MethodCall(call) = matched.expr.as_ref() else {
                return;
            };
            let Some(table) = table_of(&call.receiver) else {
                return;
            };
            let mut arms = Vec::new();
            for arm in &matched.arms {
                let Ok(found) = crate::fact::found_or_none(arm.pat.to_token_stream()) else {
                    return;
                };
                fact_matches(&arm.body, context, out);
                arms.push((
                    found.into_iter().flatten().collect(),
                    arm.body.to_token_stream(),
                ));
            }
            out.push((table, arms, true, matched.match_token.span));
        }
        _ => {}
    }
}

/// What is wrong with a context written out: its name, a field it names that the context does not
/// have, and each aggregate it holds, a state of the aggregate of its table written as it holds.
fn written_out(
    read: &Crate<'_>,
    context: &Context<'_>,
    block: usize,
    value: &ContextValue,
    where_: &str,
    found: &mut Findings,
) {
    if value.name != *context.name {
        found.at(
            block,
            value.name.span(),
            format!(
                "{where_} is written as `{}`, and the bounded context is `{}`: write `{} {{ .. }}`",
                value.name, context.name, context.name
            ),
        );
        return;
    }
    let fields: Vec<&Ident> = context
        .tables
        .iter()
        .flat_map(|t| std::iter::once(&t.name).chain(t.list.as_ref()))
        .collect();
    for (field, held) in &value.tables {
        let Some(table) = context.table(field) else {
            if !fields.contains(&field) {
                found.at(
                    block,
                    field.span(),
                    format!(
                        "{where_} names `{field}`, and `{}` has no field `{field}`: its fields are \
                         {}",
                        context.name,
                        listed(&fields)
                    ),
                );
            }
            continue;
        };
        let Some(aggregate) = read.aggregate(&table.aggregate) else {
            continue;
        };
        let values: Vec<&StateExpr> = match held {
            Held::Rows(rows) => rows.iter().map(|(_, v)| v).collect(),
            Held::One(value) => vec![value],
            Held::List(_) => Vec::new(),
        };
        let keys: Vec<&Expr> = match held {
            Held::Rows(rows) => rows.iter().map(|(k, _)| k).collect(),
            Held::List(keys) => keys.iter().collect(),
            Held::One(_) => Vec::new(),
        };
        let place = format!("{where_}, in `{field}`,");
        if let Some(ty) = &table.key {
            for key in keys {
                if let Some((at, written, wanted)) = other_type(key, ty) {
                    found.at(
                        block,
                        at,
                        format!(
                            "{place} writes a key of `{written}`, and `{field}` keeps its \
                             aggregates under `{wanted}`: write `{wanted}(1) => ..`"
                        ),
                    );
                }
            }
        }
        for state in values {
            // A context holds several aggregates: a state in it names its own.
            if state.aggregate.is_none() && state.name != aggregate.name {
                let name = &state.name;
                let fields = if state.fields.is_some() {
                    " { .. }"
                } else {
                    ""
                };
                found.at(
                    block,
                    name.span(),
                    format!(
                        "{place} writes `{name}` without its aggregate: a context holds several \
                         aggregates, so a state in it names its own, `{}::{name}{fields}`",
                        aggregate.name
                    ),
                );
                continue;
            }
            if let Some((at, message)) = value_refused(aggregate, state, &place) {
                found.at(block, at, message);
            }
        }
    }
}

/// The value object a value written in example data is of, where its text says it: `T(..)`,
/// `T::NAME`, or either with operations after it (`BookingId(2).next()`).
fn value_type(expr: &Expr) -> Option<&Ident> {
    match expr {
        Expr::Call(call) => match call.func.as_ref() {
            Expr::Path(path) if path.path.segments.len() == 1 => {
                path.path.segments.first().map(|s| &s.ident)
            }
            _ => None,
        },
        Expr::MethodCall(call) => value_type(&call.receiver),
        Expr::Path(path) if path.path.segments.len() == 2 => {
            path.path.segments.first().map(|s| &s.ident)
        }
        Expr::Paren(inner) => value_type(&inner.expr),
        _ => None,
    }
}

/// The name of a type as written in a block: its last segment (`BookingId`).
fn type_name(ty: &syn::Type) -> Option<&Ident> {
    match ty {
        syn::Type::Path(path) => path.path.segments.last().map(|s| &s.ident),
        _ => None,
    }
}

/// Whether `value` is written as a value of another type than `ty`: what is wrong, if so.
fn other_type(value: &Expr, ty: &syn::Type) -> Option<(Span, Ident, Ident)> {
    let written = value_type(value)?;
    let wanted = type_name(ty)?;
    (written != wanted).then(|| (written.span(), written.clone(), wanted.clone()))
}

/// The names a scenario uses of the context and of the other blocks: its actor and the value it
/// carries, its command and the command's fields, each context it writes out, each event of
/// `events` (its aggregate, command, event and fields), each request of `outside`, each command of
/// `later` and its reason, the error it names and what that error carries, and what `reply`
/// says is awaited.
fn scenario_names(
    read: &Crate<'_>,
    context: &Context<'_>,
    block: usize,
    scenario: &Scenario,
    found: &mut Findings,
) {
    let sent = &scenario.when;
    let actor = &sent.actor;
    let actors = || {
        listed(context.actors.iter().map(|a| match &a.carries {
            Some(ty) => format!("{}({})", a.name, quote! { #ty }),
            None => a.name.to_string(),
        }))
    };
    match context.actors.iter().find(|a| a.name == *actor) {
        None => found.at(
            block,
            actor.span(),
            format!(
                "`{actor}` is not an actor of `{}`: its actors are {}; write one of them after \
                 `when:`",
                context.name,
                actors()
            ),
        ),
        Some(declared) => match (&declared.carries, &sent.carries) {
            (Some(ty), None) => found.at(
                block,
                actor.span(),
                format!(
                    "`{actor}` carries who it is (`{actor}({})` in `actors`): write which one \
                     sends the command, `when: {actor}({}(1)) sends ..`",
                    quote! { #ty },
                    quote! { #ty }
                ),
            ),
            (None, Some(value)) => found.at(
                block,
                actor.span(),
                format!(
                    "`{actor}` carries nothing (`{actor}` in `actors`), and the scenario writes \
                     `{actor}({})`: write `when: {actor} sends ..`",
                    crate::document::text::code(&quote! { #value })
                ),
            ),
            (Some(ty), Some(value)) => {
                if let Some((at, written, wanted)) = other_type(value, ty) {
                    found.at(
                        block,
                        at,
                        format!(
                            "`{actor}` carries a `{wanted}` (`{actor}({wanted})` in `actors`), and \
                             the scenario writes a `{written}`: write which `{wanted}` sends the \
                             command, `when: {actor}({wanted}(1)) sends ..`"
                        ),
                    );
                }
            }
            (None, None) => {}
        },
    }
    let routed = &sent.routed;
    if let (Some(key), Some((_, ty))) = (
        &sent.key,
        context.command(routed).and_then(|c| context.key_of(c)),
    ) && let Some((at, written, wanted)) = other_type(key, ty)
    {
        found.at(
            block,
            at,
            format!(
                "`{routed}` is sent to an aggregate under a key of `{wanted}`, and the scenario \
                 writes a `{written}`: write `{routed}({wanted}(1)) {{ .. }}`"
            ),
        );
    }
    match context.command(routed) {
        None => found.at(
            block,
            routed.span(),
            format!(
                "`{routed}` is not a command of `{}`: a scenario sends one of its external \
                 commands, {}",
                context.name,
                listed(
                    context
                        .commands()
                        .filter(|c| c.kind == Kind::External)
                        .map(|c| &c.name)
                )
            ),
        ),
        Some(declared) if declared.kind == Kind::Internal => found.at(
            block,
            routed.span(),
            format!(
                "`{routed}` is an internal command of `{}`: no actor sends it, a row of \
                 `policies` issues it; a scenario sends an external command whose chain issues it, \
                 one of {}",
                context.name,
                listed(
                    context
                        .commands()
                        .filter(|c| c.kind == Kind::External)
                        .map(|c| &c.name)
                )
            ),
        ),
        Some(_) => {}
    }
    if let Some(command) = read.command(routed) {
        let fields = braced_fields(&sent.written).unwrap_or_default();
        command_fields(
            block,
            command,
            &fields,
            &sent.written,
            "the scenario",
            found,
        );
    }
    if let Some(Given::Supposed(_, value)) = &scenario.given {
        written_out(read, context, block, value, "the context supposed", found);
    }
    match &scenario.ending {
        Ending::Carried(carried) => {
            if let Some(then) = &carried.then {
                written_out(read, context, block, then, "`then`", found);
            }
            for (aggregate, key, command, event, fields) in &carried.happened {
                happened(
                    read,
                    context,
                    block,
                    (aggregate, key.is_some(), command, event, fields),
                    found,
                );
            }
            for (request, given) in &carried.outside {
                match context.requests().find(|(r, _)| *r == request) {
                    None => found.at(
                        block,
                        request.span(),
                        format!(
                            "`outside` names `{request}`, and `{}` has no request `{request}`: \
                             its requests are {}",
                            context.name,
                            listed(context.requests().map(|(r, _)| r))
                        ),
                    ),
                    Some((_, holds)) if holds != arguments(given) => found.at(
                        block,
                        request.span(),
                        format!(
                            "`{request}` holds {holds} value(s), and `outside` gives it {}: write \
                             one value for each type it holds, in order",
                            arguments(given)
                        ),
                    ),
                    Some(_) => {}
                }
            }
            for (routed, _, command_tokens, reason) in &carried.later {
                match context.command(routed) {
                    None => found.at(
                        block,
                        routed.span(),
                        format!(
                            "`later` names `{routed}`, and `{}` has no command `{routed}`",
                            context.name
                        ),
                    ),
                    Some(declared) if declared.kind == Kind::Internal => found.at(
                        block,
                        routed.span(),
                        format!(
                            "`later` names `{routed}`, an internal command: a command put off is \
                             sent again later, as an actor sends it, so only an external command \
                             is put off"
                        ),
                    ),
                    Some(_) => {}
                }
                if !DEFERRALS.iter().any(|d| reason == d) {
                    found.at(
                        block,
                        reason.span(),
                        format!(
                            "`{reason}` is no reason to put a command off: the reasons are {}, \
                             as in `because HotAggregate`",
                            listed(DEFERRALS)
                        ),
                    );
                }
                if let Some(command) = read.command(routed) {
                    let fields = braced_fields(command_tokens).unwrap_or_default();
                    command_fields(block, command, &fields, command_tokens, "`later`", found);
                }
            }
            reply(context, block, &carried.written[3], found);
        }
        Ending::Rejected(_, Some((routed, error, carries))) => {
            let Some(command) = read.command(routed) else {
                return;
            };
            let Some((_, _, fields)) = command.errors.iter().find(|(_, e, _)| e == error) else {
                found.at(
                    block,
                    error.span(),
                    format!(
                        "`{routed}` has no error `{error}`: its errors are {}; write `rejected: \
                         {routed}::<error>`, or the frame's refusal where the command is rejected \
                         elsewhere: `rejected: NotFound`, `AlreadyExists` or `ChainRejected`",
                        listed(command.errors.iter().map(|(_, e, _)| e))
                    ),
                );
                return;
            };
            let shown = if fields.is_empty() {
                format!("`rejected: {routed}::{error}`")
            } else {
                format!(
                    "`rejected: {routed}::{error} {{ {} }}`",
                    fields
                        .iter()
                        .map(|(f, _)| format!("{f}: .."))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let written: Vec<Ident> = carries
                .as_ref()
                .map(|group| field_names(&group.stream()))
                .unwrap_or_default();
            let declared: Vec<&Ident> = fields.iter().map(|(f, _)| f).collect();
            if let Some(unknown) = written.iter().find(|w| !declared.contains(w)) {
                found.at(
                    block,
                    unknown.span(),
                    format!(
                        "`{routed}::{error}` carries no `{unknown}`: it carries {}, {shown}",
                        listed(&declared)
                    ),
                );
            } else if let Some(missing) = declared.iter().find(|d| !written.contains(d)) {
                found.at(
                    block,
                    error.span(),
                    format!(
                        "`{routed}::{error}` carries `{missing}`, and the scenario names the error \
                         without it: a scenario states the exact error, with the value of each \
                         field it carries, {shown}"
                    ),
                );
            } else if carries.is_some() && fields.is_empty() {
                found.at(
                    block,
                    error.span(),
                    format!("`{routed}::{error}` carries nothing: write {shown}"),
                );
            }
        }
        Ending::Rejected(_, None) | Ending::Untrue | Ending::Unauthorized => {}
    }
}

/// What is wrong with one thing that happened, as `events` of a scenario names it: `Order(OrderId(7)):
/// Cancel::Cancelled`.
fn happened(
    read: &Crate<'_>,
    context: &Context<'_>,
    block: usize,
    (aggregate, keyed, routed, event, fields): (&Ident, bool, &Ident, &Ident, &TokenStream),
    found: &mut Findings,
) {
    let Some(table) = context.table_of(aggregate) else {
        found.at(
            block,
            aggregate.span(),
            format!(
                "`events` names `{aggregate}`, and no table or field of `{}` holds an aggregate \
                 `{aggregate}`: it holds {}",
                context.name,
                listed(context.tables.iter().map(|t| &t.aggregate))
            ),
        );
        return;
    };
    match (&table.key, keyed) {
        (Some(_), false) => found.at(
            block,
            aggregate.span(),
            format!(
                "`{aggregate}` is held by key in `{}`: write the key of the one that changed, \
                 `{aggregate}(<key>): {routed}::{event}`",
                table.name
            ),
        ),
        (None, true) => found.at(
            block,
            aggregate.span(),
            format!(
                "`{aggregate}` is an aggregate alone, named by no key: write `{aggregate}: \
                 {routed}::{event}`"
            ),
        ),
        (Some(_), true) | (None, false) => {}
    }
    // An aggregate no `aggregate!` declares is the compiler's, at the table that holds it.
    if read.aggregate(aggregate).is_none() {
        return;
    }
    let Some(command) = read.command(routed) else {
        found.at(
            block,
            routed.span(),
            format!(
                "`events` names `{routed}`, and no `command!` of this crate is `{routed}`: an \
                 event is named with the command that gives it, `{aggregate}(..): <command>::<event>`"
            ),
        );
        return;
    };
    // A command that changes no aggregate of the crate is refused at its `changes`.
    if read.aggregate(&command.aggregate).is_none() {
        return;
    }
    if command.aggregate != *aggregate {
        found.at(
            block,
            routed.span(),
            format!(
                "`events` names `{routed}` on `{aggregate}`, and `{routed}` changes `{}`: write \
                 `{}(..): {routed}::{event}`",
                command.aggregate, command.aggregate
            ),
        );
        return;
    }
    let Some(arrow) = command.arrows.iter().find(|a| a.event == *event) else {
        let mut events: Vec<&Ident> = Vec::new();
        for arrow in &command.arrows {
            if !events.contains(&&arrow.event) {
                events.push(&arrow.event);
            }
        }
        found.at(
            block,
            event.span(),
            format!(
                "`{routed}` has no event `{event}`: its events are {}",
                listed(&events)
            ),
        );
        return;
    };
    let carried: Vec<&Ident> = arrow.fields.iter().map(|(f, _)| f).collect();
    let shown = if carried.is_empty() {
        format!("`{routed}::{event}`")
    } else {
        format!(
            "`{routed}::{event} {{ {} }}`",
            carried
                .iter()
                .map(|f| format!("{f}: .."))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let written = braced_fields(fields);
    match &written {
        None if !carried.is_empty() => found.at(
            block,
            event.span(),
            format!(
                "`{routed}::{event}` carries {}, and `events` names it without: a scenario states \
                 what each event carries, {shown}",
                listed(&carried)
            ),
        ),
        Some(_) if carried.is_empty() => found.at(
            block,
            event.span(),
            format!("`{routed}::{event}` carries nothing: write {shown}"),
        ),
        Some(written) => {
            if let Some(unknown) = written.iter().find(|w| !carried.contains(w)) {
                found.at(
                    block,
                    unknown.span(),
                    format!(
                        "`{routed}::{event}` carries no `{unknown}`: it carries {}, {shown}",
                        listed(&carried)
                    ),
                );
            } else if let Some(missing) = carried.iter().find(|c| !written.contains(c)) {
                found.at(
                    block,
                    event.span(),
                    format!(
                        "`events` names `{routed}::{event}` without `{missing}`, which it carries: \
                         {shown}"
                    ),
                );
            }
        }
        None => {}
    }
}

/// What is wrong with `reply: Waiting(..)`: what it names is a row of `waiting`, with one value for
/// each type it holds.
fn reply(context: &Context<'_>, block: usize, written: &TokenStream, found: &mut Findings) {
    let trees: Vec<TokenTree> = written.clone().into_iter().collect();
    let [TokenTree::Ident(word), TokenTree::Group(inside)] = trees.as_slice() else {
        return;
    };
    if word != "Waiting" {
        return;
    }
    let inner: Vec<TokenTree> = inside.stream().into_iter().collect();
    let Some(TokenTree::Ident(waited)) = inner.first() else {
        return;
    };
    let rest: TokenStream = inner[1..].iter().cloned().collect();
    let rows: Vec<&Wait> = context.waits().collect();
    match rows.iter().find(|w| w.name == *waited) {
        None => found.at(
            block,
            waited.span(),
            format!(
                "`reply` says the actor waits for `{waited}`, and `waiting` of `{}` has no row \
                 `{waited}`: it names {}; write `reply: Waiting(<one of them>(..))`, or `reply: \
                 Done` where nothing is awaited",
                context.name,
                listed(rows.iter().map(|w| &w.name))
            ),
        ),
        Some(wait) if wait.types.len() != arguments(&rest) => found.at(
            block,
            waited.span(),
            format!(
                "`{waited}` holds {} value(s), and `reply` gives it {}: write one value for each \
                 type it holds, in order",
                wait.types.len(),
                arguments(&rest)
            ),
        ),
        Some(_) => {}
    }
}

/// What a tie uses of the blocks of the crates it ties, read with their own parsers: the event a
/// row of its `policies` follows and the fields the row reads of it, the fields of each entry it
/// issues, the states its facts name of each table they read, and the states and fields of the
/// contexts its invariants refuse; each at the author's word in the tie, with what to write. A tie
/// is a macro that sees only the contexts it names, not their aggregates and commands, which
/// stand in other crates; without this the compiler would say each in its own words, at the tie.
/// `blocks` are the blocks of the tie's crate, `dependencies` those of the crates it depends on.
pub fn tie_names(blocks: &[Block], dependencies: &[Block]) -> Vec<Crossed> {
    let mut read = Crate {
        blocks,
        aggregates: Vec::new(),
        commands: Vec::new(),
        scenarios: Vec::new(),
        values: Vec::new(),
    };
    let mut contexts: Vec<(Ident, Vec<Table>)> = Vec::new();
    for block in dependencies {
        match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::Aggregate(Ok(aggregate)) => read.aggregates.push((0, *aggregate)),
            Parsed::Command(Ok(command)) => read.commands.push((0, *command)),
            Parsed::Declaring {
                read: Ok(declaring),
                ..
            } => {
                contexts.push((declaring.name.clone(), declaring.tables.clone()));
            }
            _ => {}
        }
    }
    let mut found = Findings(Vec::new());
    for (at, block) in blocks.iter().enumerate() {
        let Parsed::Tie(Ok(tie)) = crate::read::block(&block.macro_name, &block.tokens) else {
            continue;
        };
        let mut tables: Vec<Table> = Vec::new();
        for named in std::iter::once(&tie.left).chain(&tie.to) {
            if let Some((_, held)) = contexts.iter().find(|(name, _)| name == named) {
                tables.extend(held.iter().cloned());
            }
        }
        let context = Context {
            block: at,
            name: &tie.left,
            tables: &tables,
            actors: &[],
            pieces: Vec::new(),
        };
        for fact in &tie.facts {
            let mut matches = Vec::new();
            fact_matches(&fact.fact, &context, &mut matches);
            for (table, arms, _, _) in matches {
                let Some(aggregate) = read.aggregate(&table.aggregate) else {
                    continue;
                };
                let where_ = format!("the fact of `{}` in the tie", fact.name);
                for (states, _) in &arms {
                    for state in states {
                        if let Some(message) = pattern_refused(aggregate, state, &where_) {
                            found.at(at, state.name.span(), message);
                        }
                    }
                }
            }
        }
        for group in &tie.policies {
            for (routed, event, fields, thens) in &group.rows {
                if let Some(command) = read.command(routed) {
                    match command.arrows.iter().find(|a| a.event == *event) {
                        None => {
                            let mut events: Vec<&Ident> = Vec::new();
                            for arrow in &command.arrows {
                                if !events.contains(&&arrow.event) {
                                    events.push(&arrow.event);
                                }
                            }
                            found.at(
                                at,
                                event.span(),
                                format!(
                                    "the row `{routed}::{event}` of the tie names `{event}`, and \
                                     `{routed}` has no event `{event}`: its events are {}; write \
                                     the row of the one that issues into the other context, as \
                                     `{routed}::{} => now <entry>(..);`",
                                    listed(&events),
                                    events.first().map(ToString::to_string).unwrap_or_default()
                                ),
                            );
                        }
                        Some(arrow) => {
                            let bound = braced_fields(fields).unwrap_or_default();
                            if let Some(field) = bound
                                .iter()
                                .find(|f| !arrow.fields.iter().any(|(carried, _)| carried == *f))
                            {
                                found.at(
                                    at,
                                    field.span(),
                                    format!(
                                        "the row `{routed}::{event}` of the tie names `{field}`, \
                                         and `{event}` carries no `{field}`: it carries {}; name \
                                         what the row reads of it",
                                        listed(arrow.fields.iter().map(|(f, _)| f))
                                    ),
                                );
                            }
                        }
                    }
                }
                for then in thens.iter().map(Then::inner) {
                    if let Then::Now(issued, _, value) = then
                        && let Some(command) = read.command(issued)
                    {
                        let fields = braced_fields(value).unwrap_or_default();
                        command_fields(
                            at,
                            command,
                            &fields,
                            value,
                            &format!("the row `{routed}::{event}` of the tie"),
                            &mut found,
                        );
                    }
                }
            }
        }
        for invariant in &tie.invariants {
            tables_read(
                &read,
                &context,
                at,
                &invariant.name,
                &invariant.formula,
                &mut found,
            );
            if invariant.broken.name == tie.left {
                written_out(
                    &read,
                    &context,
                    at,
                    &invariant.broken,
                    &format!("the contexts `{}` refuses", invariant.name),
                    &mut found,
                );
            }
        }
    }
    found.0
}
