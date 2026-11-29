//! The blocks a TrustBelt domain is written in, parsed and expanded.
//!
//! A domain is written in five blocks: `value_objects!`, `aggregate!`, `command!`,
//! `bounded_context!` and `scenario!`. Each function here takes the text of one block and writes
//! the implementations of the frame's traits it stands for, inside `verus!`, so that Verus proves
//! them against the frame's obligations. Where an obligation crosses what is written here, a
//! mistake here is a failed proof. The definitions written from the author's text (`consistent`,
//! `transition`, `permitted`, `truthful`, `awaited`, `asked_for`, `reaction`, `sound`, `steady`,
//! `step`) are not proved to say what that text says. The tests of this crate hold it: for each place of each
//! block where the author writes a condition, a value or a decision, a test writes a text of its
//! own there and finds it in the function that place becomes, as formula and as code where both
//! are written, in one block and in a bounded context gathered from parts, so that a macro that
//! wrote `true` there, nothing, or the text of another place fails a test. A reader of
//! `trustbelt expand` sees the rest.
//!
//! How it stays explicit:
//!
//! - a closed set of blocks and fields, each field written, in a fixed order; a field left out is
//!   an error that names it, says what it decides and shows an example; a token left out or
//!   mistyped inside a field is refused at its place, through `fields::Place`, with what the
//!   block wanted there and the line as it takes it (the test of `probe.rs` breaks every token of
//!   the examples' blocks and fails on a message in `syn`'s words alone);
//! - nothing by default: "nothing" is written (`errors: none`, `Paid => nothing`);
//! - a block states nothing of its own: invariants, conditions and decisions are the author's
//!   text, written once and repeated as formula and as code; what follows mechanically (the
//!   dispatch, the weight of a command, the proof bodies of fuel and extensional equality) is
//!   written here;
//! - every token taken from the author's text keeps its span, so an error of the compiler or of
//!   Verus about it points at the line of the block;
//! - a name a block writes beside the author's text is the block's own, made at the macro's site
//!   (`fields::own`), which a name of the author's spelled the same neither reads nor hides; the
//!   author's text reads only the names it binds and `command` in `decide` and in a fact, and a
//!   binding that would hide `command` is refused. Where Verus compares names by their spelling
//!   (`out`, `truthful`) or the name is Rust's (`self`, `Self`), the author's text may not take it.
//!
//! The procedural-macro crate `trustbelt-macros` calls `value_objects`, `aggregate`, `command`,
//! `bounded_context` and `scenario`; the tool can call the `expand_*` functions to print what a
//! block became and to run its rules on it, and `document` to write the document generated from a
//! crate's blocks.

mod across;
mod apart;
pub use apart::reading;
mod aggregate;
mod bounded_context;
mod command;
pub mod document;
mod fact;
mod fields;
mod formula;
mod joins;
mod names;
mod open;
mod operations;
mod port;
mod read;
pub mod reference;
mod scenario;
mod state;
mod tie;
mod told;
mod tree;
mod value_objects;

use proc_macro2::TokenStream;

fn finish(expanded: syn::Result<TokenStream>) -> TokenStream {
    expanded.unwrap_or_else(|error| error.to_compile_error())
}

/// `value_objects!`: the types of the numbers and texts of a domain.
pub fn value_objects(input: TokenStream) -> TokenStream {
    finish(expand_value_objects(input))
}

/// `aggregate!`: an aggregate, its states and their invariants.
pub fn aggregate(input: TokenStream) -> TokenStream {
    finish(expand_aggregate(input))
}

/// `command!`: a command, its events and the decision.
pub fn command(input: TokenStream) -> TokenStream {
    finish(expand_command(input))
}

/// `bounded_context!`: the whole bounded context, or a part of it written in another file.
pub fn bounded_context(input: TokenStream) -> TokenStream {
    finish(expand_bounded_context(input))
}

/// `scenario!`: one command carried out in a stated context.
pub fn scenario(input: TokenStream) -> TokenStream {
    finish(expand_scenario(input))
}

/// What a `value_objects!` block becomes, or why it is refused.
pub fn expand_value_objects(input: TokenStream) -> syn::Result<TokenStream> {
    value_objects::expand(syn::parse2(input)?)
}

/// What an `aggregate!` block becomes, or why it is refused.
pub fn expand_aggregate(input: TokenStream) -> syn::Result<TokenStream> {
    fields::no_self(
        &input,
        "aggregate",
        "An invariant reads the fields of its state by name (`Quoted { member: MemberId, price: \
         Money, due: Day } invariant price <= Money::LIMIT`), and a row of `steps left` or `may \
         become` the names it binds (`Open(order) => order.attempts.count() + 1`).",
    )?;
    fields::typed_closures(&input, &[])?;
    aggregate::expand(syn::parse2(input)?)
}

/// What a `command!` block becomes, or why it is refused.
pub fn expand_command(input: TokenStream) -> syn::Result<TokenStream> {
    fields::no_self(
        &input,
        "command",
        "An arrow reads the fields of its event and the state it binds (`Open(order) => Open { \
         attempts: order.attempts.one_fewer() }`), and `decide` reads the command as `command` \
         and the state it binds (`Open(order) => if command.payment == Payment::Succeeded { Paid \
         } else { nothing }`).",
    )?;
    fields::typed_closures(&input, &[])?;
    command::expand(syn::parse2(input)?)
}

/// What a `bounded_context!` block becomes, or why it is refused. Of the block that declares a
/// context of one block, and of the gathered form with no part left to visit (`gathered`),
/// it is the whole context. Of a part, it is the `macro_rules!` that carries the part's tokens to
/// the block that declares its context, with the `pub(crate) use` a path reaches it by; of a
/// declaring block with parts, the call of its first part's macro, which gathers the context.
pub fn expand_bounded_context(input: TokenStream) -> syn::Result<TokenStream> {
    fields::no_self(
        &input,
        "bounded_context",
        "A fact reads the command as `command`, its key by the name `commands` gives it and a \
         table by its name (`match orders.get(id) { .. }`), and an invariant reads each table by \
         its name (`orders.has(id)`).",
    )?;
    bounded_context::expand_written(input)
}

/// What a `scenario!` block becomes, or why it is refused.
pub fn expand_scenario(input: TokenStream) -> syn::Result<TokenStream> {
    fields::no_self(
        &input,
        "scenario",
        "A scenario writes values only, as `OrderId(7)`, `Address(\"12 Mill Lane\")` and \
         `Booking::Quoted { member: MemberId(1), price: Money(5), due: Day(8) }`.",
    )?;
    fields::typed_closures(&input, &[])?;
    scenario::expand(syn::parse2(input)?)
}

pub use across::{Crossed, DEFERRALS};
pub use names::{CONTEXT_TYPES, Taken};

/// What is wrong between the blocks of a crate, given in the order of its files: a name one block
/// uses that another declares otherwise, or does not declare, found at the line of the author's
/// text with what to write (the rule `known` of the tool); none when a block does not parse.
pub fn across(blocks: &[document::Block]) -> Vec<Crossed> {
    across::across(blocks)
}

/// What a tie of the crate uses of the blocks of the crates it ties, wrongly, at the author's word
/// in the tie with what to write (the rule `known` of the tool); `dependencies` are the blocks of
/// the crates it depends on.
pub fn tie_names(blocks: &[document::Block], dependencies: &[document::Block]) -> Vec<Crossed> {
    across::tie_names(blocks, dependencies)
}

/// Each field of the blocks of a crate, given in the order of its files, whose type is a value
/// no `value_objects!` declares, neither of the crate nor of the crates of shared values it
/// depends on (`shared`, the names of their values), at the author's word, with what to write
/// (the rule `known` of the tool); none when a block does not parse.
pub fn undeclared_types(blocks: &[document::Block], shared: &[String]) -> Vec<Crossed> {
    across::undeclared_types(blocks, shared)
}

/// Each call of an operation, in the blocks of a crate given in the order of its files, on a value
/// of its `value_objects!` that does not have it, where the type of what it is called on is known
/// without inference: at the operation's name, with the operations the value has and how one is
/// declared (the rule `known` of the tool); none when a block does not parse.
pub fn missing_operations(blocks: &[document::Block]) -> Vec<Crossed> {
    operations::missing_operations(blocks)
}
pub use told::EXPLAINING;

/// The names a block's text takes, each as the block writes it, at the place of the author's
/// name it is or is made of: every item it writes at the top of the author's module (a type, a
/// function, a macro), and the functions of a number of `value_objects!`; or why the block does
/// not parse. They come from the functions the expansion writes them with; of a
/// `bounded_context!` written in parts, the declaring block takes what every context writes and
/// what its own entries take, and each part what its entries take and the macro it becomes.
pub fn taken(block: &str, input: TokenStream) -> syn::Result<Vec<Taken>> {
    names::taken(block, input)
}

/// What a block names and where, for the rules of the tool that read every block of a crate
/// together: which states an aggregate has, which arrows a command draws, which aggregates and
/// commands a bounded context holds and which commands its reactions issue. Each name keeps the
/// span of the author's text.
#[derive(Debug, Clone)]
pub enum Shape {
    Aggregate(AggregateShape),
    Command(CommandShape),
    BoundedContext(BoundedContextShape),
    Scenario(ScenarioShape),
}

/// A scenario: its name, where it starts, the command it sends, and whether it ends in `then`, so
/// that another may start after it; and, of one that ends in `then`, each thing that happened as its `events` names it:
/// the aggregate, the command and the event (`Order`, `RecordPayment`, `Paid`).
#[derive(Debug, Clone)]
pub struct ScenarioShape {
    pub name: proc_macro2::Ident,
    pub start: Start,
    /// The command `when` sends, and whether a key is written before it: `RecordPayment(OrderId(7))
    /// { .. }` is `(RecordPayment, true)`, `Adjust { .. }` is `(Adjust, false)`.
    pub sent: (proc_macro2::Ident, bool),
    pub ends_in_then: bool,
    pub events: Vec<(proc_macro2::Ident, proc_macro2::Ident, proc_macro2::Ident)>,
    /// The scenario a context supposed starts after (`rest: after <scenario>`).
    pub supposed_after: Option<proc_macro2::Ident>,
}

/// Where a scenario starts, each with the author's word or name.
#[derive(Debug, Clone)]
pub enum Start {
    /// `given: initial`.
    Initial(proc_macro2::Ident),
    /// `given: after <scenario>`: the scenario named.
    After(proc_macro2::Ident),
    /// `given: supposing <context>`: the word `supposing`.
    Supposed(proc_macro2::Ident),
    /// No `given`: an actor turned away.
    Nowhere,
}

/// An aggregate: its name, its states, the state `initial` builds, and its terminal states (none
/// for an aggregate that is no process).
#[derive(Debug, Clone)]
pub struct AggregateShape {
    pub name: proc_macro2::Ident,
    pub states: Vec<proc_macro2::Ident>,
    pub initial: proc_macro2::Ident,
    pub terminal: Vec<proc_macro2::Ident>,
}

/// A command: its name, the aggregate it changes, and each arrow, from the state it starts at to
/// the state it leads to.
#[derive(Debug, Clone)]
pub struct CommandShape {
    pub name: proc_macro2::Ident,
    pub aggregate: proc_macro2::Ident,
    pub arrows: Vec<(proc_macro2::Ident, proc_macro2::Ident)>,
}

/// A bounded context: the aggregate of each table and each aggregate alone, each command with
/// whether it is internal, and each command a row of `policies` issues at once (`now` or
/// `attempt`), and each row of `policies`.
#[derive(Debug, Clone)]
pub struct BoundedContextShape {
    pub name: proc_macro2::Ident,
    pub held: Vec<proc_macro2::Ident>,
    pub commands: Vec<(proc_macro2::Ident, bool)>,
    /// Each command on an aggregate alone, which a scenario sends with no key.
    pub alone: Vec<proc_macro2::Ident>,
    pub issued: Vec<proc_macro2::Ident>,
    pub rows: Vec<PolicyRowShape>,
}

/// A row of `policies`: the aggregate whose rows it stands in, with the name of its key (none for
/// an aggregate alone), the command and the event, and what it issues, each thing as the author
/// writes its head (`now Pack(..)`, `outside TellClosed(..)`, `later Settle(..) because
/// HotAggregate`); none for `nothing`.
#[derive(Debug, Clone)]
pub struct PolicyRowShape {
    pub aggregate: proc_macro2::Ident,
    pub key: Option<proc_macro2::Ident>,
    pub command: proc_macro2::Ident,
    pub event: proc_macro2::Ident,
    pub issues: Vec<String>,
}

/// The shape of one block, read as the block reads it; `None` for `value_objects!`, which names
/// no state, arrow, command or scenario; or why it does not parse. Of a `bounded_context!` that
/// declares a context, it is its tables and its own entries; of a part, the part's entries, with
/// no table, under the name of its context; of the gathered form with no part left to visit, the
/// whole context. The shapes of a declaring block and of each of its parts hold together what the
/// shape of the whole context holds.
pub fn shape(name: &str, input: TokenStream) -> syn::Result<Option<Shape>> {
    use read::Parsed;
    Ok(match read::block(name, &input) {
        Parsed::Aggregate(aggregate) => Some(Shape::Aggregate(aggregate::shape(&*aggregate?))),
        Parsed::Command(command) => Some(Shape::Command(command::shape(&*command?))),
        Parsed::Scenario(scenario) => Some(Shape::Scenario(scenario::shape(&*scenario?))),
        Parsed::Headless(error) => return Err(error),
        Parsed::Declaring { read, .. } => {
            let declaring = read?;
            let mut shape = bounded_context::shape_of(
                &declaring.name,
                &declaring.tables,
                &declaring.entries.commands,
                &declaring.entries.policies,
            );
            shape.issued.extend(open::entries(declaring.open.as_ref()));
            Some(Shape::BoundedContext(shape))
        }
        Parsed::Part { read, .. } => {
            let part = read?;
            Some(Shape::BoundedContext(bounded_context::shape_of(
                &part.of,
                &[],
                &part.entries.commands,
                &part.entries.policies,
            )))
        }
        Parsed::Gathered(whole) => Some(Shape::BoundedContext(bounded_context::shape(&*whole?))),
        Parsed::ValueObjects(_) | Parsed::Other => None,
        Parsed::Tie(tie) => {
            tie?;
            None
        }
        Parsed::Joins(joins) => {
            joins?;
            None
        }
    })
}

/// What a `bounded_context!` block is, read from its head alone, without expanding it.
pub enum ContextBlock {
    /// The block that declares a context: its name, and each part its `parts` names, in the
    /// order written (none for a context of one block).
    Declaring {
        name: proc_macro2::Ident,
        parts: Vec<PartPath>,
    },
    /// A part, `part applications of Lender;`: its name, and the context it is part of.
    Part {
        name: proc_macro2::Ident,
        of: proc_macro2::Ident,
    },
    /// `@gathered [..] { .. }`: the form the blocks write to carry the parts of a context to the
    /// block that declares it, or `@shown [..] { .. }`, to carry the contexts a tie or a `joins`
    /// names to it. An author never writes either.
    Gathered,
    /// A tie, `tie of Bookings to Members;`: the context it ties, and those it ties it to.
    Tie {
        left: proc_macro2::Ident,
        to: Vec<proc_macro2::Ident>,
    },
    /// Several contexts joined into one, `Hire joins { .. }`: its name, and each row's context
    /// with its tie, none where the row is `untied` or the last.
    Joins {
        name: proc_macro2::Ident,
        rows: Vec<(proc_macro2::Ident, Option<proc_macro2::Ident>)>,
    },
}

/// A part as `parts` names it, `crate::application::context::applications`: the modules after
/// `crate` (`application`, `context`) and the part's name, with the span of the author's last
/// segment.
pub struct PartPath {
    pub module: Vec<proc_macro2::Ident>,
    pub name: proc_macro2::Ident,
}

/// What a `bounded_context!` block is, from its head: the block that declares a context (its
/// name and doc comments, its tables and `parts` are read), a part (`part <name> of <Context>;`),
/// or the gathered form. The rest of the block is not read; a head that does not parse is
/// refused with the block's own message.
pub fn context_block(input: TokenStream) -> syn::Result<ContextBlock> {
    bounded_context::head(input)
}

/// The gathered form of a context with no part left to visit: `@gathered [] { <declaring block> }
/// { <part> } ..`, with the tokens of the block that declares the context and of each part, as
/// written, given in the order its `parts` names them. `expand_bounded_context`, `shape` and the
/// document read it as the whole context: the declaring block's entries, then each part's, field
/// by field. A part out of its place, not named, or of another context is refused there.
pub fn gathered(declaring: &TokenStream, parts: &[TokenStream]) -> TokenStream {
    bounded_context::gathered(declaring, parts)
}

/// The files this copy of the crate was built from, each with its path in the crate's directory:
/// its manifest and every `.rs` file, as the compiler read them.
///
/// The tool expands the blocks with this copy, so that its rules, `trustbelt expand` and the
/// document read what each block becomes; the compiler, and so Verus, expands them with the
/// `trustbelt-dsl` the workspace builds on. The rule `macros` of the tool compares that crate's
/// files, read where cargo builds it from, with these, byte for byte, so that the two are one
/// text: a file that differs, is missing or is added refuses the workspace. A test of this crate
/// holds the list to every `.rs` file of its directory.
pub const FILES: [(&str, &str); 34] = [
    ("Cargo.toml", include_str!("../Cargo.toml")),
    ("src/across.rs", include_str!("across.rs")),
    ("src/aggregate.rs", include_str!("aggregate.rs")),
    ("src/apart.rs", include_str!("apart.rs")),
    ("src/bounded_context.rs", include_str!("bounded_context.rs")),
    ("src/command.rs", include_str!("command.rs")),
    (
        "src/document/complete.rs",
        include_str!("document/complete.rs"),
    ),
    (
        "src/document/mermaid.rs",
        include_str!("document/mermaid.rs"),
    ),
    ("src/document/mod.rs", include_str!("document/mod.rs")),
    ("src/document/model.rs", include_str!("document/model.rs")),
    (
        "src/document/process.rs",
        include_str!("document/process.rs"),
    ),
    ("src/document/tests.rs", include_str!("document/tests.rs")),
    ("src/document/text.rs", include_str!("document/text.rs")),
    ("src/document/tied.rs", include_str!("document/tied.rs")),
    ("src/document/write.rs", include_str!("document/write.rs")),
    ("src/fact.rs", include_str!("fact.rs")),
    ("src/fields.rs", include_str!("fields.rs")),
    ("src/formula.rs", include_str!("formula.rs")),
    ("src/joins.rs", include_str!("joins.rs")),
    ("src/lib.rs", include_str!("lib.rs")),
    ("src/names.rs", include_str!("names.rs")),
    ("src/open.rs", include_str!("open.rs")),
    ("src/operations.rs", include_str!("operations.rs")),
    ("src/port.rs", include_str!("port.rs")),
    ("src/probe.rs", include_str!("probe.rs")),
    ("src/read.rs", include_str!("read.rs")),
    ("src/reference.rs", include_str!("reference.rs")),
    ("src/scenario.rs", include_str!("scenario.rs")),
    ("src/state.rs", include_str!("state.rs")),
    ("src/tests.rs", include_str!("tests.rs")),
    ("src/tie.rs", include_str!("tie.rs")),
    ("src/told.rs", include_str!("told.rs")),
    ("src/tree.rs", include_str!("tree.rs")),
    ("src/value_objects.rs", include_str!("value_objects.rs")),
];

#[cfg(test)]
mod probe;
#[cfg(test)]
mod tests;
