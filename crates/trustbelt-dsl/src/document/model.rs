//! The plain model of a domain, read from its blocks as the frame's parser reads them and from
//! the helper formulas they name, and from nothing else: aggregates with their states, commands
//! with their events, arrows and the decision as the ordered tree it is, the bounded context's
//! tables, actors, commands, requests, the policy of each event and its invariants, the scenarios,
//! the values, and each `spec fn` written by hand that a block calls, directly or through another.
//! Every text in it is the author's: a name, a doc comment, or a condition, value, expression or
//! helper formula printed as written.

use proc_macro2::{TokenStream, TokenTree};
use quote::quote;
use syn::Attribute;

use super::text::{code, code_block};
use crate::bounded_context::{Declaring, Part};
use crate::fields::doc_text;
use crate::read::Parsed;
use crate::state::{StateExpr, StatePat};

/// Why the document cannot be written: the block, where it stands, and the reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    /// The block: its macro, the name it declares and where it stands.
    pub block: String,
    pub message: String,
}

impl std::error::Error for Refusal {}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.block, self.message)
    }
}

/// One block of a crate, as the tool finds it: the name of its macro, its tokens, and where it
/// stands (`src/lib.rs:16`).
pub struct Block {
    pub macro_name: String,
    pub tokens: TokenStream,
    pub at: String,
}

/// A formula written by hand beside the blocks, a `spec fn`, as the tool finds it inside
/// `verus!`: the document prints it when a block's text calls it, directly or through another
/// such formula, since what it says is then part of a statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Helper {
    pub name: String,
    /// Its doc comment, its lines joined as a block's are; `None` when it has none.
    pub doc: Option<String>,
    /// Its signature and body as written, from its first word to its closing brace, its lines
    /// as the author broke them.
    pub written: String,
    /// The names of the functions it calls (`accepted` in `accepted(applications, ..)`), in the
    /// order written.
    pub calls: Vec<String>,
    /// Where it stands: `src/invariants.rs:28`.
    pub at: String,
    /// The crate of shared values it is written in, by its package's name (`pair-values`), or
    /// `None` for a helper of the crate whose document this is.
    pub from: Option<String>,
}

/// A crate of shared values a domain crate depends on: its package's name, and the path from the
/// crate's directory to its document (`../values/DOMAIN.md`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedValues {
    pub package: String,
    pub document: String,
}

/// What is written by hand that the document reads, beside the blocks: the helper formulas, and
/// of each executable `fn` that is the code of a formula (its one `ensures` is `out ==
/// spec_f(..)`) only its name and the formula's, since the formula is what a reader reads. A
/// `proof fn` is never read.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ByHand {
    pub helpers: Vec<Helper>,
    /// `(code, formula, where the code stands)`: `(kept_by_the_desk, spec_kept_by_the_desk,
    /// src/lib.rs:40)`.
    pub codes: Vec<(String, String, String)>,
    /// The crates of shared values the crate depends on, whose values its blocks use and whose
    /// helpers among `helpers` (each with its `from`) its blocks may call.
    pub shared: Vec<SharedValues>,
    /// Each lemma written by hand, a `proof fn`: what the document of a `joins` prints of each
    /// theorem it names.
    pub lemmas: Vec<Lemma>,
}

/// A lemma written by hand beside the blocks: its name, its doc comment, and its statement as
/// written, from `fn` to the brace of its body, `requires` and `ensures` among it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lemma {
    pub name: String,
    pub doc: Option<String>,
    pub statement: String,
    /// Where it stands: `src/lib.rs:40`.
    pub at: String,
}

/// The names a block's text names, in the order written and each once: every name, called
/// (`open_borrower(loans.at(a))`, `f::<T>(x)`, `(f)(x)`), passed as a value, or inside the tokens
/// of a macro (`seq![f(x)]`), but a method or a field (`.at(a)`, `.attempts`) and a function the
/// text declares (`fn count(self)`). A helper formula is named by a block exactly when its name
/// stands in the block's text: a formula is reached through its name alone, however the text
/// calls it, so nothing that calls one is missed; a name that is no formula names none.
pub fn calls(tokens: &TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    calls_into(tokens, &mut out);
    out
}

fn calls_into(tokens: &TokenStream, out: &mut Vec<String>) {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let punct_at =
        |at: usize, c: char| matches!(trees.get(at), Some(TokenTree::Punct(p)) if p.as_char() == c);
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => calls_into(&group.stream(), out),
            TokenTree::Ident(ident) => {
                let after_dot =
                    at > 0 && punct_at(at - 1, '.') && !(at > 1 && punct_at(at - 2, '.'));
                let declared =
                    at > 0 && matches!(&trees[at - 1], TokenTree::Ident(word) if word == "fn");
                let name = ident.to_string();
                let name = name.strip_prefix("r#").map_or(name.clone(), str::to_string);
                if !after_dot && !declared && !out.contains(&name) {
                    out.push(name);
                }
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// The helper formulas a crate's blocks name: every helper the blocks call, and every helper one
/// of these calls, at any depth; the code of a formula a block calls names its formula. These
/// are statements, and the document prints each of them.
pub fn named_helpers<'a>(
    called: impl IntoIterator<Item = &'a str>,
    by_hand: &ByHand,
) -> std::collections::BTreeSet<String> {
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut named = std::collections::BTreeSet::new();
    let mut waiting: Vec<String> = called.into_iter().map(str::to_string).collect();
    while let Some(name) = waiting.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        for (code, formula, _) in &by_hand.codes {
            if *code == name {
                waiting.push(formula.clone());
            }
        }
        for helper in &by_hand.helpers {
            if helper.name == name {
                named.insert(name.clone());
                waiting.extend(helper.calls.iter().cloned());
            }
        }
    }
    named
}

/// Why a helper of a crate of shared values is refused without a doc comment, and what to write:
/// the crate offers each to the contexts that depend on it, and its document prints each.
pub fn undocumented_shared_helper(name: &str) -> String {
    format!(
        "`spec fn {name}` is a statement: a crate of shared values offers each helper formula to \
         the bounded contexts that depend on it, so its `DOMAIN.md` prints it, and so does the \
         document of each context whose blocks call it, and it has no doc comment to print with \
         it. Write above it what it gives, in the words of the business, for a reader who has not \
         seen the code:\n    /// Whether a sum may be charged without a person looking at it: at \
         most the limit of one charge.\n    pub open spec fn within_limit(amount: Money) -> bool \
         {{ .. }}"
    )
}

/// Why a helper the document prints is refused without a doc comment, and what to write.
pub fn undocumented_helper(name: &str) -> String {
    format!(
        "`spec fn {name}` is a statement: a block calls it, directly or through another helper, \
         so `DOMAIN.md` prints it, and it has no doc comment to print with it. Write above it \
         what it gives, in the words of the business, for a reader who has not seen the code, \
         as the lender does:\n    /// The borrower of a loan that is open, and `None` for a \
         loan not opened or closed.\n    pub open spec fn open_borrower(loan: Loan) -> \
         Option<PersonId> {{ .. }}"
    )
}

/// A state in a pattern: its name and what its value is bound to, if anything.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern {
    pub state: String,
    pub binding: Option<String>,
}

/// A state as a value: the aggregate written in front of it, if any, its name and its fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateValue {
    pub aggregate: Option<String>,
    pub state: String,
    pub fields: Option<Vec<(String, String)>>,
}

#[derive(Debug, Clone)]
pub struct State {
    pub name: String,
    /// `None` only for the one state of an aggregate of one state, which is the aggregate itself.
    pub doc: Option<String>,
    /// Each field with its type; `None` for a state that holds nothing.
    pub holds: Option<Vec<(String, String)>>,
    pub invariant: Option<String>,
    /// The value of the state its invariant refuses, beside the invariant.
    pub refused: Option<StateValue>,
}

/// A row of `may become`, as written: the states it comes from, each state it may become
/// (`itself`, written so, for each state it comes from), and what is kept on the way.
#[derive(Debug, Clone)]
pub struct Transition {
    pub from: Vec<Pattern>,
    pub to: Vec<Pattern>,
    pub keeps: Option<String>,
}

#[derive(Debug, Clone)]
pub struct Aggregate {
    pub name: String,
    pub doc: String,
    pub commands: Vec<String>,
    pub one_state: bool,
    pub states: Vec<State>,
    pub initial: StateValue,
    pub terminal: Option<Vec<Pattern>>,
    /// Each row of `steps left` as written: the states it names, and their measure.
    pub steps_left: Option<Vec<(Vec<Pattern>, String)>>,
    pub transitions: Vec<Transition>,
    pub at: String,
}

#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    pub ty: String,
    pub doc: Option<String>,
    /// Whether the field is declared `from facts`: read from the context, not sent, and held true
    /// by the fact of the command's row.
    pub from_facts: bool,
}

#[derive(Debug, Clone)]
pub struct Arrow {
    pub from: Pattern,
    pub to: StateValue,
}

#[derive(Debug, Clone)]
pub struct Event {
    pub name: String,
    pub doc: String,
    /// What the event carries: each field with its type.
    pub carries: Vec<(String, String)>,
    /// Its arrows, in the order written; several from several states.
    pub arrows: Vec<Arrow>,
}

#[derive(Debug, Clone)]
pub struct Error {
    pub name: String,
    pub doc: String,
    /// What the error carries: each field with its type.
    pub carries: Vec<(String, String)>,
}

/// A decision as the author wrote it in `decide`: an ordered tree.
#[derive(Debug, Clone)]
pub enum Decision {
    If {
        condition: String,
        then: Box<Decision>,
        otherwise: Box<Decision>,
    },
    Match {
        on: String,
        arms: Vec<(String, Decision)>,
    },
    /// An event, with the value the decision gives each field it carries.
    Event {
        name: String,
        gives: Vec<(String, String)>,
    },
    Nothing,
    /// An error, with the value the decision gives each field it carries.
    Reject {
        name: String,
        gives: Vec<(String, String)>,
    },
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub states: Vec<Pattern>,
    pub decision: Decision,
}

#[derive(Debug, Clone)]
pub struct Example {
    pub rejected: bool,
    pub name: String,
    /// For the example of an error, the value of each field the error it expects carries.
    pub carries: Vec<(String, String)>,
    pub from: Option<String>,
    pub aggregate: String,
    pub command: String,
}

#[derive(Debug, Clone)]
pub struct Command {
    pub name: String,
    pub doc: String,
    pub fields: Vec<Field>,
    pub aggregate: String,
    pub events: Vec<Event>,
    /// `None` for `errors: none`.
    pub errors: Option<Vec<Error>>,
    pub decide: Vec<Arm>,
    pub examples: Vec<Example>,
    pub at: String,
}

#[derive(Debug, Clone)]
pub struct Table {
    pub name: String,
    pub doc: Option<String>,
    pub aggregate: String,
    /// The type of the keys; `None` for an aggregate alone.
    pub key: Option<String>,
    /// The field that lists the keys in the order their aggregates were created.
    pub listed_in: Option<String>,
}

#[derive(Debug, Clone)]
pub struct Named {
    pub name: String,
    pub doc: String,
    /// The types a request or a thing waited for carries, or the one value an actor carries.
    pub carries: Vec<String>,
}

/// A request: what the context asks of the outside, the types it carries, and the external
/// commands that may answer it, none where its row says `answered by nothing`.
#[derive(Debug, Clone)]
pub struct Request {
    pub name: String,
    pub doc: String,
    pub carries: Vec<String>,
    pub answered_by: Vec<String>,
}

/// One actor who may send an external command, with the value it must carry as written
/// (`command.buyer`), for an actor that carries who it is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sender {
    pub actor: String,
    pub carries: Option<String>,
}

/// Who may send an external command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SentBy {
    /// `sent by anyone`: every actor of the context.
    Anyone,
    /// Each actor named; none for an internal command.
    Listed(Vec<Sender>),
}

impl SentBy {
    /// Whether the actor of this name may send the command, as one of every actor or by name.
    pub fn names(&self, actor: &str) -> bool {
        match self {
            SentBy::Anyone => true,
            SentBy::Listed(listed) => listed.iter().any(|sender| sender.actor == actor),
        }
    }
}

/// How a fact reads a table: one aggregate by its key, or every aggregate; or an aggregate alone,
/// by its name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Read {
    ByKey {
        table: String,
        key: String,
    },
    Walk {
        table: String,
    },
    Alone {
        aggregate: String,
    },
    /// For each element of a list the command carries, one aggregate by its key.
    EachByKey {
        list: String,
        table: String,
        key: String,
    },
    /// A question written by hand: the helper formula, and the tables it is given.
    ByHand {
        formula: String,
        tables: Vec<String>,
    },
}

#[derive(Debug, Clone)]
pub struct Fact {
    /// What the fact is, the doc comment of the command's row.
    pub doc: String,
    /// The fact as written, with each arm of a `match` on a line of its own.
    pub text: String,
    /// Each way it reads a table, in the order written, each once.
    pub reads: Vec<Read>,
}

/// One row of `waiting`: what a state waits for, and the requests that bring the answer.
#[derive(Debug, Clone)]
pub struct Wait {
    pub name: String,
    pub doc: String,
    /// The types it holds.
    pub carries: Vec<String>,
    /// Its value as written, `Payment(id)`.
    pub told: String,
    pub table: String,
    /// The name the row binds the key to.
    pub key: String,
    /// The states it holds for, as written.
    pub states: Vec<Pattern>,
    /// The requests it is asked by, each as written, `AskPayment(id)`.
    pub asked: Vec<String>,
}

/// One row of `waiting` of states that wait for nothing.
#[derive(Debug, Clone)]
pub struct Idle {
    pub table: String,
    /// The name the row binds the key to.
    pub key: String,
    /// The states it holds for, as written.
    pub states: Vec<Pattern>,
}

#[derive(Debug, Clone)]
pub struct Routed {
    pub name: String,
    pub external: bool,
    /// The name its key is bound to, and the key's type; `None` for a command on an aggregate
    /// alone.
    pub key: Option<(String, String)>,
    pub creates: bool,
    pub table: String,
    pub sent_by: SentBy,
    pub facts: Option<Fact>,
}

/// One thing the policy of an event issues, with the command's key and the command or the
/// request's arguments as written (`Pack(id) {}`, `Ship(id, address, items)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Then {
    Now {
        routed: String,
        written: String,
    },
    Attempt {
        routed: String,
        written: String,
    },
    Outside {
        request: String,
        written: String,
    },
    Later {
        routed: String,
        written: String,
        because: String,
    },
    /// `each attendees, |attendee: MemberId| now Certify(attendee)`: one thing for each element of
    /// a list the event carries, `binds` the closure as written, `|attendee: MemberId|`, and `item`
    /// what it issues for an element, never an `Each`.
    Each {
        list: String,
        binds: String,
        item: Box<Then>,
    },
}

impl Then {
    /// What this issues for one element where it is an `Each`, and itself otherwise.
    pub fn inner(&self) -> &Then {
        match self {
            Then::Each { item, .. } => item,
            Then::Now { .. } | Then::Attempt { .. } | Then::Outside { .. } | Then::Later { .. } => {
                self
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct Row {
    pub command: String,
    pub event: String,
    /// The pattern of the event's fields, as written, when it carries any (`{ due, .. }`).
    pub binds: Option<String>,
    pub thens: Vec<Then>,
}

/// The rows of `policies` for one aggregate.
#[derive(Debug, Clone)]
pub struct Policies {
    pub aggregate: String,
    pub key: Option<String>,
    pub rows: Vec<Row>,
}

#[derive(Debug, Clone)]
pub struct Invariant {
    pub name: String,
    pub doc: String,
    pub text: String,
    /// The context the invariant refuses, as written.
    pub broken: String,
}

#[derive(Debug, Clone)]
pub struct BoundedContext {
    pub name: String,
    pub doc: String,
    pub tables: Vec<Table>,
    pub actors: Vec<Named>,
    pub commands: Vec<Routed>,
    pub requests: Vec<Request>,
    pub waiting: Vec<Wait>,
    pub idle: Vec<Idle>,
    pub policies: Vec<Policies>,
    pub invariants: Vec<Invariant>,
    /// Each external command, and the lemma written by hand that proves it keeps the
    /// invariants (`proved by`): `None` where the block proves its one step.
    pub proofs: Vec<(String, Option<String>)>,
    pub examples: Vec<(String, String)>,
    pub at: String,
}

#[derive(Debug, Clone)]
pub enum Ending {
    Carried {
        then: String,
        happened: Vec<String>,
        sent: Vec<String>,
        later: Vec<String>,
        reply: String,
        /// The lemma written by hand that proves the ending, where the scenario names one
        /// (`proved by`).
        proved_by: Option<String>,
    },
    /// `rejected: Command::Error`, with the error's fields as written inside its braces (`owed:
    /// Paise(5)`, or empty for an error that carries nothing).
    Rejected((String, String, String)),
    /// `rejected: NotFound`, `AlreadyExists` or `ChainRejected`: the frame's refusal, by its name.
    Refused(String),
    Untrue,
    Unauthorized,
}

/// Where a story starts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Start {
    /// The context before anything happened (`given: initial`).
    Initial,
    /// The context the story of this name ends in (`given: after <scenario>`).
    After(String),
    /// A context written out, as written, which no command need reach (`given: supposing ..`),
    /// and the story whose ending it starts from where it ends `rest: after <scenario>`.
    Supposed(String, Option<String>),
}

#[derive(Debug, Clone)]
pub struct Scenario {
    pub name: String,
    pub doc: String,
    /// Where it starts; `None` for an actor turned away, which starts nowhere.
    pub given: Option<Start>,
    pub actor: String,
    /// The value the actor carries, as written (`BuyerId(1)`), for an actor that carries one.
    pub carries: Option<String>,
    pub routed: String,
    /// The command as written: `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`.
    pub sent: String,
    pub ending: Ending,
}

#[derive(Debug, Clone)]
pub struct Member {
    pub name: String,
    pub doc: Option<String>,
    /// As written: the value of a constant, the type of a field, what a variant carries, or the
    /// whole of an operation.
    pub written: String,
}

#[derive(Debug, Clone)]
pub enum ValueKind {
    /// A number: the integer it holds, its constants and its operations.
    Number {
        holds: String,
        constants: Vec<Member>,
        operations: Vec<Member>,
    },
    /// A choice among its variants, each with what it carries.
    Choice { variants: Vec<Member> },
    /// A record of its fields.
    Record { fields: Vec<Member> },
    /// A text, stored and compared and never looked into.
    Text,
    /// A list of a value of the domain, as written (`Line`), and the most it holds.
    List { element: String, most: String },
}

#[derive(Debug, Clone)]
pub struct Value {
    pub name: String,
    pub doc: String,
    pub kind: ValueKind,
}

/// The whole model of one domain crate.
#[derive(Debug, Clone)]
pub struct Model {
    pub package: String,
    pub context: BoundedContext,
    /// In the order the context lists its tables.
    pub aggregates: Vec<Aggregate>,
    /// In the order of the crate's files.
    pub commands: Vec<Command>,
    pub values: Vec<Value>,
    pub scenarios: Vec<Scenario>,
    /// The helper formulas the blocks name, in the order of the crate's files, then those of the
    /// crates of shared values it depends on.
    pub helpers: Vec<Helper>,
    /// The crates of shared values it depends on, whose values its blocks use.
    pub shared: Vec<SharedValues>,
}

impl Model {
    pub fn aggregate(&self, name: &str) -> Option<&Aggregate> {
        self.aggregates.iter().find(|s| s.name == name)
    }

    pub fn command(&self, name: &str) -> Option<&Command> {
        self.commands.iter().find(|c| c.name == name)
    }

    pub fn routed(&self, name: &str) -> Option<&Routed> {
        self.context.commands.iter().find(|a| a.name == name)
    }

    /// The row of `policies` for an event of a command.
    pub fn row(&self, command: &Command, event: &str) -> Option<&Row> {
        self.context
            .policies
            .iter()
            .filter(|f| f.aggregate == command.aggregate)
            .flat_map(|f| f.rows.iter())
            .find(|r| r.command == command.name && r.event == event)
    }
}

fn doc(docs: &[Attribute]) -> Option<String> {
    doc_text(docs)
}

fn pattern(state: &StatePat) -> Pattern {
    Pattern {
        state: state.name.to_string(),
        binding: state.binding.as_ref().map(|b| b.to_string()),
    }
}

fn state_value(state: &StateExpr) -> StateValue {
    StateValue {
        aggregate: state.aggregate.as_ref().map(|s| s.to_string()),
        state: state.name.to_string(),
        fields: state.fields.as_ref().map(|fields| {
            fields
                .iter()
                .map(|(field, value)| (field.to_string(), code(value)))
                .collect()
        }),
    }
}

/// A state as a value, as written: `Open { attempts: Attempts::THREE }`, with `{ card }` where
/// the value of a field is the name of the field, as Rust writes it.
pub fn state_written(state: &StateValue) -> String {
    let mut out = String::new();
    if let Some(aggregate) = &state.aggregate {
        out.push_str(aggregate);
        out.push_str("::");
    }
    out.push_str(&state.state);
    if let Some(fields) = &state.fields {
        if fields.is_empty() {
            out.push_str(" {}");
        } else {
            let written: Vec<String> = fields
                .iter()
                .map(|(field, value)| {
                    if field == value {
                        field.clone()
                    } else {
                        format!("{field}: {value}")
                    }
                })
                .collect();
            out.push_str(&format!(" {{ {} }}", written.join(", ")));
        }
    }
    out
}

fn decision(tree: &crate::tree::Tree) -> Decision {
    use crate::tree::Tree;
    match tree {
        Tree::If {
            condition,
            then,
            otherwise,
        } => Decision::If {
            condition: code(condition),
            then: Box::new(decision(then)),
            otherwise: Box::new(decision(otherwise)),
        },
        Tree::Match { on, arms } => Decision::Match {
            on: code(on),
            arms: arms
                .iter()
                .map(|(pattern, tree)| (code(pattern), decision(tree)))
                .collect(),
        },
        Tree::Event(name, fields) => Decision::Event {
            name: name.to_string(),
            gives: fields
                .iter()
                .map(|(field, value)| (field.to_string(), code(value)))
                .collect(),
        },
        Tree::Nothing(_) => Decision::Nothing,
        Tree::Reject(error, fields) => Decision::Reject {
            name: error.to_string(),
            gives: fields
                .iter()
                .map(|(field, value)| (field.to_string(), code(value)))
                .collect(),
        },
    }
}

/// The items of a written list, `[a, b]`, each as written.
fn items(list: &TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    for tree in list.clone() {
        if let TokenTree::Group(group) = tree {
            let mut current = TokenStream::new();
            for inner in group.stream() {
                if matches!(&inner, TokenTree::Punct(p) if p.as_char() == ',') {
                    if !current.is_empty() {
                        out.push(code(&current));
                    }
                    current = TokenStream::new();
                } else {
                    current.extend([inner]);
                }
            }
            if !current.is_empty() {
                out.push(code(&current));
            }
        }
    }
    out
}

/// How a fact reads tables: `table.get(key)` and `table.any(..)` where `table` is a table of the
/// context, and an aggregate alone (`alone`) by its name, in the order written, each once.
fn reads(tokens: &TokenStream, tables: &[String], alone: &[String], out: &mut Vec<Read>) {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut skip = 0;
    for (at, tree) in trees.iter().enumerate() {
        if skip > 0 {
            skip -= 1;
            continue;
        }
        let names_a_table = |group: &proc_macro2::Group| {
            let mut inner = Vec::new();
            reads(&group.stream(), tables, &[], &mut inner);
            inner
        };
        // `command.lines.all(..)`: each read by key inside, for each element of the list.
        if let (
            TokenTree::Ident(command),
            Some(TokenTree::Punct(dot)),
            Some(TokenTree::Ident(field)),
            Some(TokenTree::Punct(again)),
            Some(TokenTree::Ident(method)),
            Some(TokenTree::Group(group)),
        ) = (
            tree,
            trees.get(at + 1),
            trees.get(at + 2),
            trees.get(at + 3),
            trees.get(at + 4),
            trees.get(at + 5),
        ) && command == "command"
            && dot.as_char() == '.'
            && again.as_char() == '.'
            && (method == "all" || method == "any")
        {
            let inner = names_a_table(group);
            if !inner.is_empty() {
                for read in inner {
                    let read = match read {
                        Read::ByKey { table, key } => Read::EachByKey {
                            list: format!("command.{field}"),
                            table,
                            key,
                        },
                        other => other,
                    };
                    if !out.contains(&read) {
                        out.push(read);
                    }
                }
                skip = 5;
                continue;
            }
        }
        // `spec_fits(accounts, command)`: a question written by hand.
        if let (TokenTree::Ident(formula), Some(TokenTree::Group(group))) =
            (tree, trees.get(at + 1))
            && formula.to_string().starts_with("spec_")
            && group.delimiter() == proc_macro2::Delimiter::Parenthesis
        {
            let given: Vec<String> = group
                .stream()
                .into_iter()
                .filter_map(|t| match t {
                    TokenTree::Ident(name) if tables.contains(&name.to_string()) => {
                        Some(name.to_string())
                    }
                    _ => None,
                })
                .collect();
            if !given.is_empty() {
                let read = Read::ByHand {
                    formula: formula.to_string(),
                    tables: given,
                };
                if !out.contains(&read) {
                    out.push(read);
                }
                skip = 1;
                continue;
            }
        }
        match tree {
            TokenTree::Ident(name)
                if alone.contains(&name.to_string())
                    && !(at > 0
                        && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.')) =>
            {
                let read = Read::Alone {
                    aggregate: name.to_string(),
                };
                if !out.contains(&read) {
                    out.push(read);
                }
            }
            TokenTree::Ident(table) if tables.contains(&table.to_string()) => {
                let dot =
                    matches!(trees.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == '.');
                let Some(TokenTree::Ident(method)) = trees.get(at + 2) else {
                    continue;
                };
                let method = method.to_string();
                let Some(TokenTree::Group(arguments)) = trees.get(at + 3) else {
                    continue;
                };
                if !dot {
                    continue;
                }
                let read = if method == "get" {
                    Read::ByKey {
                        table: table.to_string(),
                        key: code(&arguments.stream()),
                    }
                } else if method == "any" {
                    Read::Walk {
                        table: table.to_string(),
                    }
                } else {
                    continue;
                };
                if !out.contains(&read) {
                    out.push(read);
                }
            }
            TokenTree::Group(group) => reads(&group.stream(), tables, alone, out),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

fn then(then: &crate::bounded_context::Then) -> Then {
    use crate::bounded_context::Then as Written;
    let command_written =
        |routed: &proc_macro2::Ident, key: &Option<syn::Expr>, value: &TokenStream| {
            let command: TokenStream = value.clone().into_iter().skip(1).collect();
            // A command that carries nothing is written by its name and key alone.
            let fields = if command.is_empty() {
                String::new()
            } else {
                format!(" {}", code(&command))
            };
            match key {
                Some(key) => format!("{routed}({}){fields}", code(key)),
                None => format!("{routed}{fields}"),
            }
        };
    match then {
        Written::Now(routed, key, value) => Then::Now {
            routed: routed.to_string(),
            written: command_written(routed, key, value),
        },
        Written::Attempt(routed, key, value) => Then::Attempt {
            routed: routed.to_string(),
            written: command_written(routed, key, value),
        },
        Written::Outside(request, arguments) => Then::Outside {
            request: request.to_string(),
            written: format!("{request}{}", code(arguments)),
        },
        Written::Later(routed, key, value, because) => Then::Later {
            routed: routed.to_string(),
            written: command_written(routed, key, value),
            because: because.to_string(),
        },
        Written::Each(each) => Then::Each {
            list: each.list.to_string(),
            binds: format!(
                "|{}: {}|",
                each.element,
                code(&quote::ToTokens::to_token_stream(&each.ty))
            ),
            item: Box::new(self::then(&each.item)),
        },
    }
}

fn refusal(block: &Block, name: &str, error: &syn::Error) -> Refusal {
    Refusal {
        block: format!("`{}!` {name} at {}", block.macro_name, block.at),
        message: error.to_string(),
    }
}

/// The name a block declares, for a refusal before it is read.
fn first_name(tokens: &TokenStream) -> String {
    tokens
        .clone()
        .into_iter()
        .find_map(|tree| match tree {
            TokenTree::Ident(ident) => Some(ident.to_string()),
            TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => None,
        })
        .unwrap_or_default()
}

/// The block that declares the context of a crate, as read: written by the author, with the
/// name its head gives and the parts its `parts` names, or the gathered form, which holds its
/// parts already.
enum Declared<'a> {
    Written {
        block: &'a Block,
        name: String,
        named: Vec<crate::PartPath>,
        read: syn::Result<Box<Declaring>>,
    },
    Gathered {
        block: &'a Block,
        whole: Box<crate::bounded_context::BoundedContext>,
    },
}

/// The context of a crate: its declaring block joined with its parts, by name, in the order of
/// its `parts`, as the blocks join them where they gather the context (`bounded_context::whole`).
/// A part of no context the crate declares, a part `parts` does not name, two parts of one name,
/// and a name in `parts` no block is, are refused.
fn whole_context(
    declaring: Option<Declared<'_>>,
    parts: &[(&Block, Box<Part>)],
) -> Result<Option<BoundedContext>, Refusal> {
    let part_refusal = |block: &Block, part: &Part, message: String| Refusal {
        block: format!(
            "`bounded_context!` part {} of {} at {}",
            part.name, part.of, block.at
        ),
        message,
    };
    let Some(declared) = declaring else {
        return match parts.first() {
            Some((block, part)) => {
                let (name, of) = (&part.name, &part.of);
                Err(part_refusal(
                    block,
                    part,
                    format!(
                        "the crate has no `bounded_context!` that declares `{of}`, whose part \
                         this is: a part is read with the block that declares its context. \
                         Write that block, with this part in its `parts` (as in `parts: \
                         crate::loan::context::{name},` for a part in `src/loan/context.rs`), \
                         or write `part {name} of <the crate's context>;`"
                    ),
                ))
            }
            None => Ok(None),
        };
    };
    let (block, context, named) = match &declared {
        Declared::Written {
            block, name, named, ..
        } => (*block, name.clone(), named.as_slice()),
        Declared::Gathered { block, whole } => (*block, whole.name.to_string(), &[][..]),
    };
    for (at, (block, part)) in parts.iter().enumerate() {
        let (name, of) = (&part.name, &part.of);
        if *of != context {
            return Err(part_refusal(
                block,
                part,
                format!(
                    "the crate declares the context `{context}` and no context `{of}`: write \
                     `part {name} of {context};`, and name it in `parts` of `{context}`"
                ),
            ));
        }
        if parts[..at].iter().any(|(_, earlier)| earlier.name == *name) {
            return Err(part_refusal(
                block,
                part,
                format!(
                    "two parts of `{context}` are named `{name}`: `parts` names a part by its \
                     name, so give each part a name of its own"
                ),
            ));
        }
        if !named.iter().any(|path| path.name == *name) {
            return Err(part_refusal(
                block,
                part,
                format!(
                    "`parts` of `{context}` does not name the part `{name}`, so nothing reads \
                     it: add its path to `parts`, as in `parts: crate::loan::context::{name},` \
                     for a part in `src/loan/context.rs`"
                ),
            ));
        }
    }
    let mut ordered: Vec<(&Block, Part)> = Vec::new();
    for path in named {
        match parts.iter().find(|(_, part)| path.name == part.name) {
            Some((part_block, part)) => ordered.push((part_block, (**part).clone())),
            None => {
                let written: Vec<String> = path.module.iter().map(|m| m.to_string()).collect();
                return Err(Refusal {
                    block: format!("`bounded_context!` {context} at {}", block.at),
                    message: format!(
                        "`parts` names the part `{name}` (`crate::{}{name}`), and no block of \
                         the crate is `part {name} of {context};`: write it in the module the \
                         path names, for example:\n    {}\nor take its path out of `parts`",
                        written.iter().map(|m| format!("{m}::")).collect::<String>(),
                        crate::bounded_context::PART_EXAMPLE
                            .replace(
                                "part orders of Shop",
                                &format!("part {} of {context}", path.name)
                            )
                            .replace("What the lender does with a loan.", "What the part holds."),
                        name = path.name,
                    ),
                });
            }
        }
    }
    let fail = |error: syn::Error| refusal(block, &context, &error);
    let whole = match declared {
        Declared::Gathered { whole, .. } => *whole,
        Declared::Written { read, .. } => {
            let declaring = *read.map_err(fail)?;
            // A closure of a part is refused as the blocks refuse it where they gather the
            // context.
            if !ordered.is_empty() {
                let tables: Vec<proc_macro2::Ident> =
                    declaring.tables.iter().map(|t| t.name.clone()).collect();
                crate::fields::typed_closures(&block.tokens, &tables).map_err(fail)?;
                for (part, _) in &ordered {
                    crate::fields::typed_closures(&part.tokens, &tables).map_err(fail)?;
                }
            }
            let parts = ordered.into_iter().map(|(_, part)| part).collect();
            crate::bounded_context::whole(declaring, parts).map_err(fail)?
        }
    };
    whole.documented().map_err(fail)?;
    Ok(Some(context_of(&whole, &block.at)))
}

/// What the blocks of a crate hold, before the context orders the aggregates.
struct Gathered {
    context: Option<BoundedContext>,
    aggregates: Vec<Aggregate>,
    commands: Vec<Command>,
    values: Vec<Value>,
    scenarios: Vec<Scenario>,
}

/// The model of a crate, from its blocks in the order of its files and the helper formulas they
/// name. `None` when the crate has no `bounded_context!`: the document is that of a bounded
/// context.
pub fn model(package: &str, blocks: &[Block], by_hand: &ByHand) -> Result<Option<Model>, Refusal> {
    let mut read = Gathered {
        context: None,
        aggregates: Vec::new(),
        commands: Vec::new(),
        values: Vec::new(),
        scenarios: Vec::new(),
    };
    // The block that declares the context, and each part.
    let mut declaring: Option<Declared<'_>> = None;
    let mut parts: Vec<(&Block, Box<Part>)> = Vec::new();
    for block in blocks {
        let name = first_name(&block.tokens);
        let fail = |error: syn::Error| refusal(block, &name, &error);
        let second = |name: &dyn std::fmt::Display| Refusal {
            block: format!("`bounded_context!` {name} at {}", block.at),
            message: "a crate holds one `bounded_context!` that declares a context; this is a \
                      second"
                .to_string(),
        };
        match crate::read::block(&block.macro_name, &block.tokens) {
            Parsed::ValueObjects(value_objects) => {
                let value_objects = value_objects.map_err(fail)?;
                value_objects.documented().map_err(fail)?;
                read.values.extend(value_objects.items.iter().map(value));
            }
            Parsed::Aggregate(aggregate) => {
                let aggregate = aggregate.map_err(fail)?;
                aggregate.documented().map_err(fail)?;
                read.aggregates.push(aggregate_of(&aggregate, &block.at));
            }
            Parsed::Command(command) => {
                let command = command.map_err(fail)?;
                command.documented().map_err(fail)?;
                read.commands.push(command_of(&command, &block.at));
            }
            Parsed::Headless(error) => return Err(fail(error)),
            Parsed::Part {
                name,
                of,
                read: part,
            } => {
                let shown = format!("part {name} of {of}");
                let part = part.map_err(|error| refusal(block, &shown, &error))?;
                part.documented()
                    .map_err(|error| refusal(block, &shown, &error))?;
                parts.push((block, part));
            }
            Parsed::Declaring {
                name: context,
                parts: named,
                read: written,
            } => {
                if declaring.is_some() {
                    return Err(second(&context));
                }
                declaring = Some(Declared::Written {
                    block,
                    name: context.to_string(),
                    named,
                    read: written,
                });
            }
            Parsed::Gathered(whole) => {
                if declaring.is_some() {
                    return Err(second(&name));
                }
                declaring = Some(Declared::Gathered {
                    block,
                    whole: whole.map_err(fail)?,
                });
            }
            Parsed::Scenario(scenario) => {
                let scenario = scenario.map_err(fail)?;
                scenario.documented().map_err(fail)?;
                read.scenarios.push(scenario_of(&scenario));
            }
            // A tie and a `joins` have a document of their own (`tied`).
            Parsed::Tie(_) | Parsed::Joins(_) => {}
            Parsed::Other => {
                let other = &block.macro_name;
                return Err(Refusal {
                    block: format!("`{other}!` at {}", block.at),
                    message: format!("`{other}!` is not one of the frame's blocks"),
                });
            }
        }
    }
    read.context = whole_context(declaring, &parts)?;
    let Some(context) = read.context else {
        return Ok(None);
    };
    // The aggregates in the order the context lists its tables; an aggregate no table holds is
    // refused, since the document would have nowhere to show it.
    let mut aggregates = Vec::new();
    for table in &context.tables {
        match read.aggregates.iter().find(|s| s.name == table.aggregate) {
            Some(aggregate)
                if !aggregates
                    .iter()
                    .any(|s: &Aggregate| s.name == aggregate.name) =>
            {
                aggregates.push(aggregate.clone())
            }
            Some(_) => {}
            None => {
                return Err(Refusal {
                    block: format!("`bounded_context!` {} at {}", context.name, context.at),
                    message: format!(
                        "the table `{}` holds `{}`, and the crate has no `aggregate!` of that name",
                        table.name, table.aggregate
                    ),
                });
            }
        }
    }
    for aggregate in &read.aggregates {
        if !aggregates.iter().any(|s| s.name == aggregate.name) {
            return Err(Refusal {
                block: format!("`aggregate!` {} at {}", aggregate.name, aggregate.at),
                message: format!(
                    "no table of `{}` holds `{}`: the document shows an aggregate where the \
                     context holds it",
                    context.name, aggregate.name
                ),
            });
        }
    }
    for command in &read.commands {
        let Some(aggregate) = aggregates.iter().find(|s| s.name == command.aggregate) else {
            return Err(Refusal {
                block: format!("`command!` {} at {}", command.name, command.at),
                message: format!(
                    "`{}` changes `{}`, which the context does not hold",
                    command.name, command.aggregate
                ),
            });
        };
        if !aggregate.commands.contains(&command.name) {
            return Err(Refusal {
                block: format!("`command!` {} at {}", command.name, command.at),
                message: format!(
                    "`{}` is not among the commands that change `{}` (`handles`)",
                    command.name, aggregate.name
                ),
            });
        }
    }
    for aggregate in &aggregates {
        for command in &aggregate.commands {
            if !read.commands.iter().any(|c| &c.name == command) {
                return Err(Refusal {
                    block: format!("`aggregate!` {} at {}", aggregate.name, aggregate.at),
                    message: format!("the crate has no `command!` `{command}`"),
                });
            }
        }
    }
    // The helper formulas the blocks call, at any depth, each with its doc comment.
    let called: Vec<String> = blocks
        .iter()
        .flat_map(|block| calls(&block.tokens))
        .collect();
    let named = named_helpers(called.iter().map(String::as_str), by_hand);
    let mut helpers = Vec::new();
    // The crate's own first, then those of the crates of shared values, each in its order.
    let ordered = by_hand
        .helpers
        .iter()
        .filter(|h| h.from.is_none())
        .chain(by_hand.helpers.iter().filter(|h| h.from.is_some()));
    for helper in ordered.filter(|h| named.contains(&h.name)) {
        if helper.doc.is_none() {
            let message = match &helper.from {
                None => undocumented_helper(&helper.name),
                Some(_) => undocumented_shared_helper(&helper.name),
            };
            return Err(Refusal {
                block: format!("`spec fn {}` at {}", helper.name, helper.at),
                message,
            });
        }
        if !helpers.iter().any(|h: &Helper| h.name == helper.name) {
            helpers.push(helper.clone());
        }
    }
    Ok(Some(Model {
        package: package.to_string(),
        context,
        aggregates,
        commands: read.commands,
        values: read.values,
        scenarios: read.scenarios,
        helpers,
        shared: by_hand.shared.clone(),
    }))
}

/// What the document of a crate of shared values shows: the crate, its values in the order of
/// its files, and every helper formula it writes, each offered to the contexts that depend on it.
#[derive(Debug, Clone)]
pub struct Values {
    pub package: String,
    pub values: Vec<Value>,
    pub helpers: Vec<Helper>,
}

/// The model of a crate of shared values, from its blocks in the order of its files and its
/// helper formulas: `None` when the crate holds no block, or a block of a bounded context
/// (`aggregate!`, `command!`, `bounded_context!`, `scenario!`).
pub fn values_model(
    package: &str,
    blocks: &[Block],
    by_hand: &ByHand,
) -> Result<Option<Values>, Refusal> {
    if blocks.is_empty() || blocks.iter().any(|b| b.macro_name != "value_objects") {
        return Ok(None);
    }
    let mut values = Vec::new();
    for block in blocks {
        let name = first_name(&block.tokens);
        let fail = |error: syn::Error| refusal(block, &name, &error);
        let value_objects: crate::value_objects::ValueObjects =
            syn::parse2(block.tokens.clone()).map_err(fail)?;
        value_objects.documented().map_err(fail)?;
        values.extend(value_objects.items.iter().map(value));
    }
    let mut helpers = Vec::new();
    for helper in by_hand.helpers.iter().filter(|h| h.from.is_none()) {
        if helper.doc.is_none() {
            return Err(Refusal {
                block: format!("`spec fn {}` at {}", helper.name, helper.at),
                message: undocumented_shared_helper(&helper.name),
            });
        }
        helpers.push(helper.clone());
    }
    Ok(Some(Values {
        package: package.to_string(),
        values,
        helpers,
    }))
}

fn value(item: &crate::value_objects::Value) -> Value {
    use crate::value_objects::Value as Written;
    match item {
        Written::Number(number) => Value {
            name: number.name.to_string(),
            doc: doc(&number.docs).unwrap_or_default(),
            kind: ValueKind::Number {
                holds: code(&number.holds),
                constants: number
                    .constants
                    .iter()
                    .map(|(docs, name, literal)| Member {
                        name: name.to_string(),
                        doc: doc(docs),
                        written: literal.to_string(),
                    })
                    .collect(),
                operations: number
                    .operations
                    .iter()
                    .map(|operation| {
                        let name = &operation.name;
                        let parameters = operation
                            .parameters
                            .iter()
                            .map(|(p, t)| quote! { , #p: #t });
                        let gives = &operation.gives;
                        let body = &operation.body;
                        let written = quote! { fn #name(self #(#parameters)*) -> #gives { #body } };
                        Member {
                            name: name.to_string(),
                            doc: doc(&operation.docs),
                            written: code(&written),
                        }
                    })
                    .collect(),
            },
        },
        Written::Choice {
            docs,
            name,
            variants,
        } => Value {
            name: name.to_string(),
            doc: doc(docs).unwrap_or_default(),
            kind: ValueKind::Choice {
                variants: variants
                    .iter()
                    .map(|(docs, variant, fields)| {
                        let fields = fields.iter().map(|(f, t)| quote! { #f: #t });
                        let written = if fields.len() == 0 {
                            variant.to_string()
                        } else {
                            code(&quote! { #variant { #(#fields),* } })
                        };
                        Member {
                            name: variant.to_string(),
                            doc: doc(docs),
                            written,
                        }
                    })
                    .collect(),
            },
        },
        Written::Record { docs, name, fields } => Value {
            name: name.to_string(),
            doc: doc(docs).unwrap_or_default(),
            kind: ValueKind::Record {
                fields: fields
                    .iter()
                    .map(|(docs, field, ty)| Member {
                        name: field.to_string(),
                        doc: doc(docs),
                        written: code(ty),
                    })
                    .collect(),
            },
        },
        Written::Text { docs, name } => Value {
            name: name.to_string(),
            doc: doc(docs).unwrap_or_default(),
            kind: ValueKind::Text,
        },
        Written::List {
            docs,
            name,
            element,
            most,
        } => Value {
            name: name.to_string(),
            doc: doc(docs).unwrap_or_default(),
            kind: ValueKind::List {
                element: code(element),
                most: most.to_string(),
            },
        },
    }
}

fn aggregate_of(aggregate: &crate::aggregate::Aggregate, at: &str) -> Aggregate {
    Aggregate {
        name: aggregate.name.to_string(),
        doc: doc(&aggregate.docs).unwrap_or_default(),
        commands: aggregate.commands.iter().map(|c| c.to_string()).collect(),
        one_state: aggregate.one_state,
        states: aggregate
            .states
            .iter()
            .map(|state| State {
                name: state.name.to_string(),
                doc: doc(&state.docs),
                holds: state.fields.as_ref().map(|fields| {
                    fields
                        .iter()
                        .map(|(field, ty)| (field.to_string(), code(ty)))
                        .collect()
                }),
                invariant: state.invariant.as_ref().map(|i| code(&i.formula)),
                refused: state.invariant.as_ref().map(|i| state_value(&i.refused)),
            })
            .collect(),
        initial: state_value(&aggregate.initial),
        terminal: aggregate
            .terminal
            .as_ref()
            .map(|terminal| terminal.iter().map(pattern).collect()),
        steps_left: aggregate.steps_left.as_ref().map(|rows| {
            rows.iter()
                .map(|(states, value)| (states.iter().map(pattern).collect(), code(value)))
                .collect()
        }),
        transitions: aggregate
            .transitions
            .iter()
            .map(|transition| Transition {
                from: transition.from.iter().map(pattern).collect(),
                to: transition
                    .to
                    .iter()
                    .map(|to| match to {
                        crate::aggregate::Target::State(state) => pattern(state),
                        crate::aggregate::Target::Itself { word, binding } => Pattern {
                            state: word.to_string(),
                            binding: binding.as_ref().map(|b| b.to_string()),
                        },
                    })
                    .collect(),
                keeps: transition.keeps.as_ref().map(code),
            })
            .collect(),
        at: at.to_string(),
    }
}

fn command_of(command: &crate::command::Command, at: &str) -> Command {
    let mut events: Vec<Event> = Vec::new();
    for arrow in &command.arrows {
        let drawn = Arrow {
            from: pattern(&arrow.from),
            to: state_value(&arrow.to),
        };
        match events.iter_mut().find(|o| arrow.event == o.name) {
            Some(event) => event.arrows.push(drawn),
            None => events.push(Event {
                name: arrow.event.to_string(),
                doc: doc(&arrow.docs).unwrap_or_default(),
                carries: arrow
                    .fields
                    .iter()
                    .map(|(field, ty)| (field.to_string(), code(ty)))
                    .collect(),
                arrows: vec![drawn],
            }),
        }
    }
    Command {
        name: command.name.to_string(),
        doc: doc(&command.docs).unwrap_or_default(),
        fields: command
            .fields
            .iter()
            .map(|(docs, field, ty)| Field {
                name: field.to_string(),
                ty: code(ty),
                doc: doc(docs),
                from_facts: command.from_facts.contains(field),
            })
            .collect(),
        aggregate: command.aggregate.to_string(),
        events,
        errors: if command.no_error {
            None
        } else {
            Some(
                command
                    .errors
                    .iter()
                    .map(|(docs, error, fields)| Error {
                        name: error.to_string(),
                        doc: doc(docs).unwrap_or_default(),
                        carries: fields
                            .iter()
                            .map(|(field, ty)| (field.to_string(), code(ty)))
                            .collect(),
                    })
                    .collect(),
            )
        },
        decide: command
            .decide
            .iter()
            .map(|(states, tree)| Arm {
                states: states.iter().map(pattern).collect(),
                decision: decision(tree),
            })
            .collect(),
        examples: command
            .examples
            .iter()
            .map(|example| Example {
                rejected: example.rejected,
                name: example.name.to_string(),
                carries: example
                    .carries
                    .iter()
                    .map(|(field, value)| (field.to_string(), code(value)))
                    .collect(),
                // An event of several arrows is said with the state its example starts from.
                from: (!example.rejected
                    && command
                        .arrows
                        .iter()
                        .filter(|a| a.event == example.name)
                        .count()
                        > 1)
                .then(|| example.aggregate.name.to_string()),
                aggregate: state_written(&state_value(&example.aggregate)),
                command: code(&example.command),
            })
            .collect(),
        at: at.to_string(),
    }
}

fn requests(list: &[crate::bounded_context::Request]) -> Vec<Request> {
    list.iter()
        .map(|request| Request {
            name: request.name.to_string(),
            doc: doc(&request.docs).unwrap_or_default(),
            carries: request.types.iter().map(code).collect(),
            answered_by: request
                .answered_by
                .iter()
                .map(ToString::to_string)
                .collect(),
        })
        .collect()
}

fn context_of(context: &crate::bounded_context::BoundedContext, at: &str) -> BoundedContext {
    use crate::bounded_context::Kind;
    let tables: Vec<String> = context.tables.iter().map(|t| t.name.to_string()).collect();
    let alone: Vec<String> = context
        .tables
        .iter()
        .filter(|t| t.key.is_none())
        .map(|t| t.name.to_string())
        .collect();
    BoundedContext {
        name: context.name.to_string(),
        doc: doc(&context.docs).unwrap_or_default(),
        tables: context
            .tables
            .iter()
            .map(|table| Table {
                name: table.name.to_string(),
                doc: doc(&table.docs),
                aggregate: table.aggregate.to_string(),
                key: table.key.as_ref().map(code),
                listed_in: table.list.as_ref().map(|l| l.to_string()),
            })
            .collect(),
        actors: context
            .actors
            .iter()
            .map(|actor| Named {
                name: actor.name.to_string(),
                doc: doc(&actor.docs).unwrap_or_default(),
                carries: actor.carries.iter().map(code).collect(),
            })
            .collect(),
        commands: context
            .commands
            .iter()
            .map(|routed| Routed {
                name: routed.name.to_string(),
                external: routed.kind == Kind::External,
                key: routed
                    .keyed()
                    .map(|(name, ty)| (name.to_string(), code(ty))),
                creates: routed.creates,
                table: routed.table.to_string(),
                sent_by: match &routed.sent_by {
                    crate::bounded_context::SentBy::Anyone(_) => SentBy::Anyone,
                    crate::bounded_context::SentBy::Listed(listed) => SentBy::Listed(
                        listed
                            .iter()
                            .map(|(actor, carries)| Sender {
                                actor: actor.to_string(),
                                carries: carries.as_ref().map(code),
                            })
                            .collect(),
                    ),
                },
                facts: routed.facts.as_ref().map(|fact| {
                    let mut found = Vec::new();
                    reads(&quote! { #fact }, &tables, &alone, &mut found);
                    Fact {
                        doc: doc(&routed.docs).unwrap_or_default(),
                        text: code_block(fact),
                        reads: found,
                    }
                }),
            })
            .collect(),
        requests: requests(&context.requests),
        waiting: context
            .waiting
            .iter()
            .map(|wait| {
                let told = &wait.name;
                let values = &wait.values;
                Wait {
                    name: wait.name.to_string(),
                    doc: doc(&wait.docs).unwrap_or_default(),
                    carries: wait.types.iter().map(code).collect(),
                    told: if values.is_empty() {
                        told.to_string()
                    } else {
                        code(&quote! { #told(#(#values),*) })
                    },
                    table: context
                        .tables
                        .iter()
                        .find(|t| t.aggregate == wait.aggregate)
                        .map_or_else(String::new, |t| t.name.to_string()),
                    key: wait.key.to_string(),
                    states: wait.states.iter().map(pattern).collect(),
                    asked: wait
                        .asked
                        .iter()
                        .map(|(request, arguments)| code(&quote! { #request #arguments }))
                        .collect(),
                }
            })
            .collect(),
        idle: context
            .idle
            .iter()
            .map(|idle| Idle {
                table: context
                    .tables
                    .iter()
                    .find(|t| t.aggregate == idle.aggregate)
                    .map_or_else(String::new, |t| t.name.to_string()),
                key: idle.key.to_string(),
                states: idle.states.iter().map(pattern).collect(),
            })
            .collect(),
        policies: context
            .policies
            .iter()
            .map(|group| Policies {
                aggregate: group.aggregate.to_string(),
                key: group.key.as_ref().map(|k| k.to_string()),
                rows: group
                    .rows
                    .iter()
                    .map(|(command, event, binds, thens)| Row {
                        command: command.to_string(),
                        event: event.to_string(),
                        binds: if binds.is_empty() {
                            None
                        } else {
                            Some(code(binds))
                        },
                        thens: thens.iter().map(then).collect(),
                    })
                    .collect(),
            })
            .collect(),
        invariants: context
            .invariants
            .iter()
            .map(|invariant| Invariant {
                name: invariant.name.to_string(),
                doc: doc(&invariant.docs).unwrap_or_default(),
                text: code(&without_trigger(&invariant.formula)),
                broken: code(&invariant.broken.written),
            })
            .collect(),
        proofs: context
            .commands
            .iter()
            .filter(|routed| routed.kind == Kind::External)
            .map(|routed| {
                (
                    routed.name.to_string(),
                    routed.proved.as_ref().map(ToString::to_string),
                )
            })
            .collect(),
        examples: context
            .commands
            .iter()
            .filter_map(|routed| {
                let shown = routed.shown.as_ref()?;
                Some((routed.name.to_string(), shown.to_string()))
            })
            .collect(),
        at: at.to_string(),
    }
}

/// The formula of an invariant without its trigger, `#![trigger ..]` at its binder, which says
/// how Verus reads it and nothing of the business.
fn without_trigger(tokens: &TokenStream) -> TokenStream {
    use proc_macro2::TokenTree;
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        let trigger = matches!(&trees[at], TokenTree::Punct(p) if p.as_char() == '#')
            && matches!(trees.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
            && matches!(trees.get(at + 2), Some(TokenTree::Group(g))
                if g.delimiter() == proc_macro2::Delimiter::Bracket
                    && g.stream().into_iter().next().is_some_and(|first| first.to_string() == "trigger"));
        if trigger {
            at += 3;
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => {
                let mut inner =
                    proc_macro2::Group::new(group.delimiter(), without_trigger(&group.stream()));
                inner.set_span(group.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other.clone()),
        }
        at += 1;
    }
    out.into_iter().collect()
}

fn scenario_of(scenario: &crate::scenario::Scenario) -> Scenario {
    use crate::scenario::Ending as Written;
    let ending = match &scenario.ending {
        Written::Carried(carried) => Ending::Carried {
            then: code(&carried.written[0]),
            happened: items(&carried.written[1]),
            sent: items(&carried.written[2]),
            later: carried
                .later
                .iter()
                .map(|(routed, key, command, because)| {
                    let command: TokenStream = command.clone().into_iter().skip(1).collect();
                    match key {
                        Some(key) => format!(
                            "{routed}({}) {} because {because}",
                            code(key),
                            code(&command)
                        ),
                        None => format!("{routed} {} because {because}", code(&command)),
                    }
                })
                .collect(),
            reply: code(&carried.written[3]),
            proved_by: carried.proved_by.as_ref().map(ToString::to_string),
        },
        Written::Rejected(rejection, error) => match error {
            Some((command, error, fields)) => Ending::Rejected((
                command.to_string(),
                error.to_string(),
                fields
                    .as_ref()
                    .map(|group| code(&group.stream()))
                    .unwrap_or_default(),
            )),
            None => Ending::Refused(rejection.to_string()),
        },
        Written::Untrue => Ending::Untrue,
        Written::Unauthorized => Ending::Unauthorized,
    };
    Scenario {
        name: scenario.name.to_string(),
        doc: doc(&scenario.docs).unwrap_or_default(),
        given: scenario.given.as_ref().map(|given| match given {
            crate::scenario::Given::Initial(_) => Start::Initial,
            crate::scenario::Given::After(earlier) => Start::After(earlier.to_string()),
            crate::scenario::Given::Supposed(_, value) => Start::Supposed(
                code(&value.written),
                match &value.rest {
                    Some(crate::bounded_context::Rest::After(_, earlier)) => {
                        Some(earlier.to_string())
                    }
                    Some(crate::bounded_context::Rest::Empty(_)) | None => None,
                },
            ),
        }),
        actor: scenario.when.actor.to_string(),
        carries: scenario.when.carries.as_ref().map(code),
        routed: scenario.when.routed.to_string(),
        sent: code(&scenario.when.written),
        ending,
    }
}
