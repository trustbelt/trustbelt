//! `bounded_context!`: the whole bounded context, its commands, the policy of each event, and its
//! invariants.
//!
//! ```text
//! bounded_context! {
//!     /// The shop.
//!     Shop {
//!         orders: Order by OrderId,
//!         parcels: Parcel by OrderId,
//!     }
//!     actors { Buyer(BuyerId), PaymentProvider }
//!     commands {
//!         external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,
//!             shown by an_order_is_placed_and_its_payment_asked_for;
//!         external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
//!             proved by lemma_recording_a_payment_keeps_the_invariants,
//!             shown by a_paid_order_is_packed_in_the_same_unit_of_work;
//!         internal Pack(id) creates parcels;
//!     }
//!     requests {
//!         AskPayment(OrderId), answered by RecordPayment;
//!         Ship(OrderId, Address, Quantity), answered by nothing;
//!     }
//!     waiting {
//!         Order(id) {
//!             Open => Payment(id: OrderId), asked by AskPayment(id);
//!         }
//!     }
//!     policies {
//!         Order(id) {
//!             RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);
//!             ..
//!         }
//!     }
//!     invariants {
//!         paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]
//!             parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)
//!             refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },
//!     }
//! }
//! ```
//!
//! An actor is a name, or a name with the one value of `value_objects!` that says who it is
//! (`Buyer(BuyerId)`). `sent by` is the permit: `Buyer(command.buyer)` lets in only the buyer who
//! carries the value the expression gives, over the command and its key; `PaymentProvider` an
//! actor that carries nothing; `A(..) | B` either; `anyone` every actor, those declared later
//! included. A list that names every actor of a context of two or more is refused in favour of
//! `anyone`; a context of one actor names it, `sent by Customer`.
//!
//! A command of `commands` is named for its `command!` block, which is its decider. The policies
//! of the events are the context's reaction; the weight of each command is computed from them, and
//! a cycle is refused. A row of `policies` names the fields of its event it reads, by their names
//! (`Collect::Collected { price } => now Take(id) { amount: price }`), and the event alone where it
//! reads none (`PlaceOrder::Placed => ..`); the block writes the pattern that passes over the rest.
//! A row is a list of things issued, in order, in any combination: `now`, `attempt`, `outside`,
//! `later`, and `each` with a field of its event that holds a list and a closure that gives one
//! of the four for each element, in the list's order: `Place::Placed { lines } => each lines,
//! |line: Line| now Reserve(line.item), outside AskPayment(id);`. The closure names the type it
//! binds, as a list's `all` does, and reads the element; an `each` gives no `each`. Its reaction is
//! the fixed things in `seq!` and the list's `spec_each`, joined with `+` in the row's order, its
//! code the same in `vec!` and the list's `each`, joined with `policy::in_turn`; a command it issues
//! may lead on at once, and the chain is the frame's fold of whole chains over the elements
//! (`context::linked_each`).
//!
//! Each invariant gives a context it refuses after its formula (`refuses`), in which every
//! aggregate keeps the invariant of its state; Verus proves that this invariant, and not merely
//! some invariant, refuses it. It is written out from nothing: it names the tables it holds
//! something in and says `rest: empty` for the others, and the block, which knows the tables,
//! refuses a table left unnamed without it and a `rest` that covers nothing. A trigger is written
//! at the binder (`#![trigger parcels.has(id)]`), and in a `match` over what a table holds a
//! state is written bare, as in a fact; the block writes its aggregate's path.
//!
//! A row of `commands` holds everything the context says of a command: its key by name, whose
//! type is its table's; the table; and, for an external command, in this order, who sends it
//! (`sent by`), what it says of other aggregates (`facts:`, a condition, which becomes `truthful`
//! and `checks`, or `none`; how a fact reads a table is in `fact.rs`), the lemma written by hand
//! that proves it keeps the invariants where one is needed (`proved by`), and the scenario that
//! shows it (`shown by`). For an external command without `proved by` the block writes the lemma
//! of its one step, a function of the context, which asserts each invariant of the context the
//! step leaves with a message of its own at the command's name, and refuses a command whose rows
//! issue `now` or `attempt`.
//!
//! A request of `requests` says which external commands may answer it, after `answered by`, joined
//! by `|`, or `nothing`; it becomes `answers` (and `answering`), which `answer` of `trustbelt-application` checks
//! before it carries a command out under the identifier of the request's place. A name there is
//! an external command of the context, each once, and a row of `waiting` is asked only by a
//! request something answers.
//!
//! `waiting` is the one table of what each state waits for: for each aggregate with its key, as
//! in `policies`, a row for every state but the initial and terminal ones (or one for several,
//! `Requested(booking) | Quoted(booking)`, each of which then waits for the same), what an actor
//! is told with each value it carries and its type, and the requests that bring the answer; a
//! state that waits for nothing says so (`Draft => nothing;`), becomes nothing, and stands in the
//! table so that the rule `known` can ask a row of every such state. It becomes `awaited` (and
//! `awaiting`), for the aggregate each external command is sent to, and `asked_for`, for the
//! aggregate each event happened to; Verus proves the frame's `waiting_is_asked_for`, that the
//! policy of every event that leaves an aggregate in such a state sends those requests, but one
//! the aggregate already waited for before the step, with the same arguments, where the command
//! of the step does not answer it (`answered by`): that request is still open.
//!
//! The tables become `applied`, how one thing that happened is applied to the context: the event
//! to the aggregate its key names (`applied_in`), with the key added to a table's list where the
//! table holds no aggregate under it yet (`listed_after`), or to an aggregate alone by its
//! `evolved`. Verus proves the frame's `step_is_what_happened` against `step`, which gives one
//! event or none, so that what happened gives the context back.
//!
//! What the block writes stays the same size for each command whatever the size of the context
//! (`docs/domain.md`, "How large a context can be"). Each arm of `step`, of `applied` and of
//! `reaction` is a formula of the context of its own, and a lemma of `group_context` gives it
//! where its command or its event is the one; each obligation of `Chained` that speaks of every
//! command is proved in a lemma for each command, which hides `step` and uses the group, so that
//! it reads the arm of its own command alone, and the obligation, and `Sound`'s over every
//! external command, a piece of the commands at a time (`pieces`), so that no query holds an arm
//! for every command; `example_is_carried` in a lemma for each kind;
//! `apply` in a function for each command and one for the commands of each table, `react` in one
//! for each aggregate; and each invariant is a formula of the tables it reads, so that where a
//! step changes none of them it is the same term before and after.
//!
//! A context may be written in parts, in other files of its crate: the declaring block names each
//! by its path (`parts: crate::loan::context::loans,`), and each part is a block of its own,
//! `part loans of Lender;` with those of `commands`, `requests`, `waiting`, `policies` and
//! `invariants` it holds something in; a field no block holds anything in is written `<field>:
//! none` once, in the declaring block. A procedural macro sees only its own input, so the blocks carry the
//! parts to the declaring block themselves: a part becomes a `macro_rules!` that holds its
//! tokens, the declaring block calls the first part's macro, and each call hands the tokens
//! gathered so far to the next (`@gathered [<paths left>] { <declaring> } { <part> } ..`). With
//! no path left, the entries are joined, the declaring block's first and then each part's in the
//! order of `parts`, and the context expands as if written in one block. Its names are read where
//! the declaring block stands.

use std::collections::BTreeMap;

use proc_macro2::{Delimiter, Span, TokenStream};
use quote::{ToTokens, quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Expr, Ident, Token, Type};

use crate::fields::{
    Block, Ends, Field, Place, declare, docs, documented, end_of_entry, end_of_group, is_word,
    named_type, once, uses, word,
};
use crate::formula::{Mode, extensionally_equal, formula, twin};
use crate::state::{StateExpr, StatePat, alternatives, read_or_unbound, shared_binding};

/// What `parts` decides, for the messages: it is written only by a context that has parts.
const PARTS_DECIDES: &str = "the parts the context is also written in, in other files of the crate, each named by its path from the crate's root and read after this block, in the order written (`parts: crate::loan::context::loans,`); a context written in one block writes no `parts`";
const ACTORS: Field = Field {
    key: "actors",
    decides: "who can act in the context: each a name, or a name with the one value of `value_objects!` that says who it is",
    example: "actors { Buyer(BuyerId), PaymentProvider, }",
};
const COMMANDS: Field = Field {
    key: "commands",
    decides: "each command in one row: `external` (it starts a chain) or `internal` (only a reaction issues it), its key by name, the table it changes (`on`) or creates an aggregate in (`creates`); an external command then says who sends it, its fact (`facts:`, a condition or `none`), the lemma that proves it where the proof is written by hand, and the scenario that shows it; or `none`",
    example: "commands { external RecordPayment(id) on orders, sent by PaymentProvider, facts: none, shown by a_paid_order_is_packed_in_the_same_unit_of_work; }",
};
const REQUESTS: Field = Field {
    key: "requests",
    decides: "what the context asks of the outside, each with the external commands that may answer it after `answered by`, or `nothing`; or `none`",
    example: "requests { AskPayment(OrderId), answered by RecordPayment; TellClosed(OrderId), answered by nothing; }",
};
const WAITING: Field = Field {
    key: "waiting",
    decides: "what each state waits for: for each aggregate with its key, a row for every state but its initial and terminal ones, with what an actor is told while an aggregate stands in it and the requests that bring the answer, or `nothing` where it waits for nothing; `none` only where no aggregate has such a state",
    example: "waiting { Order(id) { Open => Payment(id: OrderId), asked by AskPayment(id); } }",
};
const POLICIES: Field = Field {
    key: "policies",
    decides: "the policy of each event of each aggregate: `now`, `attempt`, `outside`, `later` with its reason, or `nothing`; or `none`",
    example: "policies { Order(id) { RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items); } }",
};
const INVARIANTS: Field = Field {
    key: "invariants",
    decides: "the invariants that hold across the aggregates after every command, each named and with a context it refuses after `refuses`, or `none`",
    example: "invariants { paid_orders_are_packed: forall |id: OrderId| parcels.has(id) <==> orders.has(id) refuses { orders: { OrderId(1) => Order::Paid }, rest: empty }, }",
};

/// An invariant of a context with the context it refuses, as an author writes it, for the
/// messages.
const INVARIANT_EXAMPLE: &str = "paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]\n        parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)\n        refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },";

/// The fields of the block that declares a context, after its tables and `parts`, where it has
/// some.
pub(crate) const FIELDS: &[Field] = &[ACTORS, COMMANDS, REQUESTS, WAITING, POLICIES, INVARIANTS];

/// The fields of a part, after its head: those of the declaring block that a part may hold too,
/// each written only where the part holds something in it.
pub(crate) const PART_FIELDS: &[Field] = &[COMMANDS, REQUESTS, WAITING, POLICIES, INVARIANTS];

/// The fields only the declaring block holds, which a part refuses with a message of its own.
const DECLARED_ONCE: &[&str] = &["parts", "actors"];

/// Why `identifiers` is not written, and what to write after `actors` instead.
const NO_IDENTIFIERS: &str = "`identifiers` is not written: the identifier of a command is no rule of the domain, but the application's (`CommandId` of `trustbelt-application`, a number of up to 128 bits that an actor sends, as wide as a UUID, or the place of a request it answers), so a context declares nothing for it. Delete `identifiers: ..,`; `commands` follows `actors`, for example:\n    commands { external RecordPayment(id) on orders, sent by PaymentProvider, facts: none, shown by a_paid_order_is_packed_in_the_same_unit_of_work; }";

/// Refuses `identifiers`, a field the frame now decides.
fn identifiers_not_written(input: ParseStream<'_>) -> syn::Result<()> {
    if is_word(input, "identifiers") {
        return Err(crate::fields::here(input, NO_IDENTIFIERS.to_string()));
    }
    Ok(())
}

/// A part as an author writes it, for the messages that show one.
pub(crate) const PART_EXAMPLE: &str = "bounded_context! {\n        /// What the shop does with an order.\n        part orders of Shop;\n\n        commands {\n            external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n                proved by lemma_recording_a_payment_keeps_the_invariants,\n                shown by a_paid_order_is_packed_in_the_same_unit_of_work;\n        }\n\n        policies {\n            Order(id) {\n                RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);\n            }\n        }\n    }\neach field the part holds something in, as in the block that declares the context, and no other";

/// A field of the context: a table of aggregates by key (`orders: Order by OrderId`), with the
/// list of its keys in the order they were created when it has one (`, listed in opened`), or
/// one aggregate alone (`book: Book`).
#[derive(Clone)]
pub(crate) struct Table {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) aggregate: Ident,
    /// The type of the keys, or `None` for an aggregate alone.
    pub(crate) key: Option<Type>,
    /// The list of the keys, in the order their aggregates were created.
    pub(crate) list: Option<Ident>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    External,
    Internal,
}

/// A request: what the context asks of the outside, with its doc comments, the types it holds,
/// and the external commands that may answer it, after `answered by`; none where it says
/// `nothing`. `AskPayment(OrderId), answered by RecordPayment;`
#[derive(Clone)]
pub(crate) struct Request {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) types: Vec<Type>,
    pub(crate) answered_by: Vec<Ident>,
}

/// The requests of the shop as an author writes them, for the messages.
pub(crate) const REQUESTS_EXAMPLE: &str = "requests {\n        /// Ask for a payment of the order.\n        AskPayment(OrderId), answered by RecordPayment;\n        /// Say that the order is closed, unpaid.\n        TellClosed(OrderId), answered by nothing;\n    }";

/// One row of `waiting`: what a state waits for, in the group of its aggregate.
/// `Order(id) { Open => Payment(id: OrderId), asked by AskPayment(id); }`
#[derive(Clone)]
pub(crate) struct Wait {
    pub(crate) docs: Vec<Attribute>,
    /// What an actor is told, and the types it holds.
    pub(crate) name: Ident,
    pub(crate) types: Vec<Type>,
    /// Its value, over the key and the state: each written before its type.
    pub(crate) values: Vec<Expr>,
    /// The aggregate of the group, the name the group binds its key to, and the states: the row
    /// holds for each, binding one name in each of them, or none.
    pub(crate) aggregate: Ident,
    pub(crate) key: Ident,
    pub(crate) states: Vec<StatePat>,
    /// The requests that bring the answer, each with its arguments as written (`(id)`).
    pub(crate) asked: Vec<(Ident, TokenStream)>,
}

/// A row of `waiting` of states that wait for nothing, `Draft | Scored => nothing;`: the actor of a
/// command that leaves the aggregate there is told `Done`, and no request is owed, as the frame
/// is told of a state no row names. The row says that this is meant, where a state that waits
/// would otherwise wait for nothing until someone remembered the table.
#[derive(Clone)]
pub(crate) struct Idle {
    /// The aggregate of the group, and the name the group binds its key to.
    pub(crate) aggregate: Ident,
    pub(crate) key: Ident,
    pub(crate) states: Vec<StatePat>,
}

/// A row of `waiting` as it is read: one that names what its states wait for, or `nothing`.
enum WaitRow {
    Waits(Wait),
    Nothing(Idle),
}

/// A row of `waiting` of several states, as an author writes one, for the messages.
const WAIT_SEVERAL_EXAMPLE: &str = "Requested(booking) | Quoted(booking) => Review(id: BookingId), asked by WakeOn(id, booking.due);";

/// The rows of `waiting` of one aggregate as an author writes them, for the messages.
pub(crate) const WAIT_EXAMPLE: &str = "Order(id) {\n        /// An open order waits for a payment, which the provider was asked for.\n        Open => Payment(id: OrderId), asked by AskPayment(id);\n    }";

/// A row of `waiting` of a state that waits for nothing, for the messages.
pub(crate) const IDLE_EXAMPLE: &str = "Draft => nothing;";

/// An invariant across the aggregates: its doc comments, its name, its condition, and the context
/// it refuses.
#[derive(Clone)]
pub(crate) struct Invariant {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// The condition as the author wrote it, which the document prints without its trigger.
    pub(crate) formula: TokenStream,
    /// The word `refuses`, where a context the invariant keeps is reported.
    pub(crate) word: Ident,
    pub(crate) broken: ContextValue,
}

/// One row of `commands`: everything said of a command in its bounded context.
#[derive(Clone)]
pub(crate) struct CommandDecl {
    /// The doc comment of a row that states a fact, which says what the fact is; none elsewhere.
    pub(crate) docs: Vec<Attribute>,
    pub(crate) kind: Kind,
    pub(crate) name: Ident,
    /// The name the command's key is bound to in its fact and its permit; `None` for a command on
    /// an aggregate alone.
    pub(crate) key: Option<Ident>,
    /// The type of the key, the key of the command's table: known where the context is whole, and
    /// `None` where the table is not one of it or holds no aggregates by key.
    pub(crate) key_type: Option<Type>,
    /// The fact an external command carries about other aggregates, or `None` where it carries
    /// none.
    pub(crate) facts: Option<Expr>,
    /// The word `tied` where a tie states a fact of the command too, of another context: `facts:
    /// tied` alone, or `facts: <condition> and tied`.
    pub(crate) tied: Option<Ident>,
    pub(crate) creates: bool,
    pub(crate) table: Ident,
    /// Who may send it; an empty list for an internal command.
    pub(crate) sent_by: SentBy,
    /// The lemma written by hand that proves the external command keeps the invariants (`proved
    /// by`); `None` where the block writes the proof of its one step.
    pub(crate) proved: Option<Ident>,
    /// The scenario that shows the external command carried out (`shown by`); `None` for an
    /// internal command.
    pub(crate) shown: Option<Ident>,
}

impl CommandDecl {
    /// The key's name and type, where the command names a key and its table holds aggregates by
    /// key.
    pub(crate) fn keyed(&self) -> Option<(&Ident, &Type)> {
        self.key.as_ref().zip(self.key_type.as_ref())
    }
}

/// An actor of the context: a name, and the value of `value_objects!` it carries when it says who
/// it is (`Buyer(BuyerId)`).
pub(crate) struct ActorDecl {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) carries: Option<Type>,
}

/// Who may send an external command.
#[derive(Clone)]
pub(crate) enum SentBy {
    /// `sent by anyone`: every actor of the context. The word, where it is reported.
    Anyone(Ident),
    /// `sent by Buyer(command.buyer) | PaymentProvider`: each actor named, with the expression
    /// over the command and its key that gives the value it must carry, for an actor that carries
    /// one.
    Listed(Vec<(Ident, Option<Expr>)>),
}

/// One thing the policy of an event issues: the name of a command with its key (none for an
/// aggregate alone) and the command itself, or a request with its arguments.
#[derive(Clone)]
pub(crate) enum Then {
    Now(Ident, Option<Expr>, TokenStream),
    Attempt(Ident, Option<Expr>, TokenStream),
    Outside(Ident, TokenStream),
    Later(Ident, Option<Expr>, TokenStream, Ident),
    /// One thing for each element of a list the event carries, in the list's order.
    Each(Box<Each>),
}

/// One thing issued for each element of a list the event carries, `each lines, |line: Line| now
/// Post(line.account) { amount: line.amount }`: the word `each`, the field of the event that holds
/// the list, the name the closure binds each element to and its type, and what it issues for an
/// element, `now`, `attempt`, `outside` or `later`, read from the element; never an `each`.
#[derive(Clone)]
pub(crate) struct Each {
    pub(crate) word: Ident,
    pub(crate) list: Ident,
    pub(crate) element: Ident,
    pub(crate) ty: syn::Type,
    pub(crate) item: Then,
}

/// A row that issues a command for each element of a list, as an author writes one, for the
/// messages.
pub(crate) const EACH_EXAMPLE: &str = "Hold::Given { attendees } => each attendees, |attendee: \
                                       MemberId| now Certify(attendee);";

/// One row of `policies`: the command, the event with the pattern of its fields (`{ due, .. }`)
/// when it carries any, and what the row issues.
type Row = (Ident, Ident, TokenStream, Vec<Then>);

/// The rows of `policies` for one aggregate.
#[derive(Clone)]
pub(crate) struct Policies {
    pub(crate) aggregate: Ident,
    /// The name the key of the aggregate is bound to; `None` for an aggregate alone.
    pub(crate) key: Option<Ident>,
    pub(crate) rows: Vec<Row>,
}

/// What one field of a context written out holds.
#[derive(Clone)]
pub enum Held {
    /// A table: its aggregates by key, `{ OrderId(7) => Order::Paid }`.
    Rows(Vec<(Expr, StateExpr)>),
    /// An aggregate alone, `Book { .. }`.
    One(StateExpr),
    /// A list of keys, `[LoanId { application: ApplicationId(10) }]`.
    List(Vec<Expr>),
}

/// What a context written out says of the fields it does not name, written last. Each holds the
/// word `rest`, where a `rest` out of place, or one that covers nothing, is reported.
#[derive(Clone)]
pub enum Rest {
    /// `rest: empty`: every table not named holds nothing, every list of keys not named is empty,
    /// and an aggregate alone not named is its initial value.
    Empty(Ident),
    /// `rest: after <scenario>`: the context that scenario ends in, with what the context names
    /// put in. It stands only in a context a scenario supposes. The word, and the scenario.
    After(Ident, Ident),
}

impl Rest {
    /// The word `rest`.
    pub fn word(&self) -> &Ident {
        match self {
            Rest::Empty(word) | Rest::After(word, _) => word,
        }
    }
}

/// The words of `rest` in a context a scenario supposes, for the messages.
pub(crate) const REST_FORMS: &str = "`rest: empty,` (every table not named holds nothing, every \
                                     list is empty, and an aggregate alone is its initial value), \
                                     or `rest: after <scenario>,` (the context that scenario ends \
                                     in, with the rows named put in)";

/// Which context is written out, which says what may be written in it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OutAt {
    /// `then` of a scenario: what the command changed, with `..before` in a state that stays.
    Then,
    /// The context a scenario supposes, ending in `rest: empty` or `rest: after <scenario>`.
    Supposed,
    /// The context an invariant of the context refuses.
    Refused,
}

/// What a context written out becomes where it does not name a field.
pub(crate) enum Unnamed<'a> {
    /// The fields of the context, which the block that declares it knows: each that `rest:
    /// empty` covers is written empty, as the author would have written it.
    Known(&'a [Table]),
    /// The initial context, for `rest: empty` where the block does not know the fields.
    Initial,
}

/// A context written out: each table with its aggregates by key, each aggregate alone, each list
/// of keys, and what it says of the fields it does not name. `scenario!` writes them too.
#[derive(Clone)]
pub struct ContextValue {
    pub name: Ident,
    pub tables: Vec<(Ident, Held)>,
    /// `rest: ..`, written last; none where every field is named, and none in `then`.
    pub rest: Option<Rest>,
    /// The author's tokens, as written.
    pub written: TokenStream,
    /// Which context it is.
    pub kind: OutAt,
}

impl ContextValue {
    /// Reads a context written out at `place`.
    pub(crate) fn read(input: ParseStream<'_>, place: &Place, kind: OutAt) -> syn::Result<Self> {
        let ((name, tables, rest), written) =
            crate::fields::written(input, |input| context_value(input, place, kind))?;
        Ok(ContextValue {
            name,
            tables,
            rest,
            written,
            kind,
        })
    }

    /// Reads the tables of a context written out in braces with no name before them, as an
    /// invariant of the context writes the context it refuses after `refuses`: `name` is the
    /// context's, at the word.
    pub(crate) fn read_unnamed(
        input: ParseStream<'_>,
        place: &Place,
        name: Ident,
    ) -> syn::Result<Self> {
        let ((name, tables, rest), written) = crate::fields::written(input, |input| {
            context_tables(input, place, name.clone(), "refuses", OutAt::Refused)
        })?;
        Ok(ContextValue {
            name,
            tables,
            rest,
            written,
            kind: OutAt::Refused,
        })
    }
}

/// What follows the word `rest` in a context of `kind`: `rest: empty`, or `rest: after
/// <scenario>` in a context a scenario supposes. `shown` and `table` show the form.
fn rest_of(
    input: ParseStream<'_>,
    word: Ident,
    kind: OutAt,
    shown: &str,
    table: &str,
) -> syn::Result<Rest> {
    if kind == OutAt::Then {
        let as_before = {
            let fork = input.fork();
            fork.parse::<Token![:]>().is_ok() && fork.peek(Token![as])
        };
        return Err(syn::Error::new(
            word.span(),
            if as_before {
                format!(
                    "`then` says what the command changed, and everything it does not name is as \
                     it was in `given`: that is what `rest: as before` said, so delete it, `{shown} \
                     {{ {table}: {{ .. }} }}`"
                )
            } else {
                format!(
                    "`then` says what the command changed, and everything it does not name is as \
                     it was in `given`: delete `rest`, `{shown} {{ {table}: {{ .. }} }}`"
                )
            },
        ));
    }
    let forms = match kind {
        OutAt::Supposed => REST_FORMS.to_string(),
        OutAt::Then | OutAt::Refused => "`rest: empty,` (every table not named holds nothing, \
                                             every list is empty, and an aggregate alone is its \
                                             initial value)"
            .to_string(),
    };
    let said = |input: ParseStream<'_>| {
        crate::fields::here(
            input,
            format!("`rest` says what the fields the context does not name hold: {forms}"),
        )
    };
    if !input.peek(Token![:]) {
        return Err(said(input));
    }
    let _colon: Token![:] = input.parse()?;
    if is_word(input, "empty") {
        let _empty: Ident = input.parse()?;
        return Ok(Rest::Empty(word));
    }
    if kind == OutAt::Supposed && is_word(input, "after") {
        let _after: Ident = input.parse()?;
        if !input.peek(Ident) {
            return Err(crate::fields::here(
                input,
                format!(
                    "name the scenario whose ending the context starts from: `{shown} {{ {table}: \
                     {{ .. }}, rest: after a_paid_order_is_packed_in_the_same_unit_of_work }}`"
                ),
            ));
        }
        let earlier: Ident = input.parse()?;
        return Ok(Rest::After(word, earlier));
    }
    if input.peek(Token![as]) {
        let _as: Token![as] = input.parse()?;
        return Err(crate::fields::here(
            input,
            format!(
                "`rest: as before` is gone: what `then` does not name is as it was in `given`, \
                 and a context written out from nothing ends in {forms}"
            ),
        ));
    }
    Err(said(input))
}

/// A context written out, as read: its name, what each field holds, and `rest`.
type WrittenOut = (Ident, Vec<(Ident, Held)>, Option<Rest>);

/// A context written out: its name, what each field holds, and `rest`.
fn context_value(input: ParseStream<'_>, place: &Place, kind: OutAt) -> syn::Result<WrittenOut> {
    let name = place.name(
        input,
        "the name of the bounded context, then its tables in braces",
    )?;
    let said = name.to_string();
    context_tables(input, place, name, &said, kind)
}

/// The tables of a context written out of `kind`, in braces, after its name or after `refuses`:
/// `name` is the context's, at the place its messages are reported.
fn context_tables(
    input: ParseStream<'_>,
    place: &Place,
    name: Ident,
    shown: &str,
    kind: OutAt,
) -> syn::Result<WrittenOut> {
    let read = context_tables_of(input, place, name, shown, kind)?;
    let (name, tables, rest) = &read;
    // `..before` keeps what an aggregate held in `given`, which only `then` has.
    if kind != OutAt::Then {
        for (_, held) in tables {
            match held {
                Held::Rows(rows) => {
                    for (_, state) in rows {
                        state.keeps_nothing()?;
                    }
                }
                Held::One(state) => state.keeps_nothing()?,
                Held::List(_) => {}
            }
        }
    }
    let example = tables
        .first()
        .map_or_else(|| "orders".to_string(), |(t, _)| t.to_string());
    match kind {
        OutAt::Then => {
            if tables.is_empty() {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "`{shown} {{}}` names nothing: a command that changes nothing ends \
                         `then: nothing,`"
                    ),
                ));
            }
            if let Some((table, _)) = tables.iter().find(|(_, held)| match held {
                Held::Rows(rows) => rows.is_empty(),
                Held::List(_) | Held::One(_) => false,
            }) {
                return Err(syn::Error::new(
                    table.span(),
                    format!(
                        "`{table}: {{}}` lists no aggregate: `then` lists in a table the \
                         aggregates the command changed or created, and every other is as it was \
                         in `given`; delete it"
                    ),
                ));
            }
        }
        OutAt::Supposed if rest.is_none() => {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "a context supposed ends in `rest`, which says what it holds besides what it \
                     names: {REST_FORMS}; as in `{shown} {{ {example}: {{ .. }}, rest: empty }}`"
                ),
            ));
        }
        OutAt::Supposed | OutAt::Refused => {}
    }
    Ok(read)
}

/// [`context_tables`], as read.
fn context_tables_of(
    input: ParseStream<'_>,
    place: &Place,
    name: Ident,
    shown: &str,
    kind: OutAt,
) -> syn::Result<WrittenOut> {
    {
        place.group(
            input,
            Delimiter::Brace,
            &format!("the tables of `{name}` in braces after its name"),
        )?;
        let inside;
        syn::braced!(inside in input);
        let mut tables = Vec::new();
        let mut rest = None;
        while !inside.is_empty() {
            let table = place.name(&inside, "the name of a table, or `rest` last")?;
            if table == "rest" {
                let example = tables.first().map_or_else(
                    || "orders".to_string(),
                    |(t, _): &(Ident, Held)| t.to_string(),
                );
                let said = rest_of(&inside, table, kind, shown, &example)?;
                if inside.peek(Token![,]) {
                    let _comma: Token![,] = inside.parse()?;
                }
                if !inside.is_empty() {
                    return Err(syn::Error::new(
                        said.word().span(),
                        format!(
                            "`rest` is written last in `{name}`, after every table the context \
                             names: `{shown} {{ {example}: {{ .. }}, rest: empty }}`"
                        ),
                    ));
                }
                if tables.is_empty() {
                    let message = match &said {
                        Rest::Empty(_) => format!(
                            "`{shown} {{ rest: empty }}` names nothing, so it is the context \
                             before anything happened, which a scenario starts from with `given: \
                             initial,` and which keeps every invariant: name what the context \
                             holds, `{shown} {{ orders: {{ OrderId(1) => Order::Paid }}, rest: \
                             empty }}`"
                        ),
                        Rest::After(_, earlier) => format!(
                            "`{shown} {{ rest: after {earlier} }}` names nothing, so it is the \
                             context `{earlier}` ends in, which the scenario starts from with \
                             `given: after {earlier},`: write that, or name what the context \
                             supposes besides"
                        ),
                    };
                    return Err(syn::Error::new(said.word().span(), message));
                }
                if let Some((table, _)) = tables.iter().find(|(_, held)| match held {
                    Held::Rows(rows) => rows.is_empty(),
                    Held::List(keys) => keys.is_empty() && matches!(said, Rest::Empty(_)),
                    Held::One(_) => false,
                }) {
                    return Err(syn::Error::new(
                        table.span(),
                        match &said {
                            Rest::Empty(_) => format!(
                                "`{table}` is written empty beside `rest: empty`, which says so \
                                 already: delete it, since there is one way to write each thing"
                            ),
                            Rest::After(_, _) => format!(
                                "`{table}: {{}}` puts nothing in: beside `rest: after`, a table \
                                 names the rows the context supposes besides that ending; delete \
                                 it"
                            ),
                        },
                    ));
                }
                rest = Some(said);
                break;
            }
            let _colon: Token![:] =
                place.token(&inside, &format!("`:` after `{table}`, then what it holds"))?;
            let held = if inside.peek(syn::token::Brace) {
                let rows;
                syn::braced!(rows in inside);
                let mut held = Vec::new();
                let row = place.at(
                    format!("{}, in a row of `{table}`", place.part()),
                    "OrderId(7) => Order::Paid,",
                );
                while !rows.is_empty() {
                    let key = row.expr(&rows)?;
                    let _arrow: Token![=>] = row.token(&rows, "`=>` after the key")?;
                    let aggregate = StateExpr::read(&rows, &row)?;
                    if let Some((earlier, _)) = held.iter().find(|(k, _): &&(Expr, StateExpr)| {
                        quote! { #k }.to_string() == quote! { #key }.to_string()
                    }) {
                        return Err(syn::Error::new_spanned(
                            &key,
                            format!(
                                "the key `{}` is written twice in `{table}`: a table holds one \
                                 aggregate under a key, and the second row would replace the \
                                 first; write each key once, and the aggregate under it in one \
                                 row",
                                crate::document::text::code(earlier)
                            ),
                        ));
                    }
                    held.push((key, aggregate));
                    if rows.peek(Token![,]) {
                        let _comma: Token![,] = rows.parse()?;
                    }
                }
                Held::Rows(held)
            } else if inside.peek(syn::token::Bracket) {
                let keys;
                syn::bracketed!(keys in inside);
                let mut listed = Vec::new();
                while !keys.is_empty() {
                    let key = place.expr(&keys)?;
                    if listed
                        .iter()
                        .any(|k: &Expr| quote! { #k }.to_string() == quote! { #key }.to_string())
                    {
                        return Err(syn::Error::new_spanned(
                            &key,
                            format!(
                                "the key `{}` is written twice in `{table}`: a list of keys holds \
                                 each key once; delete this one",
                                crate::document::text::code(&key)
                            ),
                        ));
                    }
                    listed.push(key);
                    if keys.peek(Token![,]) {
                        let _comma: Token![,] = keys.parse()?;
                    }
                }
                Held::List(listed)
            } else {
                Held::One(StateExpr::read(&inside, place)?)
            };
            if tables.iter().any(|(t, _): &(Ident, Held)| *t == table) {
                return Err(syn::Error::new(
                    table.span(),
                    format!("`{table}` is written twice in `{name}`: write each field once"),
                ));
            }
            tables.push((table, held));
            if inside.peek(Token![,]) {
                let _comma: Token![,] = inside.parse()?;
            }
        }
        Ok((name, tables, rest))
    }
}

impl ContextValue {
    /// The context as a formula: `Shop { orders: map![..], parcels: map![] }`. A field it does
    /// not name is what `unnamed` says: written empty, or of the initial context (`rest: empty`);
    /// or, for `rest: after <scenario>`, of the context that scenario ends in, with the rows named
    /// put in its tables. Not for `then`, which [`ContextValue::changed`] reads.
    pub(crate) fn value(&self, unnamed: &Unnamed<'_>) -> syn::Result<TokenStream> {
        let name = &self.name;
        if let Some(Rest::After(word, earlier)) = &self.rest {
            let then = crate::names::of_scenario_at(earlier, crate::names::THEN_FN, word.span());
            return self.put_in(&quote_spanned! {word.span()=> #then() });
        }
        let mut tables = Vec::new();
        for (table, held) in &self.tables {
            match held {
                Held::Rows(rows) => {
                    let mut entries = Vec::new();
                    for (key, aggregate) in rows {
                        let aggregate = aggregate.named_value(Mode::Formula)?;
                        let key = formula(&quote! { #key });
                        entries.push(quote! { #key => #aggregate });
                    }
                    tables.push(quote_spanned! {table.span()=> #table: ::vstd::prelude::map![#(#entries),*] });
                }
                Held::One(aggregate) => {
                    let aggregate = aggregate.named_value(Mode::Formula)?;
                    tables.push(quote_spanned! {table.span()=> #table: #aggregate });
                }
                Held::List(keys) => {
                    let keys = keys.iter().map(|key| formula(&quote! { #key }));
                    tables.push(
                        quote_spanned! {table.span()=> #table: ::vstd::prelude::seq![#(#keys),*] },
                    );
                }
            }
        }
        let base = match (&self.rest, unnamed) {
            (None | Some(Rest::After(_, _)), _) => None,
            (Some(Rest::Empty(word)), Unnamed::Known(known)) => {
                // Each field not named, written empty as the author would write it: a table, a
                // list of keys, an aggregate alone at its initial value.
                for field in *known {
                    let named = |f: &Ident| self.tables.iter().any(|(t, _)| t == f);
                    if !named(&field.name) {
                        let table = Ident::new(&field.name.to_string(), word.span());
                        tables.push(match &field.key {
                            Some(_) => quote_spanned! {word.span()=> #table: ::vstd::prelude::map![] },
                            None => {
                                let aggregate = &field.aggregate;
                                quote_spanned! {word.span()=>
                                    #table: <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::initial()
                                }
                            }
                        });
                    }
                    if let Some(list) = &field.list
                        && !named(list)
                    {
                        let list = Ident::new(&list.to_string(), word.span());
                        tables.push(quote_spanned! {word.span()=> #list: ::vstd::prelude::seq![] });
                    }
                }
                None
            }
            (Some(Rest::Empty(word)), Unnamed::Initial) => Some(quote_spanned! {word.span()=>
                ..<#name as ::trustbelt_domain::context::BoundedContext>::initial()
            }),
        };
        Ok(match base {
            Some(base) => quote_spanned! {name.span()=> #name { #(#tables,)* #base } },
            None => quote_spanned! {name.span()=> #name { #(#tables),* } },
        })
    }

    /// The context `before` with what this one names put in: each row in its table, under its key
    /// (`before.orders.insert(OrderId(7), ..)`), a state written with `..before` keeping the
    /// fields it does not write from what the table held under that key; each list of keys and
    /// each aggregate alone as written. The context `then` writes, or one supposed after a
    /// scenario.
    pub(crate) fn put_in(&self, before: &TokenStream) -> syn::Result<TokenStream> {
        let name = &self.name;
        let mut tables = Vec::new();
        for (table, held) in &self.tables {
            match held {
                Held::Rows(rows) => {
                    let mut value = quote_spanned! {table.span()=> (#before).#table };
                    for (key, aggregate) in rows {
                        let key = formula(&quote! { #key });
                        let aggregate = aggregate
                            .kept_value(Mode::Formula, &quote! { (#before).#table[#key] })?;
                        value = quote_spanned! {table.span()=> #value.insert(#key, #aggregate) };
                    }
                    tables.push(quote_spanned! {table.span()=> #table: #value });
                }
                Held::One(aggregate) => {
                    let aggregate =
                        aggregate.kept_value(Mode::Formula, &quote! { (#before).#table })?;
                    tables.push(quote_spanned! {table.span()=> #table: #aggregate });
                }
                Held::List(keys) => {
                    let keys = keys.iter().map(|key| formula(&quote! { #key }));
                    tables.push(
                        quote_spanned! {table.span()=> #table: ::vstd::prelude::seq![#(#keys),*] },
                    );
                }
            }
        }
        Ok(quote_spanned! {name.span()=> #name { #(#tables,)* ..(#before) } })
    }

    /// That what `then` writes is what changed, each assertion with a message of its own at the
    /// line it is about, of `before`, the context the scenario starts from: each aggregate written
    /// with `..before` stood in that state there; each row differs from what its table held under
    /// its key there; each field written beside `..before` differs from what the aggregate held;
    /// each list of keys and each aggregate alone differs from what it was.
    pub(crate) fn changed(&self, before: &TokenStream) -> syn::Result<Vec<TokenStream>> {
        let mut facts = Vec::new();
        for (table, held) in &self.tables {
            match held {
                Held::Rows(rows) => {
                    for (key, aggregate) in rows {
                        let key_written = crate::told::code(key);
                        let key = formula(&quote! { #key });
                        let was = quote! { (#before).#table[#key] };
                        let held = quote! { (#before).#table.contains_key(#key) };
                        facts.extend(kept_and_changed(aggregate, &was, Some(&held))?);
                        let value = aggregate
                            .kept_value(Mode::Formula, &quote! { (#before).#table[#key] })?;
                        let at = aggregate.name.span();
                        facts.push(crate::told::assert(
                            at,
                            &format!(
                                "this is what `{table}` held under `{key_written}` in `given`, and \
                                 `then` lists only the aggregates the command changed or created: \
                                 delete the row"
                            ),
                            &quote_spanned! {at=> !(#held && #was == #value) },
                        ));
                    }
                }
                Held::One(aggregate) => {
                    let was = quote! { (#before).#table };
                    facts.extend(kept_and_changed(aggregate, &was, None)?);
                    let value = aggregate.kept_value(Mode::Formula, &was)?;
                    let at = aggregate.name.span();
                    facts.push(crate::told::assert(
                        at,
                        &format!(
                            "this is what `{table}` was in `given`, and `then` names only what the \
                             command changed: delete it"
                        ),
                        &quote_spanned! {at=> #was != #value },
                    ));
                }
                Held::List(keys) => {
                    let keys = keys.iter().map(|key| formula(&quote! { #key }));
                    let at = table.span();
                    let same = extensionally_equal();
                    facts.push(crate::told::assert(
                        at,
                        &format!(
                            "this is what `{table}` held in `given`, and `then` names only what the \
                             command changed: delete it"
                        ),
                        &quote_spanned! {at=> !((#before).#table #same ::vstd::prelude::seq![#(#keys),*]) },
                    ));
                }
            }
        }
        Ok(facts)
    }

    /// Refuses a context written out of a context whose fields the block knows (`fields`, each
    /// table, the list of its keys where it has one, and each aggregate alone) that names a
    /// field it does not have, leaves a field unnamed without `rest`, or writes a `rest` that
    /// covers nothing.
    pub(crate) fn covers(&self, fields: &[Table]) -> syn::Result<()> {
        let name = &self.name;
        let all: Vec<&Ident> = fields
            .iter()
            .flat_map(|t| std::iter::once(&t.name).chain(t.list.as_ref()))
            .collect();
        if let Some((table, _)) = self.tables.iter().find(|(t, _)| !all.contains(&t)) {
            let known: Vec<String> = all.iter().map(|f| format!("`{f}`")).collect();
            return Err(syn::Error::new(
                table.span(),
                format!(
                    "`{table}` is no field of `{name}`, whose fields are {}",
                    known.join(", ")
                ),
            ));
        }
        let unnamed = all
            .iter()
            .find(|f| !self.tables.iter().any(|(t, _)| t == **f));
        match (&self.rest, unnamed) {
            (Some(rest), None) => Err(syn::Error::new(
                rest.word().span(),
                covers_nothing(&name.to_string()),
            )),
            (None, Some(field)) => {
                let shown = fields
                    .iter()
                    .find(|t| t.name == **field || t.list.as_ref() == Some(*field))
                    .map_or_else(|| format!("{field}: {{}}"), |t| written_empty(t, field));
                Err(syn::Error::new(
                    name.span(),
                    left_unnamed(&name.to_string(), &field.to_string(), &shown),
                ))
            }
            (Some(_), Some(_)) | (None, None) => Ok(()),
        }
    }

    /// That each aggregate written out keeps the invariant of its state, one assertion for each at
    /// the line of its state. `whose` names the context written out in the message, and `why`
    /// says why it must be steady.
    pub fn consistent(&self, whose: &str, why: &str) -> syn::Result<Vec<TokenStream>> {
        let mut facts = Vec::new();
        for (_, held) in &self.tables {
            let aggregates: Vec<&StateExpr> = match held {
                Held::Rows(rows) => rows.iter().map(|(_, aggregate)| aggregate).collect(),
                Held::One(aggregate) => vec![aggregate],
                Held::List(_) => Vec::new(),
            };
            for state in aggregates {
                let aggregate = state.aggregate.as_ref().unwrap_or(&state.name);
                let written = match &state.aggregate {
                    Some(aggregate) => format!("{aggregate}::{}", state.name),
                    None => state.name.to_string(),
                };
                let value = state.named_value(Mode::Formula)?;
                let at = state.name.span();
                facts.push(crate::told::assert(
                    at,
                    &format!(
                        "the `{written}` written here in {whose} breaks the invariant of its state: \
                         {why}; write a value of `{aggregate}` that keeps it"
                    ),
                    &quote_spanned! {at=> <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::consistent(&#value) },
                ));
            }
        }
        Ok(facts)
    }

    /// The place of each key of each list written out (`opened: [..]`), the facts Verus needs to
    /// read a written-out list: `(of).opened[0] == LoanId { .. }`.
    pub fn places(&self, of: &TokenStream) -> Vec<TokenStream> {
        let mut facts = Vec::new();
        for (list, held) in &self.tables {
            if let Held::List(keys) = held {
                for (at, key) in keys.iter().enumerate() {
                    let at = proc_macro2::Literal::i64_unsuffixed(at as i64);
                    let key = formula(&quote! { #key });
                    facts.push(quote! { assert((#of).#list[#at] == #key); });
                }
            }
        }
        facts
    }

    /// That the list of each listed table (`fields`, as `bounded_context!` declares them) holds
    /// the key of every aggregate the table holds, each once, and no other, as the context keeps
    /// it (`listed_once`, part of `steady`): one assertion for each list, at the list where it is
    /// written, else at its table, with the list to write. `whose` names the context written out,
    /// and `of` is its value. A list or a table that is not written is not known here where no
    /// `rest: empty` says it is empty, and asserts nothing.
    pub fn listed(&self, of: &TokenStream, fields: &[Table], whose: &str) -> Vec<TokenStream> {
        let mut facts = self.places(of);
        let written = |field: &Ident| self.tables.iter().find(|(t, _)| t == field);
        let empty = matches!(self.rest, Some(Rest::Empty(_)));
        for field in fields {
            let Some(list) = &field.list else {
                continue;
            };
            let table = &field.name;
            let (written_table, written_list) = (written(table), written(list));
            if !empty && (written_table.is_none() || written_list.is_none()) {
                continue;
            }
            let keys: Vec<String> = match written_table {
                Some((_, Held::Rows(rows))) => {
                    rows.iter().map(|(key, _)| crate::told::code(key)).collect()
                }
                Some((_, Held::One(_) | Held::List(_))) | None => Vec::new(),
            };
            let at = match (written_list, written_table) {
                (Some((name, _)), _) | (None, Some((name, _))) => name.span(),
                (None, None) => self.name.span(),
            };
            let message = format!(
                "`{list}` does not hold the key of each aggregate of `{table}` once and no other \
                 key, in {whose}: the bounded context keeps the keys of `{table}` in `{list}`, each \
                 once, in the order their aggregates were created, and a context is steady only \
                 so; write `{list}: [{}]`",
                keys.join(", ")
            );
            facts.push(crate::told::assert(
                at,
                &message,
                &quote_spanned! {at=> ::trustbelt_domain::context::listed_once((#of).#table, (#of).#list) },
            ));
        }
        facts
    }

    /// That the keys of each table and each list written out are distinct values, one assertion
    /// for each pair at the line of the later key: two texts can be one key (`OrderId(7)` and a
    /// constant of the value 7), and a table written out with one key twice would hold one
    /// aggregate where the text shows two. `whose` names the context written out in the message.
    pub fn distinct(&self, whose: &str) -> Vec<TokenStream> {
        let mut facts = Vec::new();
        for (table, held) in &self.tables {
            let keys: Vec<&Expr> = match held {
                Held::Rows(rows) => rows.iter().map(|(k, _)| k).collect(),
                Held::List(keys) => keys.iter().collect(),
                Held::One(_) => Vec::new(),
            };
            for (at, later) in keys.iter().enumerate() {
                for earlier in &keys[..at] {
                    let span = syn::spanned::Spanned::span(later);
                    let message = format!(
                        "this key of `{table}` in {whose} is the same value as `{}` written before \
                         it, so `{table}` would hold one entry where the text shows two: write each \
                         key once",
                        crate::told::code(earlier)
                    );
                    let (later, earlier) =
                        (formula(&quote! { #later }), formula(&quote! { #earlier }));
                    facts.push(crate::told::assert(
                        span,
                        &message,
                        &quote_spanned! {span=> #later != #earlier },
                    ));
                }
            }
        }
        facts
    }

    /// For each table and each key written anywhere in the context that is of the table's kind
    /// of key, whether the table holds it, and that a table written empty holds nothing: the
    /// facts Verus needs to read a written-out map. A key is of a table's kind when it is made
    /// like the table's own keys (`BookingId(1)` and `BookingId(2)`), or named for the type of
    /// its keys where the block knows it (`known`, a table and the type of its keys): a key of
    /// another type cannot be asked of the table.
    pub fn holds(&self, of: &TokenStream, known: &[(Ident, String)]) -> Vec<TokenStream> {
        self.held(of, known)
            .into_iter()
            .map(|fact| quote! { assert(#fact); })
            .collect()
    }

    /// The facts of [`ContextValue::holds`], each as a formula. A table of `known` that `rest:
    /// empty` covers is read as one written empty.
    pub fn held(&self, of: &TokenStream, known: &[(Ident, String)]) -> Vec<TokenStream> {
        let nothing: Vec<(Expr, StateExpr)> = Vec::new();
        let covered: Vec<(&Ident, &Vec<(Expr, StateExpr)>)> = match &self.rest {
            Some(Rest::Empty(_)) => known
                .iter()
                .filter(|(table, _)| !self.tables.iter().any(|(t, _)| t == table))
                .map(|(table, _)| (table, &nothing))
                .collect(),
            Some(Rest::After(_, _)) | None => Vec::new(),
        };
        // Rows put in a table that held others (`then`, a context supposed after a scenario):
        // only the keys written are known to stand there.
        let put_in = self.kind == OutAt::Then || matches!(self.rest, Some(Rest::After(_, _)));
        fn made_by(key: &Expr) -> Option<String> {
            match key {
                Expr::Call(call) => match call.func.as_ref() {
                    Expr::Path(path) => Some(quote! { #path }.to_string()),
                    _ => None,
                },
                Expr::Path(path) => Some(quote! { #path }.to_string()),
                Expr::Struct(made) => {
                    let path = &made.path;
                    Some(quote! { #path }.to_string())
                }
                _ => None,
            }
        }
        let tables: Vec<(&Ident, &Vec<(Expr, StateExpr)>)> = self
            .tables
            .iter()
            .filter_map(|(table, held)| match held {
                Held::Rows(rows) => Some((table, rows)),
                Held::One(_) | Held::List(_) => None,
            })
            .chain(covered)
            .collect();
        // Each key once, however many tables write it.
        let mut keys: Vec<&Expr> = Vec::new();
        for key in tables
            .iter()
            .flat_map(|(_, rows)| rows.iter().map(|(k, _)| k))
        {
            if !keys
                .iter()
                .any(|k| quote! { #k }.to_string() == quote! { #key }.to_string())
            {
                keys.push(key);
            }
        }
        let mut facts = Vec::new();
        for (table, rows) in tables {
            if rows.is_empty() && !put_in {
                let same = extensionally_equal();
                facts.push(quote! { (#of).#table #same ::vstd::prelude::Map::empty() });
            }
            let mut kinds: Vec<Option<String>> = rows.iter().map(|(k, _)| made_by(k)).collect();
            if let Some((_, key_type)) = known.iter().find(|(t, _)| t == table) {
                kinds.push(Some(key_type.clone()));
            }
            for key in &keys {
                let kind = made_by(key);
                if kind.is_none() || !kinds.contains(&kind) {
                    continue;
                }
                let held = rows
                    .iter()
                    .any(|(k, _)| quote! { #k }.to_string() == quote! { #key }.to_string());
                if put_in && !held {
                    continue;
                }
                let key = formula(&quote! { #key });
                if held {
                    facts.push(quote! { (#of).#table.contains_key(#key) });
                } else {
                    facts.push(quote! { !(#of).#table.contains_key(#key) });
                }
            }
        }
        facts
    }
}

/// What `then` asserts of a state written with `..before`, of `was`, what its table held under
/// its key in `given` (where `held` says it held one) or the aggregate alone as it was: at
/// `before`, that it stood in that state; at each field written beside it, that the field
/// changed. Nothing for a state written whole.
fn kept_and_changed(
    state: &StateExpr,
    was: &TokenStream,
    held: Option<&TokenStream>,
) -> syn::Result<Vec<TokenStream>> {
    let Some(before) = &state.before else {
        return Ok(Vec::new());
    };
    let name = &state.name;
    let alone = state.is_alone();
    let written = match &state.aggregate {
        Some(aggregate) if !alone => format!("{aggregate}::{name}"),
        Some(_) | None => name.to_string(),
    };
    let mut facts = Vec::new();
    let at = before.span();
    let stood = match (held, alone) {
        (Some(held), true) => Some(quote_spanned! {at=> #held }),
        (Some(held), false) => Some(quote_spanned! {at=> #held && (#was is #name) }),
        (None, true) => None,
        (None, false) => Some(quote_spanned! {at=> (#was is #name) }),
    };
    if let Some(stood) = stood {
        facts.push(crate::told::assert(
            at,
            &format!(
                "`..before` keeps what the aggregate held in `given`, and it was no `{written}` \
                 there: write the aggregate whole"
            ),
            &stood,
        ));
    }
    let read = if alone {
        quote! { (#was) }
    } else {
        let held = Ident::new(&format!("{name}_0"), name.span());
        quote! { (#was)->#held }
    };
    for (field, value) in state.fields.iter().flatten() {
        let value = twin(&quote! { #value }, Mode::Formula);
        let at = field.span();
        facts.push(crate::told::assert(
            at,
            &format!(
                "this is what `{field}` held in `given`: beside `..before`, write only the fields \
                 that changed; delete it"
            ),
            &quote_spanned! {at=> #read.#field != #value },
        ));
    }
    Ok(facts)
}

/// A field of a context written out as an author names it, for the messages: `parcels: { .. }`,
/// `opened: [..]`, `book: Book { .. }`.
fn written_empty(table: &Table, field: &Ident) -> String {
    match (&table.key, table.list.as_ref() == Some(field)) {
        (_, true) => format!("{field}: [..]"),
        (Some(_), false) => format!("{field}: {{ .. }}"),
        (None, false) => format!("{field}: {} {{ .. }}", table.aggregate),
    }
}

/// The refusal of a context written out that leaves `field` unnamed without `rest`: it names the
/// field, shows how to name it (`shown`), and shows `rest: empty`.
pub(crate) fn left_unnamed(name: &str, field: &str, shown: &str) -> String {
    format!(
        "`{name}` written out does not name `{field}`, and nothing is by default: name it, \
         `{shown}`, or end the context with `rest: empty,`, which says that every table not \
         named holds nothing, every list is empty, and an aggregate alone is its initial value"
    )
}

/// The refusal of a `rest` in a context written out that names every field.
pub(crate) fn covers_nothing(name: &str) -> String {
    format!(
        "`{name}` written out names every field, so `rest` covers nothing: delete it, since \
         there is one way to write each thing"
    )
}

pub(crate) struct BoundedContext {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) tables: Vec<Table>,
    pub(crate) actors: Vec<ActorDecl>,
    pub(crate) commands: Vec<CommandDecl>,
    pub(crate) requests: Vec<Request>,
    pub(crate) waiting: Vec<Wait>,
    /// The rows of `waiting` of states that wait for nothing.
    pub(crate) idle: Vec<Idle>,
    pub(crate) policies: Vec<Policies>,
    pub(crate) invariants: Vec<Invariant>,
    /// What the context opens to the contexts tied to it (`open`), the last field; none where the
    /// block does not write it.
    pub(crate) open: Option<crate::open::Opened>,
    /// The block's text as written, or the gathered form of a context in parts, which the macro
    /// that carries it to a tie holds.
    pub(crate) text: TokenStream,
}

/// The body of `requests`: each request with the types it holds, then `answered by` and the
/// external commands that may answer it, or `nothing`.
fn requests_of(input: ParseStream<'_>) -> syn::Result<Vec<Request>> {
    named_types(input, "the request")
}

/// The body of `waiting`: for each aggregate with its key, a row for every state but its initial
/// and terminal ones, which names what it waits for or says `nothing`.
fn waiting_of(input: ParseStream<'_>) -> syn::Result<Vec<WaitRow>> {
    let place = Place::new("bounded_context", "in `waiting`", WAIT_EXAMPLE);
    place.group(
        input,
        Delimiter::Brace,
        "the rows of `waiting` of each aggregate in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut out = Vec::new();
    while !inside.is_empty() {
        let aggregate = place.name(
            &inside,
            "the aggregate whose states wait, with the name of its key, as in `Order(id) { .. }`",
        )?;
        if !inside.peek(syn::token::Paren) {
            return Err(crate::fields::here(
                &inside,
                format!(
                    "the rows of `{aggregate}` in `waiting` name its key, as `policies` does: \
                     `{aggregate}(id) {{ .. }}`; an aggregate alone, under no key, waits for \
                     nothing, and the actor of a command on it is told `Done`"
                ),
            ));
        }
        let key = bound_key(&inside, &aggregate, &place, "waiting")?;
        place.group(
            &inside,
            Delimiter::Brace,
            &format!("the rows of `{aggregate}` in braces, after `{aggregate}({key})`"),
        )?;
        let rows;
        syn::braced!(rows in inside);
        while !rows.is_empty() {
            out.push(wait_of(&rows, &aggregate, &key)?);
        }
        end_of_group(&inside)?;
    }
    Ok(out)
}

/// The name a group of `waiting` or a command binds its key to, in parentheses: `(id)`. The type
/// of the key is the table's, which says it once (`orders: Order by OrderId`), so `(id: OrderId)`
/// is refused with the form to write.
fn bound_key(input: ParseStream<'_>, of: &Ident, place: &Place, field: &str) -> syn::Result<Ident> {
    let key;
    syn::parenthesized!(key in input);
    let bound = place.name(
        &key,
        &format!("the name `{of}` binds its key to, as in `{of}(id)`"),
    )?;
    if key.peek(Token![:]) {
        let colon: Token![:] = key.parse()?;
        return Err(syn::Error::new(
            colon.span,
            format!(
                "the key of `{of}` is bound by its name alone, `{of}({bound})`, as `policies` \
                 binds `Order(id)`: its type stands in the table, `orders: Order by OrderId`, \
                 which says it once; delete `: ..` here, in `{field}`"
            ),
        ));
    }
    place.ended(&key, "nothing after the name of the key")?;
    Ok(bound)
}

/// One row of `waiting`, in the group of `aggregate` whose key is bound to `key`: the states,
/// `=>`, what an actor is told with each value it carries and its type, and the requests that
/// bring the answer.
fn wait_of(input: ParseStream<'_>, aggregate: &Ident, key: &Ident) -> syn::Result<WaitRow> {
    let form = |what: &str| {
        format!(
            "{what}. A row of `waiting` names a state of `{aggregate}` that waits, or several \
             joined by `|`, then `=>` and what an actor is told while the aggregate stands in it, \
             each value it carries with its type, and the requests that bring the answer:\n    \
             {WAIT_EXAMPLE}"
        )
    };
    let docs = docs(input)?;
    let place = Place::new(
        "bounded_context",
        format!("in a row of `{aggregate}` in `waiting`"),
        WAIT_EXAMPLE,
    );
    let states = alternatives(input, &place)?;
    if !input.peek(Token![=>]) {
        return Err(crate::fields::here(
            input,
            form("write `=>` after the state that waits, then what an actor is told"),
        ));
    }
    let _arrow: Token![=>] = input.parse()?;
    if is_word(input, "nothing") {
        let nothing: Ident = input.parse()?;
        if let Some(doc) = docs.first() {
            return Err(syn::Error::new_spanned(
                doc,
                "a row that waits for nothing has no doc comment: nothing is awaited for it to \
                 say what it is, and the document says that the state waits for nothing; delete \
                 it, or say why in a `//` comment",
            ));
        }
        if !input.peek(Token![;]) {
            return Err(syn::Error::new(
                nothing.span(),
                format!(
                    "a state that waits for nothing waits for nothing else: end the row with `;` \
                     after `nothing`, `{IDLE_EXAMPLE}`"
                ),
            ));
        }
        let _semi: Token![;] = input.parse()?;
        read_or_unbound(&states, &TokenStream::new())?;
        return Ok(WaitRow::Nothing(Idle {
            aggregate: aggregate.clone(),
            key: key.clone(),
            states,
        }));
    }
    let name = place.name(input, "what an actor is told the aggregate waits for")?;
    let place = place.at(format!("in the row of `{name}` in `waiting`"), WAIT_EXAMPLE);
    let mut types = Vec::new();
    let mut values = Vec::new();
    if input.peek(syn::token::Paren) {
        let held;
        syn::parenthesized!(held in input);
        while !held.is_empty() {
            let value = place.expr(&held)?;
            if !held.peek(Token![:]) {
                return Err(crate::fields::here(
                    &held,
                    form(&format!(
                        "write the type of each value `{name}` carries after it, as in \
                         `{name}(id: OrderId)`"
                    )),
                ));
            }
            let _colon: Token![:] = held.parse()?;
            let ty = place.ty(&held)?;
            named_type(&ty, |bare, kind| {
                format!(
                    "a value of the thing awaited `{name}` is of the bare type `{bare}`: what \
                     it holds is a value of the domain, with a name that says what it means. {}; \
                     and write its name here, as the shop's `Payment(id: OrderId)`",
                    declare(bare, kind, "OrderId")
                )
            })?;
            values.push(value);
            types.push(ty);
            if held.peek(Token![,]) {
                let _comma: Token![,] = held.parse()?;
            }
        }
    }
    let asked_form = form(&format!(
        "say which requests bring what `{name}` waits for, after it: `, asked by \
         AskPayment(id)`, several joined by `,`; a timer is a request to the clock, `asked by \
         WakeOn(id, application.due)`"
    ));
    if !input.peek(Token![,]) {
        return Err(crate::fields::here(input, &asked_form));
    }
    let _comma: Token![,] = input.parse()?;
    word(input, "asked", &asked_form)?;
    word(input, "by", &asked_form)?;
    let mut asked = Vec::new();
    loop {
        let request: Ident = input
            .parse()
            .map_err(|error| syn::Error::new(error.span(), &asked_form))?;
        let arguments = if input.peek(syn::token::Paren) {
            let arguments: proc_macro2::Group = input.parse()?;
            quote! { #arguments }
        } else {
            TokenStream::new()
        };
        asked.push((request, arguments));
        if input.peek(Token![,]) {
            let _comma: Token![,] = input.parse()?;
        } else {
            break;
        }
    }
    if !input.peek(Token![;]) {
        return Err(crate::fields::here(
            input,
            form(&format!(
                "end the row of `{name}` with `;` after the last request it is asked by"
            )),
        ));
    }
    let _semi: Token![;] = input.parse()?;
    // A name the row binds to its state is read in its value or in what asks for it.
    let read: TokenStream = values
        .iter()
        .map(ToTokens::to_token_stream)
        .chain(asked.iter().map(|(_, arguments)| arguments.clone()))
        .collect();
    shared_binding(&states, WAIT_SEVERAL_EXAMPLE)?;
    read_or_unbound(&states, &read)?;
    Ok(WaitRow::Waits(Wait {
        docs,
        name,
        types,
        values,
        aggregate: aggregate.clone(),
        key: key.clone(),
        states,
        asked,
    }))
}

/// Requests with the types they hold and what answers each, `AskPayment(OrderId), answered by
/// RecordPayment;`: `what` says what each is, as in "the request".
fn named_types(input: ParseStream<'_>, what: &str) -> syn::Result<Vec<Request>> {
    let place = Place::new("bounded_context", "in `requests`", REQUESTS_EXAMPLE);
    place.group(
        input,
        Delimiter::Brace,
        "the requests in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut out = Vec::new();
    while !inside.is_empty() {
        let docs = docs(&inside)?;
        let begin = inside.cursor();
        let name = place.name(&inside, &format!("the name of {what}"))?;
        let mut types = Vec::new();
        if inside.peek(syn::token::Paren) {
            let held;
            syn::parenthesized!(held in inside);
            let types_at = place.at(format!("in the types `{name}` holds"), REQUESTS_EXAMPLE);
            while !held.is_empty() {
                let ty = types_at.ty(&held)?;
                named_type(&ty, |bare, kind| {
                    format!(
                        "an argument of {what} `{name}` is of the bare type `{bare}`: what it \
                         holds is a value of the domain, with a name that says what it means. {}; \
                         and write its name here, as the shop's `AskPayment(OrderId)`",
                        declare(bare, kind, "OrderId")
                    )
                })?;
                types.push(ty);
                if held.peek(Token![,]) {
                    let _comma: Token![,] = held.parse()?;
                }
            }
        }
        let answered_by = answered_by(&inside, &name)?;
        out.push(Request {
            docs,
            name,
            types,
            answered_by,
        });
        end_of_entry(&inside, begin, Ends::Semicolon)?;
    }
    Ok(out)
}

/// What answers the request `name`, after the types it holds: `, answered by RecordPayment`,
/// several joined by `|`, or `, answered by nothing`. It is a decision, so it is always written.
fn answered_by(input: ParseStream<'_>, name: &Ident) -> syn::Result<Vec<Ident>> {
    let form = |what: &str| {
        format!(
            "{what}. A request says which external commands of the context may answer it, what \
             comes back from the outside, after `answered by`, several joined by `|`; or \
             `answered by nothing`, where nothing comes back. It is a decision, so it is always \
             written:\n    {REQUESTS_EXAMPLE}"
        )
    };
    let wanted = form(&format!(
        "say what answers `{name}`, after the types it holds: `, answered by RecordPayment;`, \
         or `, answered by nothing;`"
    ));
    if !is_answered(input) {
        return Err(crate::fields::here(input, wanted));
    }
    let _comma: Token![,] = input.parse()?;
    word(input, "answered", &wanted)?;
    let by = word(input, "by", &wanted)?;
    if is_word(input, "nothing") {
        let _nothing: Ident = input.parse()?;
        return Ok(Vec::new());
    }
    let named = form(&format!(
        "name the external commands that answer `{name}` after `answered by`, as `answered by \
         RecordPayment`, or write `answered by nothing`"
    ));
    let mut answers: Vec<Ident> = Vec::new();
    loop {
        if input.fork().parse::<Ident>().is_err() {
            return Err(if answers.is_empty() {
                syn::Error::new(by.span(), &named)
            } else {
                crate::fields::here(input, &named)
            });
        }
        let command: Ident = input.parse()?;
        if answers.contains(&command) {
            return Err(syn::Error::new(
                command.span(),
                format!(
                    "`{command}` is named twice after `answered by` of `{name}`: name each \
                     command that answers it once, as `answered by RecordPayment | RecordRefund`"
                ),
            ));
        }
        answers.push(command);
        if input.peek(Token![|]) {
            let _bar: Token![|] = input.parse()?;
        } else if input.peek(Token![,]) && input.peek2(Ident) && !input.peek3(syn::token::Paren) {
            // `answered by A, B`, as `asked by` joins its requests.
            return Err(crate::fields::here(
                input,
                format!(
                    "the commands that answer `{name}` are joined by `|`, as `sent by` joins its \
                     actors: `answered by {} | ..;`",
                    answers
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(" | ")
                ),
            ));
        } else {
            return Ok(answers);
        }
    }
}

/// Whether `, answered` follows.
fn is_answered(input: ParseStream<'_>) -> bool {
    let ahead = input.fork();
    ahead.parse::<Token![,]>().is_ok() && is_word(&ahead, "answered")
}

/// The name of a command, its key and the command itself: `Pack(id)`, or `Post { .. }` for a
/// command on an aggregate alone.
fn command_value(
    input: ParseStream<'_>,
    place: &Place,
) -> syn::Result<(Ident, Option<Expr>, TokenStream)> {
    let routed = place.name(input, "the name of the command")?;
    let key = if input.peek(syn::token::Paren) {
        let key;
        syn::parenthesized!(key in input);
        let key_at = place.at(
            format!("{}, in the key of `{routed}`", place.part()),
            "now Pack(id),",
        );
        let read = key_at.expr(&key)?;
        key_at.ended(&key, "nothing after the key")?;
        Some(read)
    } else {
        None
    };
    // A command that carries nothing is written by its name alone, `now Pack(id)`.
    if !input.peek(syn::token::Brace) {
        return Ok((routed.clone(), key, quote! { #routed }));
    }
    let fields: proc_macro2::Group = input.parse()?;
    no_empty_fields(&routed, &fields)?;
    let command = quote! { #routed #fields };
    Ok((routed, key, command))
}

/// Refuses a command written with braces that hold nothing, `Pack(id) {}`: a command that carries
/// nothing is written by its name alone.
pub(crate) fn no_empty_fields(routed: &Ident, fields: &proc_macro2::Group) -> syn::Result<()> {
    if fields.stream().is_empty() {
        return Err(syn::Error::new(
            fields.span(),
            format!(
                "`{routed} {{}}` carries nothing: a command that carries nothing is written by its \
                 name alone, `{routed}(id)` or `{routed}` on an aggregate alone; delete `{{}}`"
            ),
        ));
    }
    Ok(())
}

fn then(input: ParseStream<'_>, place: &Place) -> syn::Result<Then> {
    let word = place.name(
        input,
        "what the policy does: `now`, `attempt`, `outside`, `later` or `each` and what it issues, or `nothing`",
    )?;
    match word.to_string().as_str() {
        "each" => Ok(Then::Each(Box::new(each_of(input, place, word)?))),
        "now" | "attempt" | "later" | "outside"
            if is_word(input, "each") && !input.peek2(syn::token::Paren) =>
        {
            let each: Ident = input.parse()?;
            Err(syn::Error::new(each.span(), each_first(&word)))
        }
        "now" => {
            let (routed, key, command) = command_value(input, place)?;
            Ok(Then::Now(routed, key, command))
        }
        "attempt" => {
            let (routed, key, command) = command_value(input, place)?;
            Ok(Then::Attempt(routed, key, command))
        }
        "outside" => {
            let request = place.name(input, "the request after `outside`")?;
            place.group(
                input,
                Delimiter::Parenthesis,
                &format!("the arguments of `{request}` in parentheses"),
            )?;
            let arguments: proc_macro2::Group = input.parse()?;
            Ok(Then::Outside(request, quote! { #arguments }))
        }
        "later" => {
            let (routed, key, command) = command_value(input, place)?;
            crate::fields::word(
                input,
                "because",
                "a command put off says why: `because HotAggregate`",
            )?;
            let reason = place.name(
                input,
                "the reason after `because`, as in `because HotAggregate`",
            )?;
            Ok(Then::Later(routed, key, command, reason))
        }
        _ => Err(syn::Error::new(
            word.span(),
            "the policy of an event is `now`, `attempt`, `outside`, `later` or `each`, or `nothing`",
        )),
    }
}

/// What a row writes for each element of a list: `each`, the field of the event that holds the
/// list, `,`, a closure that names each element and its type, and what it issues for an element,
/// with its word.
fn each_of(input: ParseStream<'_>, place: &Place, word: Ident) -> syn::Result<Each> {
    let at = place.at(
        format!(
            "{}, in a thing issued for each element of a list",
            place.part()
        ),
        EACH_EXAMPLE,
    );
    let list = at.name(
        input,
        "the field of the event that holds the list, after `each`",
    )?;
    let _comma: Token![,] = at.token(
        input,
        &format!("`,` and the closure that gives what is issued for each element of `{list}`"),
    )?;
    let _open: Token![|] = at.token(
        input,
        "a closure that names each element and its type, `|attendee: MemberId|`",
    )?;
    let element = at.name(input, "the name the closure binds each element to")?;
    if !input.peek(Token![:]) || input.peek(Token![::]) {
        return Err(syn::Error::new(
            element.span(),
            format!(
                "`|{element}|` names no type: the closure of `each` names the type of what it \
                 binds, as `all`, `any` and `sum` do, `|{element}: <the type of the elements of \
                 {list}>|`, as in `{EACH_EXAMPLE}`"
            ),
        ));
    }
    let _colon: Token![:] = input.parse()?;
    let ty = at.ty(input)?;
    let _close: Token![|] = at.token(
        input,
        "`|` after the type of each element: the closure binds one element",
    )?;
    let words = ["now", "attempt", "outside", "later"];
    if is_word(input, "each") {
        let found: Ident = input.parse()?;
        return Err(syn::Error::new(
            found.span(),
            format!(
                "an `each` gives one thing for each element, `now`, `attempt`, `outside` or \
                 `later`, and no `each` of its own: a list inside each element of `{list}` is not \
                 walked. Carry the elements of the inner lists in a list of the event, and write \
                 `each <that list>, |..| ..`, as in `{EACH_EXAMPLE}`"
            ),
        ));
    }
    if !words.iter().any(|w| is_word(input, w)) {
        let found: TokenStream = input
            .fork()
            .parse::<proc_macro2::TokenTree>()
            .map_or_else(|_| TokenStream::new(), proc_macro2::TokenTree::into);
        let span = found
            .clone()
            .into_iter()
            .next()
            .map_or(element.span(), |t| t.span());
        return Err(syn::Error::new(
            span,
            format!(
                "the closure of `each` gives one thing for each element with its word, `now`, \
                 `attempt`, `outside` or `later`: `|{element}: ..| now Certify({element})`, as in \
                 `{EACH_EXAMPLE}`"
            ),
        ));
    }
    let item = then(input, &at)?;
    Ok(Each {
        word,
        list,
        element,
        ty,
        item,
    })
}

/// The refusal of `now each`, `attempt each`, `outside each` and `later each`: `each` comes first,
/// and what it issues for an element after its closure, with its word.
fn each_first(word: &Ident) -> String {
    let item = match word.to_string().as_str() {
        "outside" => "outside Remind(attendee)".to_string(),
        "later" => "later Settle(attendee) because HotAggregate".to_string(),
        other => format!("{other} Certify(attendee)"),
    };
    format!(
        "`{word} each` is not a form: a row issues something for each element of a list with \
         `each` first, the list and a closure, and what it issues for an element after the \
         closure, with its word: `Hold::Given {{ attendees }} => each attendees, |attendee: \
         MemberId| {item};`"
    )
}

/// The tables of the block that declares a context: `orders: Order by OrderId`, `loans: Loan by
/// LoanId, listed in opened`, `book: Book`.
/// Refuses a field of the context named `rest`, the word a context written out ends with.
fn rest_is_no_field(field: &Ident) -> syn::Result<()> {
    if field == "rest" {
        return Err(syn::Error::new(
            field.span(),
            "`rest` is the word a context written out ends with (`rest: empty`, `rest: after \
             <scenario>`), and no field of a context: give the table another name, `remainders: \
             Remainder by RemainderId`",
        ));
    }
    Ok(())
}

fn tables_of(input: ParseStream<'_>, name: &Ident) -> syn::Result<Vec<Table>> {
    let place = Place::new(
        "bounded_context",
        format!("in the tables of `{name}`"),
        format!(
            "{name} {{ orders: Order by OrderId, loans: Loan by LoanId, listed in opened, book: Book, }}"
        ),
    );
    place.group(
        input,
        Delimiter::Brace,
        &format!("the tables of `{name}` in braces after its name"),
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut tables = Vec::new();
    while !inside.is_empty() {
        let table_docs = crate::fields::docs(&inside)?;
        let begin = inside.cursor();
        let table = place.name(&inside, "the name of a table")?;
        rest_is_no_field(&table)?;
        let _colon: Token![:] =
            place.token(&inside, &format!("`:` and the aggregate after `{table}`"))?;
        let aggregate = place.name(&inside, &format!("the aggregate `{table}` holds"))?;
        // A table names the key of its aggregates; an aggregate alone names none.
        let key = if is_word(&inside, "by") {
            let _by: Ident = inside.parse()?;
            let key = place.ty(&inside)?;
            named_type(&key, |bare, kind| {
                format!(
                    "the key of the table `{table}` is of the bare type `{bare}`: a key is a value \
                     of the domain, with a name that says what it names. {}; and write `{table}: \
                     {aggregate} by {aggregate}Id`",
                    declare(bare, kind, &format!("{aggregate}Id"))
                )
            })?;
            Some(key)
        } else {
            None
        };
        if !inside.is_empty() && !inside.peek(Token![,]) {
            return Err(place.refused(
                &inside,
                &if key.is_some() {
                    format!("`,` and the next table after `{table}: {aggregate} by ..`")
                } else {
                    format!("`by` and the type of the keys after `{aggregate}`, or `,` and the next table")
                },
            ));
        }
        // The last table too ends with its `,`.
        if inside.is_empty() {
            end_of_entry(&inside, begin, Ends::Comma)?;
        }
        let mut list = None;
        if inside.peek(Token![,]) {
            let _comma: Token![,] = inside.parse()?;
            if is_word(&inside, "listed") {
                let listed: Ident = inside.parse()?;
                if key.is_none() {
                    return Err(syn::Error::new(
                        listed.span(),
                        "an aggregate alone has no keys to list: only a table, \
                         `loans: Loan by LoanId, listed in opened`, lists its keys",
                    ));
                }
                if !inside.peek(Token![in]) {
                    return Err(crate::fields::here(
                        &inside,
                        "a table lists its keys in a field of the context: `listed in opened`",
                    ));
                }
                let _in: Token![in] = inside.parse()?;
                list =
                    Some(place.name(&inside, "the field that lists the keys, after `listed in`")?);
                end_of_entry(&inside, begin, Ends::Comma)?;
            }
        }
        tables.push(Table {
            docs: table_docs,
            name: table,
            aggregate,
            key,
            list,
        });
    }
    Ok(tables)
}

/// The body of `commands`: one row for each command, which holds everything the context says of
/// it.
fn commands_of(input: ParseStream<'_>) -> syn::Result<Vec<CommandDecl>> {
    let place = Place::new("bounded_context", "in `commands`", COMMANDS_FORMS);
    place.group(
        input,
        Delimiter::Brace,
        "the commands in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut commands = Vec::new();
    while !inside.is_empty() {
        let begin = inside.cursor();
        commands.push(command_of(&inside, &place)?);
        end_of_entry(&inside, begin, Ends::Semicolon)?;
    }
    Ok(commands)
}

/// The rows of `commands` as an author writes them, for the messages.
pub(crate) const COMMANDS_FORMS: &str = "commands {\n        external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,\n            shown by an_order_is_placed_and_its_payment_asked_for;\n        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n            proved by lemma_recording_a_payment_keeps_the_invariants,\n            shown by a_paid_order_is_packed_in_the_same_unit_of_work;\n        internal Pack(id) creates parcels;\n    }";

/// The clauses of an external command after its table, in the one order they are written.
const CLAUSES: [&str; 4] = ["sent by", "facts:", "proved by", "shown by"];

/// One row of `commands`.
fn command_of(inside: ParseStream<'_>, place: &Place) -> syn::Result<CommandDecl> {
    let docs = crate::fields::docs(inside)?;
    let kind_word = place.name(inside, "`external` or `internal`, then the command")?;
    let kind = match kind_word.to_string().as_str() {
        "external" => Kind::External,
        "internal" => Kind::Internal,
        _ => {
            return Err(syn::Error::new(
                kind_word.span(),
                "a command is `external` (it starts a chain) or `internal` (only a reaction issues it)",
            ));
        }
    };
    let routed = place.name(
        inside,
        &format!("the name of the command after `{kind_word}`"),
    )?;
    let place = place.at(
        format!("in the command `{routed}` of `commands`"),
        COMMANDS_FORMS,
    );
    // An external command names its case of `Rejection`, beside the frame's refusals.
    if let Some((refusal, when)) = crate::scenario::REFUSALS
        .iter()
        .find(|(refusal, _)| routed == refusal)
    {
        return Err(syn::Error::new(
            routed.span(),
            format!(
                "a command may not be named `{refusal}`: `Rejection` names by it the frame's \
                 refusal where {when}, beside a case for each external command; name the command \
                 for what it asks, as in `external PlaceOrder(id) creates orders, ..`"
            ),
        ));
    }
    // A command names the key of the aggregate it changes by its name alone, `(id)`; a command on
    // an aggregate alone names none.
    let key = if inside.peek(syn::token::Paren) {
        Some(bound_key(inside, &routed, &place, "commands")?)
    } else {
        None
    };
    // A fact reads the command as `command`, and the code that checks it names what it gives
    // `truthful`, which Verus refuses as the name of a parameter whatever the hygiene of either:
    // the key of a command that may carry a fact has a name of its own.
    if let Some(key_name) = &key
        && kind == Kind::External
    {
        let taken = if key_name == "command" {
            Some("the name its fact reads the command by, which the key would hide")
        } else if key_name == "truthful" {
            Some(
                "the name the block gives what checking its fact gives, which a parameter may \
                 not share",
            )
        } else {
            None
        };
        if let Some(why) = taken {
            return Err(syn::Error::new(
                key_name.span(),
                format!(
                    "the key of `{routed}` is named `{key_name}`, {why}: name the key for what it \
                     is, as in `external {routed}(id) on orders, ..`"
                ),
            ));
        }
    }
    let creates = if is_word(inside, "creates") {
        let _creates: Ident = inside.parse()?;
        true
    } else {
        word(
            inside,
            "on",
            "a command changes an aggregate of a table (`on orders`) or creates one (`creates parcels`)",
        )?;
        false
    };
    let table = place.name(inside, "the table after `on` or `creates`")?;
    let how = if creates { "creates" } else { "on" };
    let mut sent_by = SentBy::Listed(Vec::new());
    let mut facts = None;
    let mut tied = None;
    let mut facts_said = false;
    let mut proved = None;
    let mut shown = None;
    if kind == Kind::Internal {
        if inside.peek(Token![,]) {
            return Err(crate::fields::here(
                inside,
                format!(
                    "`{routed}` is an internal command: only a reaction issues it, so no actor \
                     sends it, it carries no fact, its proof is that of the command that leads to \
                     it, and no scenario starts with it; end it after its table, `internal \
                     {routed}(..) {how} {table};`, or make it `external`: `external {routed}(..) \
                     {how} {table}, sent by .., facts: .., shown by ..;`"
                ),
            ));
        }
        no_doc_without_a_fact(&docs, &routed)?;
        return Ok(CommandDecl {
            docs,
            kind,
            name: routed,
            key,
            key_type: None,
            facts,
            tied,
            creates,
            table,
            sent_by,
            proved,
            shown,
        });
    }
    let form = |what: &str| {
        format!(
            "{what}. The row of an external command says, after its table and in this order, who \
             sends it (`sent by`), what it says of other aggregates (`facts:`, a condition or \
             `none`), the lemma written by hand that proves it where the block does not \
             (`proved by`), and the scenario that shows it carried out (`shown by`):\n    \
             {COMMANDS_FORMS}"
        )
    };
    // The clause read last, by its place in `CLAUSES`.
    let mut last: Option<usize> = None;
    loop {
        if !inside.peek(Token![,]) {
            break;
        }
        let fork = inside.fork();
        let _comma: Token![,] = fork.parse()?;
        let Ok(said) = fork.parse::<Ident>() else {
            break;
        };
        if said == "waits" {
            return Err(syn::Error::new(
                said.span(),
                format!(
                    "a command does not say what its actor waits for: that is said once for each \
                     state, in `waiting` of the context, and the actor of `{routed}` is told what \
                     the state of the aggregate it was sent to waits for. Delete `waits ..`, and \
                     write a row of `waiting` for each state but the initial and terminal \
                     ones:\n    {WAIT_EXAMPLE}"
                ),
            ));
        }
        let at = match said.to_string().as_str() {
            "sent" => 0,
            "facts" => 1,
            "proved" => 2,
            "shown" => 3,
            _ => {
                return Err(syn::Error::new(
                    said.span(),
                    form(&format!("`{said}` is no clause of the row of `{routed}`")),
                ));
            }
        };
        if last.is_some_and(|last| at <= last) {
            return Err(syn::Error::new(
                said.span(),
                form(&format!(
                    "`{}` stands out of its place in the row of `{routed}`, or is written twice",
                    CLAUSES[at]
                )),
            ));
        }
        let _comma: Token![,] = inside.parse()?;
        let _said: Ident = inside.parse()?;
        match at {
            0 => {
                word(
                    inside,
                    "by",
                    &form("write `sent by` and who may send the command"),
                )?;
                sent_by = sent_by_of(inside, &routed)?;
            }
            1 => {
                let _colon: Token![:] = place.token(inside, "`:` after `facts`")?;
                facts_said = true;
                if crate::open::tied_alone(inside) {
                    tied = Some(inside.parse::<Ident>()?);
                    last = Some(at);
                    continue;
                }
                if is_word(inside, "none") {
                    let _none: Ident = inside.parse()?;
                    last = Some(at);
                    continue;
                }
                let facts_at = place.at(
                    format!("in the facts of `{routed}`"),
                    "facts: (command.membership == Membership::Member) == match members.get(command.member) { Some(Joined) => true, Some(NotJoined) | None => false },",
                );
                read_as_an_invariant(inside)?;
                facts = Some(facts_at.expr(inside)?);
                tied = crate::open::tied(inside)?;
            }
            2 => {
                word(
                    inside,
                    "by",
                    &form("write `proved by` and the lemma written by hand"),
                )?;
                if is_word(inside, "one") {
                    let one: Ident = inside.parse()?;
                    return Err(syn::Error::new(
                        one.span(),
                        format!(
                            "the block writes the proof of the one step of every external command \
                             that names no lemma: delete `, proved by ..` from `{routed}`, or name \
                             a lemma written by hand, `proved by lemma_..`"
                        ),
                    ));
                }
                proved = Some(place.name(inside, "the lemma after `proved by`")?);
            }
            _ => {
                word(inside, "by", &form("write `shown by` and the scenario"))?;
                shown = Some(place.name(inside, "the scenario after `shown by`")?);
            }
        }
        last = Some(at);
    }
    if matches!(&sent_by, SentBy::Listed(listed) if listed.is_empty()) {
        return Err(syn::Error::new(
            routed.span(),
            form(&format!(
                "the external command `{routed}` says who may send it after its table: `, sent by \
                 PaymentProvider`"
            )),
        ));
    }
    if !facts_said {
        return Err(syn::Error::new(
            routed.span(),
            form(&format!(
                "the external command `{routed}` does not say what it says of other aggregates: \
                 after who sends it, write its fact, a condition over the command and the tables \
                 that the unit of work checks before any decision (`, facts: \
                 (command.membership == Membership::Member) == match \
                 members.get(command.member) {{ Some(Joined) => true, Some(NotJoined) | None => \
                 false }}`), or `, facts: none` where it says nothing of them. Nothing else finds \
                 a fact left out: Verus finds one only where an invariant of the context states \
                 the rule"
            )),
        ));
    }
    if shown.is_none() {
        return Err(syn::Error::new(
            routed.span(),
            form(&format!(
                "the external command `{routed}` names the scenario in which a permitted actor \
                 sends it and its whole chain is carried out, last in its row: `, shown by \
                 a_scenario`"
            )),
        ));
    }
    match (&facts, docs.is_empty()) {
        (Some(fact), true) => {
            return Err(syn::Error::new_spanned(
                fact,
                format!(
                    "`{routed}` carries a fact, and its row has no doc comment: a reader needs a \
                     true sentence that says what the fact is, above the row, as in\n    /// The \
                     member says whether they joined, as their card says.\n    external \
                     {routed}(..) {how} {table}, sent by .., facts: .., shown by ..;"
                ),
            ));
        }
        (None, false) => no_doc_without_a_fact(&docs, &routed)?,
        (Some(_), false) | (None, true) => {}
    }
    Ok(CommandDecl {
        docs,
        kind,
        name: routed,
        key,
        key_type: None,
        facts,
        tied,
        creates,
        table,
        sent_by,
        proved,
        shown,
    })
}

/// Refuses a doc comment on a row of `commands` that states no fact: the doc comment of the
/// command's `command!` is its one text, and the row's says what its fact is.
fn no_doc_without_a_fact(docs: &[Attribute], routed: &Ident) -> syn::Result<()> {
    match docs.first() {
        Some(doc) => Err(syn::Error::new_spanned(
            doc,
            format!(
                "a row of `commands` has a doc comment only where it states a fact, and says what \
                 the fact is: the doc comment of `command!` for `{routed}` is the one text of the \
                 command, which the document prints; delete this one"
            ),
        )),
        None => Ok(()),
    }
}

/// Who may send an external command, after `sent by`: `anyone`, or each actor named, with the
/// value it carries where it carries one (`Buyer(command.buyer) | PaymentProvider`).
fn sent_by_of(input: ParseStream<'_>, routed: &Ident) -> syn::Result<SentBy> {
    if is_word(input, "anyone") {
        let anyone: Ident = input.parse()?;
        if input.peek(Token![|]) {
            return Err(syn::Error::new(
                anyone.span(),
                format!(
                    "`anyone` is every actor of the context, so it stands alone: write `sent by \
                     anyone` for `{routed}`, or name each actor who may send it, `sent by \
                     Buyer(command.buyer) | PaymentProvider`"
                ),
            ));
        }
        return Ok(SentBy::Anyone(anyone));
    }
    let mut listed = Vec::new();
    loop {
        let actor: Ident = input.parse().map_err(|error| {
            syn::Error::new(
                error.span(),
                format!(
                    "`sent by` names who may send `{routed}`: an actor of `actors`, with what it \
                     carries where it carries who it is (`sent by Buyer(command.buyer)`), several \
                     joined by `|` (`sent by Buyer(command.buyer) | PaymentProvider`), or \
                     `sent by anyone`"
                ),
            )
        })?;
        if actor == "anyone" {
            return Err(syn::Error::new(
                actor.span(),
                format!(
                    "`anyone` is every actor of the context, so it stands alone: write `sent by \
                     anyone` for `{routed}`"
                ),
            ));
        }
        if syn::ext::IdentExt::unraw(&actor) == "anyone" {
            return Err(syn::Error::new(
                actor.span(),
                format!(
                    "`{actor}` spells the word `anyone`, every actor of the context, which is \
                     no actor's name and is written one way: write `sent by anyone` for \
                     `{routed}`, or name each actor who may send it, `sent by \
                     Buyer(command.buyer) | PaymentProvider`"
                ),
            ));
        }
        let carries = if input.peek(syn::token::Paren) {
            let held;
            syn::parenthesized!(held in input);
            if held.is_empty() {
                return Err(syn::Error::new(
                    actor.span(),
                    format!(
                        "`{actor}()` names no value: write the one `{actor}` must carry, from the \
                         command or its key, `{actor}(command.by)`, or `{actor}` alone for an \
                         actor that carries nothing"
                    ),
                ));
            }
            let value = Place::new(
                "bounded_context",
                format!("in the value `{actor}` carries in `sent by` of `{routed}`"),
                format!("sent by {actor}(command.by)"),
            )
            .expr(&held)?;
            if !held.is_empty() {
                return Err(crate::fields::here(
                    &held,
                    format!(
                        "an actor carries one value: write the one `{actor}` must carry, \
                     `{actor}(command.by)`"
                    ),
                ));
            }
            Some(value)
        } else {
            None
        };
        listed.push((actor, carries));
        if input.peek(Token![|]) {
            let _bar: Token![|] = input.parse()?;
        } else {
            break;
        }
    }
    Ok(SentBy::Listed(listed))
}

/// The body of `actors`: each a name, or a name with the one value of `value_objects!` that says
/// who it is.
fn actors_of(input: ParseStream<'_>) -> syn::Result<Vec<ActorDecl>> {
    let place = Place::new("bounded_context", "in `actors`", ACTORS.example);
    place.group(input, Delimiter::Brace, "the actors in braces")?;
    let inside;
    syn::braced!(inside in input);
    let mut out = Vec::new();
    while !inside.is_empty() {
        let docs = docs(&inside)?;
        let begin = inside.cursor();
        let name = place.name(&inside, "the name of an actor")?;
        if syn::ext::IdentExt::unraw(&name) == "anyone" {
            return Err(syn::Error::new(
                name.span(),
                "`anyone` is the word for every actor of the context, `sent by anyone`, and no \
                 actor's name: name the actor for who it is, as in `/// A signed-in buyer.\n    \
                 Buyer(BuyerId),`",
            ));
        }
        let carries = if inside.peek(syn::token::Paren) {
            let held;
            syn::parenthesized!(held in inside);
            let carried: Type = held.parse().map_err(|error| {
                syn::Error::new(
                    error.span(),
                    format!(
                        "an actor carries one value of `value_objects!`, who it is: \
                         `{name}(BuyerId)`, or nothing, `{name}`"
                    ),
                )
            })?;
            if !held.is_empty() {
                return Err(crate::fields::here(
                    &held,
                    format!(
                        "an actor carries one value of `value_objects!`, who it is: `{name}(BuyerId)`; \
                     a value that holds more is a record there, `BuyerId {{ shop: ShopId, number: \
                     Number }}`"
                    ),
                ));
            }
            named_type(&carried, |bare, kind| {
                format!(
                    "`{name}` carries a bare `{bare}`: an actor carries a value of \
                     `value_objects!`, which says who it is. {}; and write `{name}({name}Id)`",
                    declare(bare, kind, &format!("{name}Id"))
                )
            })?;
            Some(carried)
        } else {
            None
        };
        out.push(ActorDecl {
            docs,
            name,
            carries,
        });
        end_of_entry(&inside, begin, Ends::Comma)?;
    }
    Ok(out)
}

/// The body of `policies`.
pub(crate) fn policies_of(input: ParseStream<'_>) -> syn::Result<Vec<Policies>> {
    let place = Place::new(
        "bounded_context",
        "in `policies`",
        "policies { Order(id) { RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items); } }",
    );
    place.group(
        input,
        Delimiter::Brace,
        "the policies of each aggregate in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut policies = Vec::new();
    while !inside.is_empty() {
        let aggregate = place.name(&inside, "the aggregate whose events the rows follow")?;
        let key = if inside.peek(syn::token::Paren) {
            let key;
            syn::parenthesized!(key in inside);
            let bound = place.name(&key, &format!("the name `{aggregate}` binds its key to"))?;
            place.ended(&key, "nothing after the name of the key")?;
            Some(bound)
        } else {
            None
        };
        place.group(
            &inside,
            Delimiter::Brace,
            &format!("the rows of `{aggregate}` in braces"),
        )?;
        let rows_input;
        syn::braced!(rows_input in inside);
        let row = place.at(
            format!("in a row of `policies` of `{aggregate}`"),
            "RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);",
        );
        let mut rows = Vec::new();
        while !rows_input.is_empty() {
            let command = row.name(&rows_input, "the command whose event the row follows")?;
            let _path: Token![::] = row.token(
                &rows_input,
                &format!("`::` and the event after `{command}`"),
            )?;
            let event = row.name(&rows_input, &format!("the event of `{command}` after `::`"))?;
            let fields = if rows_input.peek(syn::token::Brace) {
                let group: proc_macro2::Group = rows_input.parse()?;
                read_fields(&group, &command, &event)?
            } else {
                Vec::new()
            };
            let _arrow: Token![=>] = row.token(&rows_input, "`=>` after the event")?;
            let mut thens = Vec::new();
            if is_word(&rows_input, "nothing") {
                let _nothing: Ident = rows_input.parse()?;
            } else {
                thens.push(then(&rows_input, &row)?);
                while rows_input.peek(Token![,]) {
                    let _comma: Token![,] = rows_input.parse()?;
                    thens.push(then(&rows_input, &row)?);
                }
            }
            let _semi: Token![;] = row.token(
                &rows_input,
                "`;` after what the row issues, or `,` and another",
            )?;
            each_in_its_row(&thens, &command, &event, &fields, key.as_ref())?;
            // A row names the fields of its event that it reads, and nothing else.
            let read: TokenStream = thens.iter().map(Then::tokens).collect();
            if let Some(unread) = fields.iter().find(|field| !uses(&read, field)) {
                let rest: Vec<String> = fields
                    .iter()
                    .filter(|field| *field != unread)
                    .map(ToString::to_string)
                    .collect();
                let written = if rest.is_empty() {
                    format!("{command}::{event}")
                } else {
                    format!("{command}::{event} {{ {} }}", rest.join(", "))
                };
                return Err(syn::Error::new(
                    unread.span(),
                    format!(
                        "the row of `{command}::{event}` names `{unread}`, and nothing it issues \
                         reads it: a row names the fields of its event it reads and nothing \
                         else; write `{written} => ..`"
                    ),
                ));
            }
            let fields = if fields.is_empty() {
                TokenStream::new()
            } else {
                quote! { { #(#fields),* } }
            };
            rows.push((command, event, fields, thens));
        }
        policies.push(Policies {
            aggregate,
            key,
            rows,
        });
        end_of_group(&inside)?;
    }
    Ok(policies)
}

/// Refuses a thing issued for each element of a list over a list that is not a field of the event
/// the row names, and a closure whose name hides the key or a field the row binds.
fn each_in_its_row(
    thens: &[Then],
    command: &Ident,
    event: &Ident,
    fields: &[Ident],
    key: Option<&Ident>,
) -> syn::Result<()> {
    for then in thens {
        let Then::Each(each) = then else {
            continue;
        };
        if !fields.contains(&each.list) {
            let named = if fields.is_empty() {
                "names none of its fields".to_string()
            } else {
                format!(
                    "names {}",
                    fields
                        .iter()
                        .map(|f| format!("`{f}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            return Err(syn::Error::new(
                each.list.span(),
                format!(
                    "`each {}` walks a list the event carries, and the row of `{command}::{event}` \
                     {named}: name the field of the event that holds the list, \
                     `{command}::{event} {{ {} }} => each {}, |..| ..;`",
                    each.list, each.list, each.list
                ),
            ));
        }
        let seen: Vec<Ident> = key
            .into_iter()
            .cloned()
            .chain(fields.iter().cloned())
            .collect();
        crate::fields::not_hiding(&seen, &each.element)?;
    }
    Ok(())
}

/// The fields of its event a row of `policies` names, `{ address, items }`: names alone, which the
/// row reads; neither `..`, which the block writes, nor braces that name nothing.
fn read_fields(
    group: &proc_macro2::Group,
    command: &Ident,
    event: &Ident,
) -> syn::Result<Vec<Ident>> {
    let place = Place::new(
        "bounded_context",
        format!("in the fields of `{command}::{event}` the row reads"),
        format!("{command}::{event} {{ address, items }} => outside Ship(id, address, items);"),
    );
    let read = |input: ParseStream<'_>| -> syn::Result<Vec<Ident>> {
        let mut names = Vec::new();
        while !input.is_empty() {
            if input.peek(Token![..]) {
                let rest: Token![..] = input.parse()?;
                let named: Vec<String> = names.iter().map(ToString::to_string).collect();
                let written = if named.is_empty() {
                    format!("`{command}::{event}`")
                } else {
                    format!("`{command}::{event} {{ {} }}`", named.join(", "))
                };
                return Err(syn::Error::new(
                    rest.spans[0],
                    format!(
                        "a row names the fields of its event it reads and nothing else, and the \
                         block passes over the rest: write {written}, without `..`"
                    ),
                ));
            }
            let name = place.name(input, "the name of a field the row reads")?;
            if input.peek(Token![:]) {
                return Err(crate::fields::here(
                    input,
                    format!(
                        "a row reads a field of its event by the field's own name: write \
                         `{name}`, and read `{name}` in what the row issues"
                    ),
                ));
            }
            names.push(name);
            if !input.is_empty() {
                let _comma: Token![,] = place.token(input, "`,` between the fields")?;
            }
        }
        Ok(names)
    };
    let names = syn::parse::Parser::parse2(read, group.stream())?;
    if names.is_empty() {
        return Err(syn::Error::new(
            group.span(),
            format!(
                "`{command}::{event} {{}}` names no field: a row that reads nothing of its event \
                 names the event alone, `{command}::{event} => ..`"
            ),
        ));
    }
    Ok(names)
}

/// The pattern of the event of a row of `policies` after its name: the fields the row reads and
/// `..` for the rest, which fits an event that carries something and one that carries nothing.
pub(crate) fn row_fields(fields: &TokenStream) -> TokenStream {
    let names: Vec<proc_macro2::TokenTree> = fields
        .clone()
        .into_iter()
        .flat_map(|tree| match tree {
            proc_macro2::TokenTree::Group(group) => group
                .stream()
                .into_iter()
                .filter(|t| matches!(t, proc_macro2::TokenTree::Ident(_)))
                .collect::<Vec<_>>(),
            other => vec![other],
        })
        .collect();
    quote! { { #(#names,)* .. } }
}

/// The body of `invariants`, of the context `context`.
pub(crate) fn invariants_of(
    input: ParseStream<'_>,
    context: &Ident,
) -> syn::Result<Vec<Invariant>> {
    let place = Place::new("bounded_context", "in `invariants`", INVARIANT_EXAMPLE);
    place.group(
        input,
        Delimiter::Brace,
        "the invariants in braces, or `: none`",
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut invariants = Vec::new();
    while !inside.is_empty() {
        let docs = crate::fields::docs(&inside)?;
        let begin = inside.cursor();
        let invariant = place.name(&inside, "the name of an invariant")?;
        let _colon: Token![:] =
            place.token(&inside, &format!("`:` and the formula after `{invariant}`"))?;
        let form = |what: &str| {
            format!(
                "{what}: an invariant of the context is its name, its formula, and after it the \
                 word `refuses` and a context in which every aggregate keeps the invariant of its \
                 state and `{invariant}` is broken, its tables in braces, as in\n    \
                 {INVARIANT_EXAMPLE}\nVerus proves that this invariant refuses it, so an \
                 invariant that refuses nothing does not verify"
            )
        };
        let mut body = TokenStream::new();
        while !inside.is_empty() && !is_word(&inside, "refuses") {
            if inside.peek(Token![;]) {
                let semi: Token![;] = inside.parse()?;
                return Err(syn::Error::new(
                    semi.span,
                    form(&format!(
                        "`{invariant}` ends with `refuses {{ .. }}` after its formula, with no `;` \
                         between them"
                    )),
                ));
            }
            if is_word(&inside, "broken") {
                let broken: Ident = inside.parse()?;
                return Err(syn::Error::new(
                    broken.span(),
                    form(&format!(
                        "the context `{invariant}` refuses is written after `refuses`, with no \
                         name before its braces: `refuses {{ .. }}`"
                    )),
                ));
            }
            let tree: proc_macro2::TokenTree = inside.parse()?;
            body.extend([tree]);
        }
        if inside.is_empty() {
            return Err(syn::Error::new(
                invariant.span(),
                form(&format!(
                    "the invariant `{invariant}` gives no context it refuses"
                )),
            ));
        }
        trigger_at_the_binder(&body)?;
        let word: Ident = inside.parse()?;
        if inside.peek(Ident) && inside.peek2(syn::token::Brace) {
            let named: Ident = inside.parse()?;
            return Err(syn::Error::new(
                named.span(),
                form(&format!(
                    "write no name before the braces of the context `{invariant}` refuses, as a \
                     state's `refuses` has none: `refuses {{ .. }}`, not `refuses {named} {{ .. }}`"
                )),
            ));
        }
        if !inside.peek(syn::token::Brace) {
            return Err(crate::fields::here(
                &inside,
                form("write the tables of the context refused in braces after `refuses`"),
            ));
        }
        let at = Ident::new(&context.to_string(), word.span());
        let broken = ContextValue::read_unnamed(
            &inside,
            &place.at(
                format!("in the context `{invariant}` refuses, after `refuses`"),
                INVARIANT_EXAMPLE,
            ),
            at,
        )?;
        end_of_entry(&inside, begin, Ends::Comma)?;
        if is_word(&inside, "refuses") && !inside.peek2(Token![:]) {
            return Err(syn::Error::new(
                inside.span(),
                format!(
                    "the invariant `{invariant}` gives one context it refuses, and this is a \
                     second `refuses`: keep one, or write the second as an invariant of its own, \
                     with its name, its formula and the context it refuses, as in\n    \
                     {INVARIANT_EXAMPLE}"
                ),
            ));
        }
        invariants.push(Invariant {
            docs,
            name: invariant,
            formula: body,
            word,
            broken,
        });
    }
    Ok(invariants)
}

/// Refuses `#[trigger]` inside the formula of an invariant: a trigger is written at the binder,
/// `forall |id: OrderId| #![trigger parcels.has(id)] ..`, the one form, which the document leaves
/// out.
fn trigger_at_the_binder(body: &TokenStream) -> syn::Result<()> {
    let trees: Vec<proc_macro2::TokenTree> = body.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Punct(hash) if hash.as_char() == '#' => {
                if let Some(proc_macro2::TokenTree::Group(group)) = trees.get(at + 1)
                    && group.delimiter() == Delimiter::Bracket
                    && group
                        .stream()
                        .into_iter()
                        .next()
                        .is_some_and(|first| first.to_string() == "trigger")
                {
                    return Err(syn::Error::new(
                        hash.span(),
                        "a trigger of an invariant is written at its binder, the one form: \
                         `forall |id: OrderId| #![trigger parcels.has(id)] ..`; write the term \
                         marked here there, and delete `#[trigger]`",
                    ));
                }
            }
            proc_macro2::TokenTree::Group(group) => trigger_at_the_binder(&group.stream())?,
            proc_macro2::TokenTree::Ident(_)
            | proc_macro2::TokenTree::Punct(_)
            | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
    Ok(())
}

/// How a field of the entries is written in one block: with a body, or `<field>: none,`; a field
/// left out is not read.
#[derive(Clone)]
pub(crate) enum Said {
    Body(Ident),
    Nothing(Ident),
}

/// The formula of an invariant as the block reads it: in a `match` over what a table holds under
/// a key (`match orders.at(id) { .. }`) or over an aggregate alone (`match book { .. }`), each
/// state is written as in a fact, bare, with a binding where what it holds is read, and the block
/// writes its aggregate's path. A state written with a path there is refused with the bare form;
/// a helper formula by hand is Verus, and keeps the path.
pub(crate) fn invariant_read(body: &TokenStream, tables: &[Table]) -> syn::Result<TokenStream> {
    use proc_macro2::TokenTree;
    let trees: Vec<TokenTree> = body.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut at = 0;
    while at < trees.len() {
        if let TokenTree::Ident(word) = &trees[at]
            && word == "match"
        {
            // The scrutinee runs to the braces of the arms.
            let arms_at = trees[at + 1..]
                .iter()
                .position(|t| matches!(t, TokenTree::Group(g) if g.delimiter() == Delimiter::Brace))
                .map(|found| at + 1 + found);
            if let Some(arms_at) = arms_at {
                let scrutinee: Vec<TokenTree> = trees[at + 1..arms_at].to_vec();
                let aggregate = matched_aggregate(&scrutinee, tables);
                if let (Some(aggregate), TokenTree::Group(arms)) = (aggregate, &trees[arms_at]) {
                    out.push(trees[at].clone());
                    let scrutinee: TokenStream = scrutinee.into_iter().collect();
                    out.extend(invariant_read(&scrutinee, tables)?);
                    let written = bare_arms(&arms.stream(), aggregate, tables)?;
                    let mut group = proc_macro2::Group::new(Delimiter::Brace, written);
                    group.set_span(arms.span());
                    out.push(TokenTree::Group(group));
                    at = arms_at + 1;
                    continue;
                }
            }
        }
        match &trees[at] {
            TokenTree::Group(group) => {
                let mut inner = proc_macro2::Group::new(
                    group.delimiter(),
                    invariant_read(&group.stream(), tables)?,
                );
                inner.set_span(group.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other.clone()),
        }
        at += 1;
    }
    Ok(out.into_iter().collect())
}

/// The aggregate a `match` of an invariant reads, where its scrutinee is what a table holds under
/// a key, `orders.at(id)`, or an aggregate alone, `book`.
fn matched_aggregate<'a>(
    scrutinee: &[proc_macro2::TokenTree],
    tables: &'a [Table],
) -> Option<&'a Ident> {
    use proc_macro2::TokenTree;
    match scrutinee {
        [
            TokenTree::Ident(table),
            TokenTree::Punct(dot),
            TokenTree::Ident(at),
            TokenTree::Group(key),
        ] if dot.as_char() == '.' && at == "at" && key.delimiter() == Delimiter::Parenthesis => {
            tables
                .iter()
                .find(|t| t.name == *table && t.key.is_some())
                .map(|t| &t.aggregate)
        }
        [TokenTree::Ident(alone)] => tables
            .iter()
            .find(|t| t.name == *alone && t.key.is_none())
            .map(|t| &t.aggregate),
        _ => None,
    }
}

/// The arms of a `match` of an invariant over a state of `aggregate`, each state written bare,
/// with its path written in.
fn bare_arms(arms: &TokenStream, aggregate: &Ident, tables: &[Table]) -> syn::Result<TokenStream> {
    let read = |input: ParseStream<'_>| -> syn::Result<Vec<syn::Arm>> {
        let mut out = Vec::new();
        while !input.is_empty() {
            out.push(input.call(syn::Arm::parse)?);
        }
        Ok(out)
    };
    let arms = syn::parse::Parser::parse2(read, arms.clone())?;
    let mut written = Vec::new();
    for arm in arms {
        let pattern = arm.pat.to_token_stream();
        if let Some(path) = pattern.clone().into_iter().find_map(|tree| match tree {
            proc_macro2::TokenTree::Punct(p) if p.as_char() == ':' => Some(p),
            _ => None,
        }) {
            let bare: String =
                crate::document::text::code(&pattern).replace(&format!("{aggregate}::"), "");
            return Err(syn::Error::new(
                path.span(),
                format!(
                    "in a `match` over a state of `{aggregate}` in an invariant, a state is written \
                     as in a fact, bare, with a name where what it holds is read: `{bare} => ..`; \
                     the block writes `{aggregate}::`"
                ),
            ));
        }
        let states = crate::fact::states_of(pattern)?;
        let body = invariant_read(&arm.body.to_token_stream(), tables)?;
        let guard = arm
            .guard
            .as_ref()
            .map(|(word, condition)| quote! { #word #condition });
        shared_binding(
            &states,
            "Joined(held) | Rewarded(held) => held.card == card,",
        )?;
        read_or_unbound(&states, &body)?;
        let reads_binding = states
            .iter()
            .any(|p| p.bound().is_some_and(|bound| uses(&body, &bound)));
        if states.len() > 1 && reads_binding {
            for state in &states {
                let pattern = state.pattern_for(aggregate, &body);
                written.push(quote! { #pattern #guard => { #body } });
            }
            continue;
        }
        let patterns = states.iter().map(|p| {
            if states.len() > 1 {
                p.ignoring(aggregate)
            } else {
                p.pattern_for(aggregate, &body)
            }
        });
        written.push(quote! { #(#patterns)|* #guard => { #body } });
    }
    Ok(quote! { #(#written)* })
}

/// Reads the field `key`: its body, or `<key>: none,` when it holds nothing. Where `optional`, as
/// in a block of a context in parts, a field left out reads as nothing and is not `said`; a field
/// written is recorded in `said` with its key.
pub(crate) fn field<T>(
    block: &Block,
    input: ParseStream<'_>,
    key: &str,
    optional: bool,
    said: &mut Vec<Said>,
    body: impl FnOnce(ParseStream<'_>) -> syn::Result<Vec<T>>,
) -> syn::Result<Vec<T>> {
    if optional && !is_word(input, key) {
        return Ok(Vec::new());
    }
    let begin = input.cursor();
    let word_of = block.key(input, key)?;
    if input.peek(Token![:]) {
        let _colon: Token![:] = input.parse()?;
        word(
            input,
            "none",
            &format!("`{key}:` is followed by `none`, or `{key}` by a block"),
        )?;
        end_of_entry(input, begin, Ends::Comma)?;
        said.push(Said::Nothing(word_of));
        Ok(Vec::new())
    } else {
        said.push(Said::Body(word_of));
        body(input)
    }
}

/// The message for a path in `parts` that is not `crate::<module path>::<part name>`.
const PART_PATH: &str = "a part is named in `parts` by the path of the module that holds it, from \
                         the crate's root, and its name: `crate::<module path>::<part name>`, as \
                         in `parts: crate::application::context::applications, \
                         crate::loan::context::loans,`; a context written in this block alone \
                         writes no `parts`";

/// An example of `parts`, for the messages.
const PARTS_EXAMPLE: &str =
    "parts: crate::application::context::applications, crate::loan::context::loans,";

/// The parts `parts` names, after `parts:`: the path of each part.
fn parts_of(input: ParseStream<'_>) -> syn::Result<Vec<syn::Path>> {
    if is_word(input, "none") {
        let none: Ident = input.parse()?;
        return Err(syn::Error::new(
            none.span(),
            "`parts: none` protects nothing: a context written in this block alone writes no \
             `parts`, and a part that no `parts` names is refused; delete `parts: none,`",
        ));
    }
    let mut parts = Vec::new();
    loop {
        let path_begins = input.peek(Token![crate])
            || input.peek(Token![self])
            || input.peek(Token![super])
            || input.peek(Token![::])
            || input.peek(Ident);
        if !path_begins {
            return Err(crate::fields::here(input, PART_PATH));
        }
        let path = Place::new("bounded_context", "in `parts`", PARTS_EXAMPLE)
            .rust(input, syn::Path::parse_mod_style)?;
        let segments: Vec<&syn::PathSegment> = path.segments.iter().collect();
        let from_the_root = path.leading_colon.is_none()
            && segments.len() >= 2
            && segments[0].ident == "crate"
            && segments[1..]
                .iter()
                .all(|s| s.ident != "crate" && s.ident != "self" && s.ident != "super");
        if !from_the_root {
            return Err(syn::Error::new_spanned(
                &path,
                format!(
                    "`{}` is not the path of a part: {PART_PATH}",
                    quote! { #path }.to_string().replace(' ', "")
                ),
            ));
        }
        parts.push(path);
        if !input.peek(Token![,]) {
            break;
        }
        let _comma: Token![,] = input.parse()?;
        // Another path follows unless the next field does.
        let next_field = FIELDS.iter().any(|f| is_word(input, f.key));
        if next_field || !(input.peek(Token![crate]) || input.peek(Ident)) {
            break;
        }
    }
    Ok(parts)
}

/// The five fields a part may hold, which the block that declares the context holds too, and
/// how each is written in the block.
#[derive(Clone)]
pub(crate) struct Entries {
    pub(crate) commands: Vec<CommandDecl>,
    pub(crate) requests: Vec<Request>,
    pub(crate) waiting: Vec<Wait>,
    /// The rows of `waiting` of states that wait for nothing.
    pub(crate) idle: Vec<Idle>,
    pub(crate) policies: Vec<Policies>,
    pub(crate) invariants: Vec<Invariant>,
    pub(crate) said: Vec<Said>,
}

/// Reads the five fields of the entries of a block of the context `context`. `optional` in a
/// block of a context in parts, where a field is written only by the blocks that hold something
/// in it; `between` runs before each field, to refuse what a part may not hold.
fn entries_of(
    block: &Block,
    input: ParseStream<'_>,
    context: &Ident,
    optional: bool,
    between: &dyn Fn(ParseStream<'_>) -> syn::Result<()>,
) -> syn::Result<Entries> {
    let mut said = Vec::new();
    between(input)?;
    let commands = field(block, input, "commands", optional, &mut said, commands_of)?;
    between(input)?;
    let requests = field(block, input, "requests", optional, &mut said, requests_of)?;
    between(input)?;
    let (mut waiting, mut idle) = (Vec::new(), Vec::new());
    for row in field(block, input, "waiting", optional, &mut said, waiting_of)? {
        match row {
            WaitRow::Waits(wait) => waiting.push(wait),
            WaitRow::Nothing(row) => idle.push(row),
        }
    }
    between(input)?;
    let policies = field(block, input, "policies", optional, &mut said, policies_of)?;
    between(input)?;
    let invariants = field(block, input, "invariants", optional, &mut said, |input| {
        invariants_of(input, context)
    })?;
    no_old_field(input)?;
    between(input)?;
    Ok(Entries {
        commands,
        requests,
        waiting,
        idle,
        policies,
        invariants,
        said,
    })
}

/// Refuses a fact that reads a table as an invariant does, `members.at(command.member)` or
/// `members.has(..)`, up to the `,` that ends it, with the two ways a fact reads one.
fn read_as_an_invariant(input: ParseStream<'_>) -> syn::Result<()> {
    fn found(trees: &[proc_macro2::TokenTree]) -> Option<proc_macro2::Span> {
        use proc_macro2::TokenTree;
        for (at, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Punct(dot) if dot.as_char() == '.' => {
                    if let (Some(TokenTree::Ident(read)), Some(TokenTree::Group(args))) =
                        (trees.get(at + 1), trees.get(at + 2))
                        && (read == "at" || read == "has")
                        && args.delimiter() == Delimiter::Parenthesis
                    {
                        return Some(read.span());
                    }
                }
                TokenTree::Group(group) => {
                    let inner: Vec<TokenTree> = group.stream().into_iter().collect();
                    if let Some(span) = found(&inner) {
                        return Some(span);
                    }
                }
                TokenTree::Punct(_) | TokenTree::Ident(_) | TokenTree::Literal(_) => {}
            }
        }
        None
    }
    let ahead = input.fork();
    let mut trees = Vec::new();
    while !ahead.is_empty() && !ahead.peek(Token![,]) {
        trees.push(ahead.parse::<proc_macro2::TokenTree>()?);
    }
    match found(&trees) {
        Some(span) => Err(syn::Error::new(
            span,
            format!(
                "a fact does not read a table with `has` and `at`, as an invariant does: {}",
                crate::fact::FORMS
            ),
        )),
        None => Ok(()),
    }
}

/// Refuses the fields `broken`, `proofs` and `examples` where `invariants` ends: the context an
/// invariant refuses is written beside it, and how a command is proved and which scenario shows
/// it, in its row of `commands`.
fn no_old_field(input: ParseStream<'_>) -> syn::Result<()> {
    if is_word(input, "broken") {
        return Err(crate::fields::here(
            input,
            format!(
                "`bounded_context!` has no field `broken`: each invariant gives the context it \
                 refuses after its formula, as in\n    invariants {{\n        \
                 {INVARIANT_EXAMPLE}\n    }}\na context with `invariants: none` writes none"
            ),
        ));
    }
    if is_word(input, "proofs") || is_word(input, "examples") {
        return Err(crate::fields::here(
            input,
            format!(
                "`bounded_context!` has no field `proofs` or `examples`: everything said of a \
                 command stands in its row of `commands`, the lemma written by hand that proves \
                 it after `proved by`, where the block does not prove its one step, and the \
                 scenario that shows it after `shown by`:\n    {COMMANDS_FORMS}"
            ),
        ));
    }
    Ok(())
}

/// The block that declares a context: its name, its tables, the parts it is also written in, and
/// its fields.
pub(crate) struct Declaring {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) tables: Vec<Table>,
    /// The path of each part, in the order its entries are read.
    pub(crate) parts: Vec<syn::Path>,
    pub(crate) actors: Vec<ActorDecl>,
    pub(crate) entries: Entries,
    pub(crate) open: Option<crate::open::Opened>,
}

impl Parse for Declaring {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let docs = docs(input)?;
        let name = Place::new(
            "bounded_context",
            "in the head of the block",
            "Shop { orders: Order by OrderId, parcels: Parcel by OrderId, }",
        )
        .name(
            input,
            "the name of the bounded context, or `part <name> of <Context>;` for a part",
        )?;
        let block = Block {
            macro_name: "bounded_context",
            name: name.to_string(),
            fields: FIELDS,
        };
        let tables = tables_of(input, &name)?;

        let parts = parts_field(input)?;

        block.key(input, "actors")?;
        let actors = actors_of(input)?;

        identifiers_not_written(input)?;

        let entries = entries_of(&block, input, &name, !parts.is_empty(), &|_| Ok(()))?;
        let open = crate::open::read(input, &name)?;
        block.end(input)?;

        Ok(Declaring {
            docs,
            name,
            tables,
            parts,
            actors,
            entries,
            open,
        })
    }
}

/// `parts:` and the path of each part, written only by a context that has parts; none where it
/// is not written.
fn parts_field(input: ParseStream<'_>) -> syn::Result<Vec<syn::Path>> {
    if !is_word(input, "parts") {
        return Ok(Vec::new());
    }
    let _parts: Ident = input.parse()?;
    let _colon: Token![:] = Place::new("bounded_context", "in `parts`", PARTS_EXAMPLE)
        .token(input, &format!("`:` after `parts`, then {PARTS_DECIDES}"))?;
    parts_of(input)
}

/// A part of a context, written in another file of the crate: `part applications of Lender;`,
/// then those of the five fields of `PART_FIELDS` it holds something in.
#[derive(Clone)]
pub(crate) struct Part {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// The context it is part of.
    pub(crate) of: Ident,
    pub(crate) entries: Entries,
}

/// Whether the block is a part: `part <name> of ..`, after its doc comments.
fn is_part(input: ParseStream<'_>) -> bool {
    let fork = input.fork();
    if fork.call(Attribute::parse_outer).is_err() || !is_word(&fork, "part") {
        return false;
    }
    let _part: syn::Result<Ident> = fork.parse();
    fork.peek(Ident)
}

/// The head of a part, `/// .. part applications of Lender;`: its doc comments, its name and the
/// context it is part of.
fn part_head(input: ParseStream<'_>) -> syn::Result<(Vec<Attribute>, Ident, Ident)> {
    let docs = docs(input)?;
    word(
        input,
        "part",
        "a part begins `part <name> of <Context>;`, as in `part applications of Lender;`",
    )?;
    let name = Place::new(
        "bounded_context",
        "in the head of a part",
        "part applications of Lender;",
    )
    .name(input, "the name of the part after `part`")?;
    word(
        input,
        "of",
        &format!("a part names the context it is part of: `part {name} of Lender;`"),
    )?;
    let of: Ident = input.parse().map_err(|error| {
        syn::Error::new(
            error.span(),
            format!("a part names the context it is part of: `part {name} of Lender;`"),
        )
    })?;
    tables_not_here(input, &name, &of)?;
    if !input.peek(Token![;]) {
        return Err(crate::fields::here(
            input,
            format!("write `;` after the head of a part: `part {name} of {of};`"),
        ));
    }
    let _semi: Token![;] = input.parse()?;
    Ok((docs, name, of))
}

/// What a part holds, for the messages.
const PART_HOLDS: &str = "`commands`, `requests`, `waiting`, `policies` and `invariants`, in this \
                          order, each only where it holds something";

/// Refuses tables in a part: they are written once, in the block that declares the context.
fn tables_not_here(input: ParseStream<'_>, name: &Ident, of: &Ident) -> syn::Result<()> {
    if input.peek(syn::token::Brace) {
        return Err(crate::fields::here(
            input,
            format!(
                "the part `{name}` has no tables: the tables of `{of}` are written once, in the \
                 block that declares it. A part holds {PART_HOLDS}, for example:\n    \
                 {PART_EXAMPLE}"
            ),
        ));
    }
    Ok(())
}

/// Refuses, in a part, a field only the block that declares the context holds, and a field
/// written `<field>: none`.
fn declared_once(input: ParseStream<'_>, name: &Ident, of: &Ident) -> syn::Result<()> {
    tables_not_here(input, name, of)?;
    for key in DECLARED_ONCE {
        if is_word(input, key) {
            return Err(crate::fields::here(
                input,
                format!(
                    "`{key}` is written once, in the block that declares `{of}`, and not in a \
                     part: the part `{name}` holds {PART_HOLDS}, for example:\n    \
                     {PART_EXAMPLE}"
                ),
            ));
        }
    }
    for field in PART_FIELDS {
        let key = field.key;
        if is_word(input, key) && input.peek2(Token![:]) {
            return Err(crate::fields::here(
                input,
                format!(
                    "`{key}: none` in the part `{name}` says nothing: a part writes only the \
                     fields it holds something in; delete it. Where no block of `{of}` holds \
                     anything in `{key}`, the block that declares `{of}` says so once, `{key}: \
                     none,`"
                ),
            ));
        }
    }
    Ok(())
}

impl Parse for Part {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let (docs, name, of) = part_head(input)?;
        let block = Block {
            macro_name: "bounded_context",
            name: format!("part {name} of {of}"),
            fields: PART_FIELDS,
        };
        let entries = entries_of(&block, input, &of, true, &|input| {
            declared_once(input, &name, &of)
        })?;
        block.end(input)?;
        Ok(Part {
            docs,
            name,
            of,
            entries,
        })
    }
}

/// What reaches `bounded_context!`: the block that declares a context, a part of one, or the
/// context gathered from both, which only the blocks write: the paths of the parts still to
/// visit, then the declaring block and each part visited, each in braces.
pub(crate) enum Written {
    Declaring(Box<Declaring>),
    Part(Box<Part>),
    /// A tie, as its author writes it (`crate::tie`).
    Tie(Box<crate::tie::Tie>),
    /// Several contexts joined into one (`crate::joins`).
    Joins(Box<crate::joins::Joins>),
    /// The contexts a tie or a `joins` names, gathered by the macro of each (`@shown`): the tie or
    /// the `joins` first, then each block, in the order named.
    Shown(Vec<proc_macro2::Group>),
    Gathered {
        left: Vec<syn::Path>,
        blocks: Vec<proc_macro2::Group>,
    },
}

/// What `@gathered` is, for a message about it.
const GATHERED: &str = "`@gathered [..] { .. }` is the form the blocks write to carry the parts \
                        of a context to the block that declares it, and no author writes it: \
                        write the block that declares the context, with its parts in `parts`, \
                        and each part in its own block";

/// What `@shown` is, for a message about it.
pub(crate) const SHOWN: &str = "`@shown [..] { .. }` is the form the blocks write to carry the \
                                contexts a tie or a `joins` names to it, and no author writes it: \
                                write the tie, `tie of <Context> to <Context>;`, or the `joins`";

impl Parse for Written {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        if input.peek(Token![@]) && input.peek2(Ident) && {
            let fork = input.fork();
            let _at: Token![@] = fork.parse()?;
            is_word(&fork, "shown")
        } {
            let _at: Token![@] = input.parse()?;
            let _shown: Ident = input.parse()?;
            let paths;
            syn::bracketed!(paths in input);
            if !paths.is_empty() {
                return Err(crate::fields::here(&paths, SHOWN));
            }
            let mut blocks = Vec::new();
            while !input.is_empty() {
                if !input.peek(syn::token::Brace) {
                    return Err(crate::fields::here(input, SHOWN));
                }
                blocks.push(input.parse::<proc_macro2::Group>()?);
            }
            if blocks.len() < 2 {
                return Err(crate::fields::here(input, SHOWN));
            }
            return Ok(Written::Shown(blocks));
        }
        if crate::tie::is_tie(input) {
            return Ok(Written::Tie(Box::new(input.parse()?)));
        }
        if crate::joins::is_joins(input) {
            return Ok(Written::Joins(Box::new(input.parse()?)));
        }
        if input.peek(Token![@]) {
            let _at: Token![@] = input.parse()?;
            word(input, "gathered", GATHERED)?;
            let paths;
            syn::bracketed!(paths in input);
            let left = syn::punctuated::Punctuated::<syn::Path, Token![,]>::parse_terminated_with(
                &paths,
                syn::Path::parse_mod_style,
            )?
            .into_iter()
            .collect();
            let mut blocks = Vec::new();
            while !input.is_empty() {
                if !input.peek(syn::token::Brace) {
                    return Err(crate::fields::here(input, GATHERED));
                }
                blocks.push(input.parse::<proc_macro2::Group>()?);
            }
            if blocks.is_empty() {
                return Err(crate::fields::here(input, GATHERED));
            }
            Ok(Written::Gathered { left, blocks })
        } else if is_part(input) {
            Ok(Written::Part(Box::new(input.parse()?)))
        } else {
            Ok(Written::Declaring(Box::new(input.parse()?)))
        }
    }
}

/// Every token with the hygiene of the call that expands it, each kept at its place: the tokens
/// of a part come out of the body of a `macro_rules!`, and the call that gathers them stands
/// inside one, so without this the author's names from different places and the names the block
/// writes would not see each other's local names. A name then resolves as in a block written in
/// one place, and an error still points at the author's line in the author's file.
pub(crate) fn at_call_site(tokens: TokenStream) -> TokenStream {
    tokens
        .into_iter()
        .map(|tree| match tree {
            proc_macro2::TokenTree::Group(group) => {
                let mut respanned =
                    proc_macro2::Group::new(group.delimiter(), at_call_site(group.stream()));
                respanned.set_span(group.span().resolved_at(Span::call_site()));
                proc_macro2::TokenTree::Group(respanned)
            }
            mut other => {
                other.set_span(other.span().resolved_at(Span::call_site()));
                other
            }
        })
        .collect()
}

/// The name of a part: the last segment of its path in `parts`.
fn part_named(path: &syn::Path) -> &Ident {
    match path.segments.last() {
        Some(segment) => &segment.ident,
        None => unreachable!("`parts_of` reads a path of two segments or more"),
    }
}

/// The name of the macro a part becomes, made of the part's name and its context's, at the span
/// of the part's name: `__part_applications_of_lender`.
pub(crate) fn macro_of(part: &Ident, context: &Ident) -> Ident {
    use syn::ext::IdentExt;
    Ident::new(
        &format!("__part_{}_of_{}", part.unraw(), snake(&context.unraw())),
        part.span(),
    )
}

/// The path of the macro a path in `parts` names: its last segment made the name of the macro,
/// at the span of the author's last segment, so that "cannot find macro" points at it.
fn macro_path(path: &syn::Path, context: &Ident) -> syn::Path {
    let mut path = path.clone();
    if let Some(last) = path.segments.last_mut() {
        last.ident = macro_of(&last.ident, context);
    }
    path
}

/// The parts a context is gathered from, at most. Each part is one expansion of rustc inside the
/// one before it (its `macro_rules!` calls the next part's), and rustc stops a chain of
/// expansions 128 deep, where the context's own macros take a few more: measured on 27 November,
/// a context of 127 parts was gathered and one of 128 met the limit.
pub(crate) const MOST_PARTS: usize = 120;

/// A context of more parts than `MOST_PARTS` refused at the first part past the limit in
/// `parts`, with what to write instead, before rustc meets its limit inside the parts' macros.
fn most_parts(declaring: &Declaring) -> syn::Result<()> {
    let Some(past) = declaring.parts.get(MOST_PARTS) else {
        return Ok(());
    };
    Err(syn::Error::new_spanned(
        past,
        format!(
            "`{name}` names {count} parts, and a context is gathered from at most {MOST_PARTS}: \
             rustc gathers each part one expansion inside the one before it, and stops 128 deep. \
             Write fewer parts: a part holds the rows of as many commands and aggregates as you \
             put in it, so join the parts of the aggregates of one file or module into one, as \
             `part loans of Lender;` holds every row of the lender's loans",
            name = declaring.name,
            count = declaring.parts.len(),
        ),
    ))
}

/// The call of the next part's macro, with the paths still to visit and the blocks gathered.
fn visit(paths: &[syn::Path], gathered: TokenStream) -> TokenStream {
    match paths.split_first() {
        Some((next, rest)) => quote! { #next! { @gathered [#(#rest),*] #gathered } },
        None => unreachable!("a context with parts names one at least"),
    }
}

/// The whole context: the declaring block's entries, then each part's in the order of `parts`.
/// Each part must be of this context and the one its path in `parts` names, in its place.
pub(crate) fn whole(declaring: Declaring, parts: Vec<Part>) -> syn::Result<BoundedContext> {
    let context = &declaring.name;
    for (at, part) in parts.iter().enumerate() {
        let name = &part.name;
        if part.of != *context {
            return Err(syn::Error::new(
                part.of.span(),
                format!(
                    "the part `{name}` is `of {}`, and it is gathered into `{context}`: a part is \
                     read with the context it names; write `part {name} of {context};`, or name \
                     it in `parts` of `{}`",
                    part.of, part.of
                ),
            ));
        }
        match declaring.parts.get(at) {
            Some(path) if part_named(path) == name => {}
            Some(path) => {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "the part gathered here is `{name}`, and `parts` of `{context}` names \
                         `{}` in its place: the parts are read in the order of `parts`",
                        part_named(path)
                    ),
                ));
            }
            None => {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "the part `{name}` is gathered into `{context}`, and `parts` of \
                         `{context}` does not name it: add its path to `parts`, as in \
                         `parts: crate::loan::context::{name},`"
                    ),
                ));
            }
        }
    }
    if let Some(path) = declaring.parts.get(parts.len()) {
        let name = part_named(path);
        return Err(syn::Error::new(
            name.span(),
            format!(
                "`parts` of `{context}` names the part `{name}`, and it is not gathered here: \
                 write it in the module the path names, for example:\n    {}",
                PART_EXAMPLE
                    .replace("part orders of Shop", &format!("part {name} of {context}"))
                    .replace("What the shop does with an order.", "What the part holds.")
            ),
        ));
    }
    if !declaring.parts.is_empty() {
        fields_said_once(&declaring, &parts)?;
    }
    let Declaring {
        docs,
        name,
        tables,
        parts: _,
        actors,
        entries,
        open,
    } = declaring;
    let Entries {
        mut commands,
        mut requests,
        mut waiting,
        mut idle,
        mut policies,
        mut invariants,
        said: _,
    } = entries;
    for part in parts {
        commands.extend(part.entries.commands);
        requests.extend(part.entries.requests);
        waiting.extend(part.entries.waiting);
        idle.extend(part.entries.idle);
        policies.extend(part.entries.policies);
        invariants.extend(part.entries.invariants);
    }
    // The key of a command is the key of its table, which the table says once.
    for routed in &mut commands {
        routed.key_type = tables
            .iter()
            .find(|t| t.name == routed.table)
            .and_then(|t| t.key.clone());
    }
    Ok(BoundedContext {
        docs,
        name,
        tables,
        actors,
        commands,
        requests,
        waiting,
        idle,
        policies,
        invariants,
        open,
        text: TokenStream::new(),
    })
}

/// Refuses, in a context in parts, a field of the entries that no block writes, and `<field>:
/// none` in the declaring block where a part holds something in the field: of the five fields,
/// one that no block holds anything in is written `<field>: none` once, in the declaring block, so
/// that "nothing waits" is still a statement someone wrote.
fn fields_said_once(declaring: &Declaring, parts: &[Part]) -> syn::Result<()> {
    let context = &declaring.name;
    let key_of = |said: &Said| match said {
        Said::Body(key) | Said::Nothing(key) => key.to_string(),
    };
    for field in PART_FIELDS {
        let key = field.key;
        let nothing = declaring.entries.said.iter().find_map(|said| match said {
            Said::Nothing(word) if *word == key => Some(word),
            Said::Body(_) | Said::Nothing(_) => None,
        });
        let in_declaring = declaring
            .entries
            .said
            .iter()
            .any(|said| matches!(said, Said::Body(word) if *word == key));
        let holder = parts
            .iter()
            .find(|part| part.entries.said.iter().any(|said| key_of(said) == key));
        match (nothing, in_declaring || holder.is_some()) {
            (Some(word), true) => {
                let who = holder.map_or_else(
                    || "this block".to_string(),
                    |part| format!("the part `{}`", part.name),
                );
                return Err(syn::Error::new(
                    word.span(),
                    format!(
                        "`{key}: none` says that no block of `{context}` holds anything in \
                         `{key}`, and {who} does: delete `{key}: none,`"
                    ),
                ));
            }
            (None, false) => {
                return Err(syn::Error::new(
                    context.span(),
                    format!(
                        "no block of `{context}` writes `{key}`, which holds {}: a part writes \
                         only the fields it holds something in, and where no block holds \
                         anything in a field, the block that declares the context says so once; \
                         write `{key}: none,` here, in its place among `commands`, `requests`, \
                         `waiting`, `policies` and `invariants`",
                        field.decides
                    ),
                ));
            }
            (Some(_), false) | (None, true) => {}
        }
    }
    Ok(())
}

/// The whole context from the gathered blocks, each token given the hygiene of this call.
fn gather(blocks: Vec<proc_macro2::Group>) -> syn::Result<BoundedContext> {
    let mut blocks = blocks.into_iter();
    let Some(first) = blocks.next() else {
        return Err(syn::Error::new(Span::call_site(), GATHERED));
    };
    let declaring: Declaring = syn::parse2(at_call_site(first.stream()))?;
    let tables: Vec<Ident> = declaring.tables.iter().map(|t| t.name.clone()).collect();
    crate::fields::typed_closures(&first.stream(), &tables)?;
    let parts = blocks
        .map(|part| {
            crate::fields::typed_closures(&part.stream(), &tables)?;
            syn::parse2::<Part>(at_call_site(part.stream()))
        })
        .collect::<syn::Result<Vec<Part>>>()?;
    whole(declaring, parts)
}

impl Parse for BoundedContext {
    /// A whole context: a declaring block with `parts: none`, or the context gathered from its
    /// parts with no path left to visit.
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        match input.parse::<Written>()? {
            Written::Declaring(declaring) => whole(*declaring, Vec::new()),
            Written::Part(part) => Err(syn::Error::new(
                part.name.span(),
                format!(
                    "`part {} of {}` is a part of `{}`, not the whole context: it is read \
                     gathered with the block that declares `{}`",
                    part.name, part.of, part.of, part.of
                ),
            )),
            Written::Tie(tie) => Err(syn::Error::new(
                tie.word.span(),
                "a tie is no bounded context of its own: it ties the contexts it names",
            )),
            Written::Shown(blocks) => Err(syn::Error::new(blocks[0].span(), SHOWN)),
            Written::Joins(joins) => Err(syn::Error::new(
                joins.word.span(),
                "a `joins` is written in a crate of its own, and read where it stands",
            )),
            Written::Gathered { left, blocks } => match left.first() {
                Some(next) => Err(syn::Error::new_spanned(
                    next,
                    "this context is not gathered yet: a part is still to visit",
                )),
                None => gather(blocks),
            },
        }
    }
}

impl Part {
    /// Refuses the part, or a request, thing waited for or invariant of it, without a
    /// doc comment.
    pub fn documented(&self) -> syn::Result<()> {
        // The document does not show a part, which it reads joined with its context; the reader
        // of the block needs to know what the part holds.
        if crate::fields::doc_text(&self.docs).is_none() {
            return Err(syn::Error::new(
                self.name.span(),
                format!(
                    "`bounded_context!`: the part `{}` has no doc comment. A reader who opens this \
                     file needs a true sentence about what the part of `{}` holds: write it above \
                     the part, as the lender does:\n    /// What the lender does with a loan.\n    \
                     part loans of Lender;\nNothing is by default: a doc comment is written for \
                     the bounded context and for each of its parts",
                    self.name, self.of
                ),
            ));
        }
        entries_documented(
            &self.entries.requests,
            &self.entries.waiting,
            &self.entries.invariants,
        )
    }
}

/// What a `bounded_context!` block becomes: a part, the `macro_rules!` that carries its tokens to
/// the block that declares its context; a declaring block with parts, the call of its first
/// part's macro; the gathered context with a part left to visit, the call of that part's macro;
/// and the whole context, what it stands for.
pub fn expand_written(input: TokenStream) -> syn::Result<TokenStream> {
    match syn::parse2::<Written>(input.clone())? {
        Written::Declaring(declaring) if declaring.parts.is_empty() => {
            let tables: Vec<Ident> = declaring.tables.iter().map(|t| t.name.clone()).collect();
            crate::fields::typed_closures(&input, &tables)?;
            let mut context = whole(*declaring, Vec::new())?;
            context.text = input;
            expand(context)
        }
        Written::Declaring(declaring) => {
            once(declaring.parts.iter().map(part_named), "`parts`")?;
            most_parts(&declaring)?;
            let calls: Vec<syn::Path> = declaring
                .parts
                .iter()
                .map(|path| macro_path(path, &declaring.name))
                .collect();
            Ok(visit(&calls, quote! { { #input } }))
        }
        Written::Part(part) => {
            part.documented()?;
            let carrier = macro_of(&part.name, &part.of);
            // With a part left to visit, the macro calls the next part's macro itself, and with
            // none, the block: each part is one expansion deeper, not two, since rustc stops a
            // chain of expansions 128 deep (`MOST_PARTS`).
            Ok(quote! {
                #[doc(hidden)]
                macro_rules! #carrier {
                    (@gathered [$next:path $(, $rest:path)*] $($gathered:tt)*) => {
                        $next! { @gathered [$($rest),*] $($gathered)* { #input } }
                    };
                    ($($gathered:tt)*) => {
                        ::trustbelt_macros::bounded_context! { $($gathered)* { #input } }
                    };
                }
                #[doc(hidden)]
                pub(crate) use #carrier;
            })
        }
        Written::Gathered { left, blocks } if left.is_empty() => {
            let text = quote! { @gathered [] #(#blocks)* };
            let mut context = gather(blocks)?;
            context.text = text;
            expand(context)
        }
        Written::Gathered { left, blocks } => Ok(visit(&left, quote! { #(#blocks)* })),
        Written::Tie(tie) => Ok(crate::tie::expand_written(&tie)),
        Written::Joins(joins) => crate::joins::expand_written(&joins),
        Written::Shown(blocks) => {
            let mut blocks = blocks.into_iter();
            let first = blocks.next().expect("`@shown` holds two blocks or more");
            let shown = blocks
                .map(|group| crate::tie::shown(&group))
                .collect::<syn::Result<Vec<_>>>()?;
            // Every token with the hygiene of this call, as a part's are: they come out of the
            // bodies of the macros that carried them.
            let first = at_call_site(first.stream());
            let is_tie = syn::parse::Parser::parse2(
                |input: ParseStream<'_>| -> syn::Result<bool> {
                    let found = crate::tie::is_tie(input);
                    let _rest: TokenStream = input.parse()?;
                    Ok(found)
                },
                first.clone(),
            )?;
            if is_tie {
                let tie: crate::tie::Tie = syn::parse2(first)?;
                crate::tie::expand_shown(tie, shown)
            } else {
                let joins: crate::joins::Joins = syn::parse2(first)?;
                crate::joins::expand_shown(joins, shown)
            }
        }
    }
}

/// What a block is, read from its head alone: a declaring block with the parts it names, a part
/// with its context, or the gathered form.
pub fn head(input: TokenStream) -> syn::Result<crate::ContextBlock> {
    let read = |input: ParseStream<'_>| -> syn::Result<crate::ContextBlock> {
        if input.peek(Token![@]) {
            let _rest: TokenStream = input.parse()?;
            return Ok(crate::ContextBlock::Gathered);
        }
        if is_part(input) {
            let (_, name, of) = part_head(input)?;
            let _rest: TokenStream = input.parse()?;
            return Ok(crate::ContextBlock::Part { name, of });
        }
        if crate::tie::is_tie(input) {
            let (_, _, left, to) = crate::tie::head(input)?;
            let _rest: TokenStream = input.parse()?;
            return Ok(crate::ContextBlock::Tie { left, to });
        }
        if crate::joins::is_joins(input) {
            let joins: crate::joins::Joins = input.parse()?;
            let rows = joins
                .rows
                .into_iter()
                .map(|row| {
                    let tie = match row.tied {
                        crate::joins::Tied::By(tie) => Some(tie),
                        crate::joins::Tied::Untied(_) | crate::joins::Tied::Last => None,
                    };
                    (row.context, tie)
                })
                .collect();
            return Ok(crate::ContextBlock::Joins {
                name: joins.name,
                rows,
            });
        }
        let _docs = docs(input)?;
        let name: Ident = input.parse()?;
        let _tables = tables_of(input, &name)?;
        let parts = parts_field(input)?
            .into_iter()
            .map(|path| {
                let mut segments: Vec<Ident> =
                    path.segments.into_iter().map(|s| s.ident).skip(1).collect();
                let name = segments.pop();
                (segments, name)
            })
            .filter_map(|(module, name)| {
                Some(crate::PartPath {
                    module,
                    name: name?,
                })
            })
            .collect();
        let _rest: TokenStream = input.parse()?;
        Ok(crate::ContextBlock::Declaring { name, parts })
    };
    syn::parse::Parser::parse2(read, input)
}

/// The gathered form of a context with no part left to visit: the declaring block, then each
/// part, in the order of `parts`.
pub fn gathered(declaring: &TokenStream, parts: &[TokenStream]) -> TokenStream {
    quote! { @gathered [] { #declaring } #({ #parts })* }
}

/// What the named invariants become: the enum that names them, the type of an invariant, and the
/// bodies of the functions and proofs of the frame's `Sound` that speak of them.
struct NamedInvariants {
    declared: TokenStream,
    of_type: TokenStream,
    keeps: TokenStream,
    refused: TokenStream,
    sound_proof: TokenStream,
    refused_proof: TokenStream,
    /// That the initial context keeps each invariant, asserted at the invariant's name.
    initial_proof: TokenStream,
}

/// A name written in Rust's way for a type: `paid_orders_are_packed` is `PaidOrdersArePacked`, at
/// the place of the name.
pub(crate) fn camel(name: &Ident) -> Ident {
    let mut out = String::new();
    let mut upper = true;
    for c in name.to_string().chars() {
        if c == '_' {
            upper = true;
        } else if upper {
            out.extend(c.to_uppercase());
            upper = false;
        } else {
            out.push(c);
        }
    }
    Ident::new(&out, name.span())
}

/// A name written in Rust's way for a function: `AcceptOffer` is `accept_offer`.
/// The commands of a context whose proofs one piece holds, about: what `bounded_context!` writes
/// in `<context>_context_<n>` (`crate::apart`). Measured on 27 November with the scale test's
/// contexts: fewer commands a piece made each piece's module the longest, more pieces cost each
/// the memory and the set-up a module of Verus takes, which grow with the crate.
pub(crate) const COMMANDS_A_PIECE: usize = 10;

/// How many pieces a context of `commands` commands writes its proofs in: one up to
/// `COMMANDS_A_PIECE` commands and a half, then one more for each `COMMANDS_A_PIECE`.
pub(crate) fn pieces_of(commands: usize) -> usize {
    if commands <= COMMANDS_A_PIECE + COMMANDS_A_PIECE / 2 {
        1
    } else {
        commands.div_ceil(COMMANDS_A_PIECE)
    }
}

/// `items` shared out among `pieces`, in order: the item at `at` of `n` to the piece
/// `at * pieces / n`, so that each piece takes its share of every kind.
fn share(items: Vec<TokenStream>, pieces: usize) -> Vec<Vec<TokenStream>> {
    let count = items.len();
    let mut shared: Vec<Vec<TokenStream>> = vec![Vec::new(); pieces];
    for (at, item) in items.into_iter().enumerate() {
        shared[at * pieces / count.max(1)].push(item);
    }
    shared
}

pub(crate) fn snake(name: &Ident) -> String {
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

/// What the rows of `policies` of a command's events issue at once, each row in the words of a
/// message: `` `RecordPayment::Paid` issues `now Pack(..)` ``; the attempts too where `attempts`.
pub(crate) fn issued_at_once(
    context: &BoundedContext,
    command_name: &Ident,
    attempts: bool,
) -> Vec<String> {
    let mut at_once = Vec::new();
    for group in &context.policies {
        for (command, event, _, thens) in &group.rows {
            if command != command_name {
                continue;
            }
            let issued: Vec<String> = thens
                .iter()
                .filter_map(|then| {
                    let issued = match then.inner() {
                        Then::Now(issued, ..) => format!("now {issued}(..)"),
                        Then::Attempt(issued, ..) if attempts => format!("attempt {issued}(..)"),
                        Then::Attempt(..) | Then::Outside(..) | Then::Later(..) | Then::Each(_) => {
                            return None;
                        }
                    };
                    Some(match then {
                        Then::Each(each) => format!("`each {}, |..| {issued}`", each.list),
                        _ => format!("`{issued}`"),
                    })
                })
                .collect();
            if !issued.is_empty() {
                at_once.push(format!(
                    "`{command}::{event}` issues {}",
                    crate::document::text::listed(&issued, "and")
                ));
            }
        }
    }
    at_once
}

/// The lemma the block writes for an external command that names no lemma written by hand (no
/// `proved by`), none of whose events issues anything at once: that carrying it out keeps the
/// invariants, from what the frame's lemma of its step gives and what Verus finds alone. It
/// asserts each named invariant of the context after the step on its own, at the command's name in
/// its row, so that an invariant Verus does not find kept is named there. A command a row of whose
/// events issues a command at once (`now`, `attempt`) is refused at its name: its chain needs a
/// lemma by hand. The lemma's name, and the lemma, a function of the context.
fn one_step(
    context: &BoundedContext,
    routed: &CommandDecl,
    table: &Table,
) -> syn::Result<(Ident, TokenStream)> {
    let name = &context.name;
    let command_name = &routed.name;
    let at = command_name.span();
    let at_once = issued_at_once(context, command_name, true);
    let suggested = format!("lemma_{}_keeps_the_invariants", snake(command_name));
    if !at_once.is_empty() {
        return Err(syn::Error::new(
            at,
            format!(
                "`{command_name}` names no lemma that proves it keeps the invariants, and the \
                 block proves only a command whose events issue nothing at once (`outside`, \
                 `later` or `nothing`): in `policies`, {} at once. A command that leads to more at \
                 once is proved by a lemma written by hand that walks its chain: write it inside \
                 `verus! {{ .. }}` beside the blocks, as the shop's \
                 `lemma_recording_a_payment_keeps_the_invariants` does, and name it in the row of \
                 `{command_name}`, before `shown by`: `, proved by {suggested}`",
                at_once.join("; ")
            ),
        ));
    }
    let lemma = Ident::new(&format!("lemma_{}_in_one_step", snake(command_name)), at);
    let (the_id, the_command, the_routed, the_after, the_done) = (
        crate::fields::own_at("id", at),
        crate::fields::own_at("command", at),
        crate::fields::own_at("routed", at),
        crate::fields::own_at("after", at),
        crate::fields::own_at("done", at),
    );
    let implies = crate::formula::implies();
    let table_name = &table.name;
    let (parameters, sent, of_step) = match &table.key {
        Some(key) => {
            let of_step = if routed.creates {
                quote_spanned! {at=> ::trustbelt_domain::context::lemma_created_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command); }
            } else {
                quote_spanned! {at=> ::trustbelt_domain::context::lemma_handled_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command); }
            };
            (
                quote_spanned! {at=> #the_id: #key, #the_command: #command_name },
                quote_spanned! {at=> External::#command_name(#the_id, #the_command) },
                of_step,
            )
        }
        None => (
            quote_spanned! {at=> #the_command: #command_name },
            quote_spanned! {at=> External::#command_name(#the_command) },
            quote_spanned! {at=> ::trustbelt_domain::context::lemma_handled_alone::<#command_name, DomainEvent>(self.#table_name, #the_command); },
        ),
    };
    // Each invariant, kept by the context the step leaves, asserted on its own.
    let kept: Vec<TokenStream> = context
        .invariants
        .iter()
        .map(|invariant| {
            let function = &invariant.name;
            crate::told::assert(
                at,
                &format!(
                    "the invariant `{function}` is not kept by `{command_name}` without a proof: \
                     the block proves the command's one step with what Verus finds alone, and \
                     Verus does not find that the context the step leaves keeps `{function}`. \
                     Where the step can break it, the command's arrows or its decision are wrong \
                     (a scenario of the command then fails too), or it lacks a fact; where it \
                     cannot, Verus needs an argument: write a lemma by hand that gives it, and \
                     name it in the row of `{command_name}`, before `shown by`: `, proved by \
                     {suggested}`"
                ),
                &quote_spanned! {at=>
                    <#name as ::trustbelt_domain::context::BoundedContext>::step(self, #the_routed) is Ok #implies #function(#the_after)
                },
            )
        })
        .collect();
    let doc = format!(
        " Carrying `{command_name}` out keeps the invariants. Its events issue nothing at once, so \
         the command is its one step, which keeps every aggregate consistent, and nothing after \
         it rejects the command; each invariant is asserted of the context the step leaves."
    );
    let only = only_arm(name);
    let written = quote_spanned! {at=>
        #[doc = #doc]
        proof fn #lemma(self, #parameters)
            requires
                <#name as ::trustbelt_domain::context::BoundedContext>::sound(&self),
                <#name as ::trustbelt_domain::context::BoundedContext>::truthful(&self, &#sent),
            ensures
                ::trustbelt_domain::context::carried(self, ::trustbelt_domain::context::Routed::External(#sent)) matches Ok(#the_done)
                    #implies <#name as ::trustbelt_domain::context::BoundedContext>::sound(&#the_done.context),
                <#name as ::trustbelt_domain::context::BoundedContext>::step(self, ::trustbelt_domain::context::Routed::External(#sent)) is Ok
                    #implies ::trustbelt_domain::context::carried(self, ::trustbelt_domain::context::Routed::External(#sent)) is Ok,
        {
            #only
            let #the_routed = ::trustbelt_domain::context::Routed::<External, Internal>::External(#sent);
            #of_step
            let #the_after = <#name as ::trustbelt_domain::context::BoundedContext>::step(self, #the_routed)->Ok_0.0;
            #(#kept)*
            ::trustbelt_domain::context::lemma_quiet_command::<#name>(self, #the_routed);
        }
    };
    Ok((lemma, written))
}

/// That the lemma written by hand a command's row names after `proved by` gives the second part of
/// the frame's `command_keeps_sound`: where the command's own step is carried out, its whole chain
/// is, so that nothing it issues `now` rejects it. Asserted at the lemma's name in the row, once
/// the lemma is called, so that a lemma that does not say it is told there, with the rows of
/// `policies` whose commands could reject the chain.
fn whole_chain(
    context: &BoundedContext,
    routed: &CommandDecl,
    lemma: &Ident,
    arguments: &TokenStream,
) -> TokenStream {
    let name = &context.name;
    let command_name = &routed.name;
    let at = lemma.span();
    let implies = crate::formula::implies();
    let issued = issued_at_once(context, command_name, false);
    let rows = if issued.is_empty() {
        "its events issue nothing at once, and `lemma_quiet_command` gives it".to_string()
    } else {
        format!(
            "in `policies`, {}, and a command so issued may issue more",
            issued.join("; ")
        )
    };
    let of = snake(name);
    let key = if routed.key.is_some() { "id, " } else { "" };
    let sent = format!("Routed::External(External::{command_name}({key}command))");
    let message = format!(
        "`{lemma}`, which `{command_name}` names after `proved by`, does not say that nothing after \
         the command's own step rejects it: a command is one unit of work, so in a sound context \
         with its facts true, wherever the step of `{command_name}` is carried out, its whole chain \
         must be; {rows}. Add to the lemma's `ensures` `{of}.step({sent}) is Ok ==> carried({of}, \
         {sent}) is Ok`, and prove it. Where a command issued `now` can be rejected there, the \
         first link checks what it needs in its `decide`, or an invariant of the context or an \
         aggregate of its own holds it; where the business means to try it, write `attempt`"
    );
    let sent = quote_spanned! {at=> ::trustbelt_domain::context::Routed::<External, Internal>::External(External::#command_name(#arguments)) };
    crate::told::assert(
        at,
        &message,
        &quote_spanned! {at=>
            <#name as ::trustbelt_domain::context::BoundedContext>::step(self, #sent) is Ok
                #implies ::trustbelt_domain::context::carried(self, #sent) is Ok
        },
    )
}

/// The arm of `step` for one command, a formula of the context of its own, so that Verus reads the
/// context this command leaves only where the command is the one carried out: the function, and
/// the arm of `step` that names it.
fn step_one(
    name: &Ident,
    routed: &CommandDecl,
    pattern: &TokenStream,
    (parameters, arguments): (&TokenStream, &TokenStream),
    body: &TokenStream,
) -> (TokenStream, TokenStream) {
    let command_name = &routed.name;
    let function = Ident::new(
        &format!("step_{}", snake(command_name)),
        command_name.span(),
    );
    let lemma = Ident::new(
        &format!("lemma_step_{}", snake(command_name)),
        command_name.span(),
    );
    let doc = format!(" The step of `{command_name}`: its arm of `step`.");
    let lemma_doc = format!(
        " The step of `{command_name}` read, where a command of `{command_name}` is carried out: \
         its arm of `step` (`{GROUP}`)."
    );
    let written = quote! {
        #[doc = #doc]
        pub open spec fn #function(self, #parameters) -> Result<(#name, Option<DomainEvent>), Rejection> {
            #body
        }

        #[doc = #lemma_doc]
        pub broadcast proof fn #lemma(self, #parameters)
            ensures
                #[trigger] <#name as ::trustbelt_domain::context::BoundedContext>::step(self, #pattern) == self.#function(#arguments),
        {
        }
    };
    let arm = quote_spanned! {command_name.span()=> #pattern => self.#function(#arguments) };
    (written, arm)
}

use crate::names::GROUP_CONTEXT as GROUP;

/// What a proof about one command writes first, so that Verus reads only the arm of `step` of the
/// commands it is about: `step` hidden, and the context's `group_context`, whose lemmas give each
/// arm where its command is the one, and the policies of each aggregate where its event is.
pub(crate) fn only_arm(name: &Ident) -> TokenStream {
    let group = crate::names::fixed(GROUP);
    quote! {
        hide(<#name as ::trustbelt_domain::context::BoundedContext>::step);
        broadcast use #group;
    }
}

/// The most arms of an obligation over every command that one of its lemmas proves (`pieces`).
const PIECE: usize = 12;

/// The commands of a context in pieces, by their indices: the commands of one table together, in
/// the order of `commands`, at most `PIECE` in a piece; each with a name of its own, the table's,
/// and a number after it where the table has more commands than a piece holds.
///
/// An obligation over every command (`Chained::step_keeps_steady`, `Sound::command_keeps_sound`,
/// ..) is proved one piece at a time: a lemma for each piece, whose arms call the lemma of each
/// command, and the obligation an arm for each piece. One query that holds an arm for every
/// command grew past the solver's limit at 120 commands; a piece holds the same arms whatever the
/// size of the context.
fn pieces(tables: &[&Ident]) -> Vec<(String, Vec<usize>)> {
    let mut by_table: Vec<(&Ident, Vec<usize>)> = Vec::new();
    for (index, table) in tables.iter().enumerate() {
        match by_table.iter_mut().find(|(seen, _)| seen == table) {
            Some((_, indices)) => indices.push(index),
            None => by_table.push((table, vec![index])),
        }
    }
    let mut out = Vec::new();
    for (table, indices) in by_table {
        let chunks: Vec<&[usize]> = indices.chunks(PIECE).collect();
        for (at, chunk) in chunks.iter().enumerate() {
            let name = if chunks.len() == 1 {
                table.to_string()
            } else {
                format!("{table}_{}", at + 1)
            };
            out.push((name, chunk.to_vec()));
        }
    }
    out
}

/// An obligation over every command, proved a piece at a time (`pieces`): for each piece, the
/// lemma `lemma(piece name)` that `written` writes from the condition that the scrutinee is one of
/// the piece's commands and the piece's arms, each a pattern and what is proved under it (an `if
/// let` for each, since a `match` of a piece would need an arm for every other command), and the
/// obligation's arm that calls it, `call` of the lemma, under the patterns of the piece's commands
/// joined with `|`.
fn in_pieces(
    pieces: &[(String, Vec<usize>)],
    bare: &[TokenStream],
    arms: &[(TokenStream, TokenStream)],
    scrutinee: &TokenStream,
    lemma: impl Fn(&str) -> Ident,
    written: impl Fn(&Ident, &TokenStream, &TokenStream) -> TokenStream,
    call: impl Fn(&Ident) -> TokenStream,
) -> (Vec<TokenStream>, Vec<TokenStream>) {
    let mut lemmas = Vec::new();
    let mut top = Vec::new();
    for (piece, indices) in pieces {
        let name = lemma(piece);
        let patterns: Vec<&TokenStream> = indices.iter().map(|i| &bare[*i]).collect();
        let piece_arms = indices.iter().map(|i| {
            let (pattern, proved) = &arms[*i];
            quote! { if let #pattern = #scrutinee { #proved } }
        });
        let within = quote! { #((#scrutinee matches #patterns))||* };
        let body = quote! { #(#piece_arms)* };
        lemmas.push(written(&name, &within, &body));
        let called = call(&name);
        top.push(quote! { #(#patterns)|* => { #called } });
    }
    (lemmas, top)
}

/// `Working::apply` for one command, a function of the working set of its own, so that Verus proves
/// the code of each command alone: the function, and the arm of `apply` that calls it.
fn apply_one(
    name: &Ident,
    routed: &CommandDecl,
    pattern: &TokenStream,
    (parameters, arguments): (&TokenStream, &TokenStream),
    body: &TokenStream,
) -> (TokenStream, TokenStream) {
    let command_name = &routed.name;
    let function = Ident::new(
        &format!("apply_{}", snake(command_name)),
        command_name.span(),
    );
    let doc = format!(" `Working::apply` for `{command_name}`.");
    let (frame, working) = (
        quote! { ::trustbelt_domain::context },
        quote! { ::trustbelt_domain::work::Working },
    );
    // The command's own arm of `step`, which the arm of `apply` that calls this reads as `step`
    // of the command: so that neither reads the arm of another command. `old` by its path, which a
    // crate that writes no code by hand does not import.
    let step_of = Ident::new(
        &format!("step_{}", snake(command_name)),
        command_name.span(),
    );
    let step = quote! { <Self as #working>::view(::vstd::prelude::old(self)).#step_of(#arguments) };
    let written = quote! {
        #[doc = #doc]
        fn #function(&mut self, #parameters) -> (applied: Result<Option<DomainEvent>, Rejection>)
            requires
                <#name as #frame::BoundedContext>::steady(&<Self as #working>::view(::vstd::prelude::old(self))),
            ensures
                match applied {
                    Ok(happened) => #step matches Ok(done) && done.0 == <Self as #working>::view(final(self))
                        && done.1 == happened,
                    Err(rejection) => #step matches Err(why) && why == rejection
                        && <Self as #working>::view(final(self)) == <Self as #working>::view(::vstd::prelude::old(self)),
                },
                <Self as #working>::opened_on(final(self)) == <Self as #working>::opened_on(::vstd::prelude::old(self)),
        {
            #body
        }
    };
    let arm = quote_spanned! {command_name.span()=> #pattern => self.#function(#arguments) };
    (written, arm)
}

/// The pattern that binds nothing of a command's variant: `(_, _)` for the key and the command, or
/// `(_)` for the command alone on an aggregate alone.
fn ignored(routed: &CommandDecl) -> TokenStream {
    match routed.key {
        Some(_) => quote! { (_, _) },
        None => quote! { (_) },
    }
}

fn types_list(types: &[Type]) -> TokenStream {
    if types.is_empty() {
        quote! {}
    } else {
        quote! { (#(#types),*) }
    }
}

impl Then {
    // Without the leading `::`: `seq!` does not take an element that starts with it.
    fn written(&self, mode: Mode) -> TokenStream {
        let command = |command: &TokenStream| twin(command, mode);
        // The key and the command, or the command alone for a command on an aggregate alone: each
        // as a formula or as code, as the arguments of a request are.
        let held = |key: &Option<Expr>, value: TokenStream| match key {
            Some(key) => {
                let key = twin(&quote! { #key }, mode);
                quote! { #key, #value }
            }
            None => value,
        };
        match self {
            Then::Now(routed, key, value) => {
                let held = held(key, command(value));
                quote_spanned! {routed.span()=> trustbelt_domain::policy::Then::Now(Internal::#routed(#held)) }
            }
            Then::Attempt(routed, key, value) => {
                let held = held(key, command(value));
                quote_spanned! {routed.span()=> trustbelt_domain::policy::Then::Attempt(Internal::#routed(#held)) }
            }
            Then::Outside(request, arguments) => {
                let arguments = twin(arguments, mode);
                quote_spanned! {request.span()=> trustbelt_domain::policy::Then::Outside(Request::#request #arguments) }
            }
            Then::Later(routed, key, value, why) => {
                let held = held(key, command(value));
                quote_spanned! {routed.span()=> trustbelt_domain::policy::Then::Later(External::#routed(#held), trustbelt_domain::policy::Deferral::#why) }
            }
            Then::Each(each) => each.written(mode),
        }
    }

    /// What this issues, as the author writes its head: `now Pack(..)`, `outside Ship(..)`,
    /// `later Settle(..) because HotAggregate`.
    fn head(&self) -> String {
        // A command on an aggregate alone is written without a key: `now Post { .. }`.
        let command = |routed: &Ident, key: &Option<Expr>| match key {
            Some(_) => format!("{routed}(..) {{ .. }}"),
            None => format!("{routed} {{ .. }}"),
        };
        match self {
            Then::Now(routed, key, _) => format!("now {}", command(routed, key)),
            Then::Attempt(routed, key, _) => format!("attempt {}", command(routed, key)),
            Then::Outside(request, _) => format!("outside {request}(..)"),
            Then::Later(routed, key, _, why) => {
                format!("later {} because {why}", command(routed, key))
            }
            Then::Each(each) => format!(
                "each {}, |{}: {}| {}",
                each.list,
                each.element,
                each.ty.to_token_stream(),
                each.item.head()
            ),
        }
    }

    /// What this issues for one element where it is an `each`, and itself otherwise: never an
    /// `each`.
    pub(crate) fn inner(&self) -> &Then {
        match self {
            Then::Each(each) => &each.item,
            Then::Now(..) | Then::Attempt(..) | Then::Outside(..) | Then::Later(..) => self,
        }
    }

    /// The command this issues at once, if any.
    fn issued(&self) -> Option<&Ident> {
        match self.inner() {
            Then::Now(routed, _, _) | Then::Attempt(routed, _, _) => Some(routed),
            Then::Outside(_, _) | Then::Later(_, _, _, _) | Then::Each(_) => None,
        }
    }

    pub(crate) fn tokens(&self) -> TokenStream {
        match self {
            Then::Now(_, key, value)
            | Then::Attempt(_, key, value)
            | Then::Later(_, key, value, _) => {
                quote! { #key #value }
            }
            Then::Outside(_, arguments) => arguments.clone(),
            Then::Each(each) => {
                let list = &each.list;
                let item = each.item.tokens();
                quote! { #list #item }
            }
        }
    }

    /// The command this issues and its key, with the command as written, for a command issued at
    /// once, put off, or issued for each element; `None` for a request.
    fn command(&self) -> Option<(&Ident, &Option<Expr>, &TokenStream)> {
        match self.inner() {
            Then::Now(routed, key, value)
            | Then::Attempt(routed, key, value)
            | Then::Later(routed, key, value, _) => Some((routed, key, value)),
            Then::Outside(_, _) | Then::Each(_) => None,
        }
    }
}

impl Each {
    /// What is issued for each element, as a formula, `lines.spec_each(|line: Line| Then::Now(..))`,
    /// or as code, `lines.each(..)`, whose closure is written as code with an `ensures` that it
    /// gives its formula, then that formula in `Ghost`, as a condition over a list is.
    fn written(&self, mode: Mode) -> TokenStream {
        let Each {
            word,
            list,
            element,
            ty,
            item,
        } = self;
        let formula = item.written(Mode::Formula);
        match mode {
            Mode::Formula => {
                quote_spanned! {word.span()=> #list.spec_each(|#element: #ty| #formula) }
            }
            Mode::Code => {
                let code = item.written(Mode::Code);
                let found = Ident::new("found", Span::mixed_site());
                quote_spanned! {word.span()=>
                    #list.each(
                        |#element: #ty| -> (#found: ::trustbelt_domain::policy::Then<Internal, External, Request>)
                            ensures #found == (#formula),
                        { #code },
                        Ghost(|#element: #ty| #formula),
                    )
                }
            }
        }
    }
}

/// What a row of `policies` issues, as a formula and as code: the fixed things of each stretch in
/// `seq!` (`vec!`), and what each `each` issues for its list, joined in the row's order with `+`
/// (`policy::in_turn`); a row without `each` is one `seq!`.
fn row_written(thens: &[Then]) -> (TokenStream, TokenStream) {
    let mut stretches: Vec<(TokenStream, TokenStream)> = Vec::new();
    let mut fixed: Vec<&Then> = Vec::new();
    let close = |fixed: &mut Vec<&Then>, stretches: &mut Vec<(TokenStream, TokenStream)>| {
        let formula = fixed.iter().map(|t| t.written(Mode::Formula));
        let code = fixed.iter().map(|t| t.written(Mode::Code));
        stretches.push((
            quote! { ::vstd::prelude::seq![#(#formula),*] },
            quote! { vec![#(#code),*] },
        ));
        fixed.clear();
    };
    for then in thens {
        match then {
            Then::Each(each) => {
                if !fixed.is_empty() {
                    close(&mut fixed, &mut stretches);
                }
                stretches.push((each.written(Mode::Formula), each.written(Mode::Code)));
            }
            Then::Now(..) | Then::Attempt(..) | Then::Outside(..) | Then::Later(..) => {
                fixed.push(then);
            }
        }
    }
    if !fixed.is_empty() || stretches.is_empty() {
        close(&mut fixed, &mut stretches);
    }
    let mut stretches = stretches.into_iter();
    let (mut formula, mut code) = stretches.next().expect("a row has a stretch");
    for (next_formula, next_code) in stretches {
        formula = quote! { #formula + #next_formula };
        code = quote! { ::trustbelt_domain::policy::in_turn(#code, #next_code) };
    }
    (formula, code)
}

/// The weight of each command: one more than the heaviest command its events issue at once, 0 when
/// they issue none. A cycle is refused.
pub(crate) fn weights(context: &BoundedContext) -> syn::Result<BTreeMap<String, u64>> {
    fn weigh(
        routed: &Ident,
        context: &BoundedContext,
        done: &mut BTreeMap<String, u64>,
        on_the_way: &mut Vec<String>,
    ) -> syn::Result<u64> {
        if let Some(weight) = done.get(&routed.to_string()) {
            return Ok(*weight);
        }
        if on_the_way.contains(&routed.to_string()) {
            return Err(syn::Error::new(
                routed.span(),
                format!(
                    "the reactions form a cycle: {} -> {routed}; a command carried out at once may not \
                     lead back to itself, so put one of them off (`later .. because ..`)",
                    on_the_way.join(" -> ")
                ),
            ));
        }
        on_the_way.push(routed.to_string());
        let mut weight = 0;
        for group in &context.policies {
            for (command, _, _, thens) in &group.rows {
                if command == routed {
                    for issued in thens.iter().filter_map(Then::issued) {
                        weight = weight.max(1 + weigh(issued, context, done, on_the_way)?);
                    }
                }
            }
        }
        on_the_way.pop();
        done.insert(routed.to_string(), weight);
        Ok(weight)
    }
    let mut done = BTreeMap::new();
    for routed in &context.commands {
        weigh(&routed.name, context, &mut done, &mut Vec::new())?;
    }
    Ok(done)
}

/// What the context names: the aggregate of each table and aggregate alone, each command, and each
/// command issued at once by a row of `policies`.
pub fn shape(context: &BoundedContext) -> crate::BoundedContextShape {
    let mut shape = shape_of(
        &context.name,
        &context.tables,
        &context.commands,
        &context.policies,
    );
    // An entry is issued by a tie, in another crate.
    shape
        .issued
        .extend(crate::open::entries(context.open.as_ref()));
    shape
}

/// What a context, or one block of it, names: the aggregate of each of its tables, each of its
/// commands, and each command its rows of `policies` issue at once. A part has no table, and
/// names its context.
pub(crate) fn shape_of(
    name: &Ident,
    tables: &[Table],
    commands: &[CommandDecl],
    policies: &[Policies],
) -> crate::BoundedContextShape {
    crate::BoundedContextShape {
        name: name.clone(),
        held: tables.iter().map(|t| t.aggregate.clone()).collect(),
        commands: commands
            .iter()
            .map(|a| (a.name.clone(), a.kind == Kind::Internal))
            .collect(),
        alone: commands
            .iter()
            .filter(|a| a.key.is_none())
            .map(|a| a.name.clone())
            .collect(),
        issued: policies
            .iter()
            .flat_map(|f| f.rows.iter())
            .flat_map(|(_, _, _, thens)| thens.iter().filter_map(Then::issued).cloned())
            .collect(),
        rows: policies
            .iter()
            .flat_map(|group| {
                group
                    .rows
                    .iter()
                    .map(|(command, event, _, thens)| crate::PolicyRowShape {
                        aggregate: group.aggregate.clone(),
                        key: group.key.clone(),
                        command: command.clone(),
                        event: event.clone(),
                        issues: thens.iter().map(Then::head).collect(),
                    })
            })
            .collect(),
    }
}

impl BoundedContext {
    /// Refuses the bounded context, an actor, a request, a thing waited for or an
    /// invariant without a doc comment: the document names each.
    pub fn documented(&self) -> syn::Result<()> {
        documented(
            &self.docs,
            &self.name,
            "bounded_context",
            "the bounded context",
            "/// The shop: every order and every parcel.\n    Shop { orders: Order by OrderId, parcels: Parcel by OrderId, }",
        )?;
        for actor in &self.actors {
            documented(
                &actor.docs,
                &actor.name,
                "bounded_context",
                "the actor",
                "/// Records the answer to each attempt to pay.\n    PaymentProvider,",
            )?;
        }
        entries_documented(&self.requests, &self.waiting, &self.invariants)
    }
}

/// Refuses a request, a thing waited for or an invariant without a doc comment. A row of
/// `commands` has one where it states a fact, which its parser holds.
fn entries_documented(
    requests: &[Request],
    waiting: &[Wait],
    invariants: &[Invariant],
) -> syn::Result<()> {
    for request in requests {
        documented(
            &request.docs,
            &request.name,
            "bounded_context",
            "the request",
            "/// Say that the order is closed, unpaid.\n    TellClosed(OrderId), answered by nothing;",
        )?;
    }
    for wait in waiting {
        documented(
            &wait.docs,
            &wait.name,
            "bounded_context",
            "what is waited for,",
            WAIT_EXAMPLE,
        )?;
    }
    for invariant in invariants {
        documented(
            &invariant.docs,
            &invariant.name,
            "bounded_context",
            "the invariant",
            "/// The shop packs what is paid for and nothing else.\n    paid_orders_are_packed: forall |id: OrderId| ..\n        refuses { .. },",
        )?;
    }
    Ok(())
}

/// Refuses a permit that does not fit the actors: an actor `actors` does not declare, one that
/// carries who it is named without the value it must carry or one that carries nothing named with
/// one, a value that reads a table or `self`, and a list that names every actor of a context of
/// two or more, which is `sent by anyone`. In a context of one actor, the list that names it is
/// accepted: it does not widen when a second actor is declared.
fn permit_of(context: &BoundedContext, routed: &CommandDecl) -> syn::Result<()> {
    let SentBy::Listed(listed) = &routed.sent_by else {
        return Ok(());
    };
    let command = &routed.name;
    let declared: Vec<String> = context
        .actors
        .iter()
        .map(|actor| format!("`{}`", actor.name))
        .collect();
    for (actor, carries) in listed {
        let Some(declared_actor) = context.actors.iter().find(|a| a.name == *actor) else {
            return Err(syn::Error::new(
                actor.span(),
                format!(
                    "`{actor}` is not an actor of `{}`: name one of {} in `sent by` of \
                     `{command}`, or declare it in `actors` with a doc comment, `/// What it \
                     is.\n    {actor},`",
                    context.name,
                    declared.join(", ")
                ),
            ));
        };
        match (&declared_actor.carries, carries) {
            (Some(carried), None) => {
                let carried = quote! { #carried };
                return Err(syn::Error::new(
                    actor.span(),
                    format!(
                        "`{actor}` carries who it is (`{actor}({carried})` in `actors`), and the \
                         permit names which one may send `{command}`: write `sent by \
                         {actor}(command.by)`, with the field of `{command}` that holds the \
                         `{carried}` of its sender"
                    ),
                ));
            }
            (None, Some(_)) => {
                return Err(syn::Error::new(
                    actor.span(),
                    format!(
                        "`{actor}` carries nothing (`{actor}` in `actors`), so the permit names \
                         no value of it: write `sent by {actor}`, or declare what it carries, \
                         `{actor}(ProviderId)`"
                    ),
                ));
            }
            (Some(_), Some(value)) => {
                let value = quote! { #value };
                crate::fields::no_self(
                    &value,
                    "bounded_context",
                    "the command and its key: `command.by`",
                )?;
                if let Some(table) = named_outside_fields(&value, &context.tables) {
                    return Err(syn::Error::new(
                        table.span(),
                        format!(
                            "the permit of `{command}` reads the command and its key, not the \
                             table `{table}`: write the value the sender carries from the \
                             command, `{actor}(command.by)`; a rule that compares the sender \
                             with an aggregate is an error of the decider, `if command.by != \
                             order.buyer {{ reject NotTheBuyer }}`"
                        ),
                    ));
                }
            }
            (None, None) => {}
        }
    }
    // A context of one actor names it: `sent by Customer` stays a permit of that actor alone when
    // a second is declared, and `sent by anyone` is written where every actor, later ones
    // included, may send the command.
    let every = context.actors.len() >= 2
        && context.actors.iter().all(|a| {
            listed
                .iter()
                .any(|(actor, carries)| *actor == a.name && carries.is_none())
        });
    if every && let Some((first, _)) = listed.first() {
        return Err(syn::Error::new(
            first.span(),
            format!(
                "`sent by` of `{command}` names every actor of `{}`, so every actor may send \
                 it: write `sent by anyone`, which says so and lets in an actor declared later \
                 too, or leave out an actor who may not send it, `sent by {first}`",
                context.name
            ),
        ));
    }
    Ok(())
}

/// Refuses what a row of `policies` issues where it is not of the kind its word asks: `now` and
/// `attempt` carry out an internal command in the same unit of work, `later` puts off an external
/// one, sent again as an actor sends it, for one of the frame's reasons.
fn issued_of_its_kind(then: &Then, declared: &CommandDecl) -> syn::Result<()> {
    let then = then.inner();
    let routed = match then {
        Then::Now(routed, _, _)
        | Then::Attempt(routed, _, _)
        | Then::Later(routed, _, _, _)
        | Then::Outside(routed, _) => routed,
        Then::Each(_) => return Ok(()),
    };
    match (then, declared.kind) {
        (Then::Each(_), _) => Ok(()),
        (Then::Now(..) | Then::Attempt(..), Kind::External) => {
            let word = if matches!(then, Then::Now(..)) {
                "now"
            } else {
                "attempt"
            };
            Err(syn::Error::new(
                routed.span(),
                format!(
                    "`{word} {routed}` issues `{routed}` in the same unit of work, and `{routed}` is \
                     an external command, which an actor sends and which starts a chain of its \
                     own: put it off, `later {routed}(..) {{ .. }} because HotAggregate`, or \
                     declare a command of its own for the reaction, `internal {routed}Now(id) on \
                     <table>;`"
                ),
            ))
        }
        (Then::Later(..), Kind::Internal) => Err(syn::Error::new(
            routed.span(),
            format!(
                "`later {routed}` puts off `{routed}`, and `{routed}` is an internal command: a \
                 command put off is sent again later as an actor sends it, so it is external; \
                 carry it out in the same unit of work, `now {routed}(..) {{ .. }}`, or declare \
                 it `external {routed}(id) on <table>, sent by <actor>, facts: none, shown by \
                 <scenario>;`"
            ),
        )),
        (Then::Later(_, _, _, why), Kind::External) => {
            if crate::across::DEFERRALS.iter().any(|reason| why == reason) {
                Ok(())
            } else {
                Err(syn::Error::new(
                    why.span(),
                    format!(
                        "`{why}` is no reason to put a command off: the frame's reasons are {}, \
                         as in `later {routed}(..) {{ .. }} because HotAggregate`",
                        crate::across::DEFERRALS
                            .iter()
                            .map(|reason| format!("`{reason}`"))
                            .collect::<Vec<_>>()
                            .join(" and ")
                    ),
                ))
            }
        }
        (Then::Now(..) | Then::Attempt(..), Kind::Internal) | (Then::Outside(..), _) => Ok(()),
    }
}

/// Refuses a name after `answered by` that is not an external command of the context: an answer
/// comes back from the outside, so it is a command that may start a chain, not one only a
/// reaction issues.
fn answers_of_context(context: &BoundedContext) -> syn::Result<()> {
    let externals = || {
        context
            .commands
            .iter()
            .filter(|c| c.kind == Kind::External)
            .map(|c| format!("`{}`", c.name))
            .collect::<Vec<_>>()
    };
    let choices = || match externals().as_slice() {
        [] => "and it has no external command, so write `answered by nothing`".to_string(),
        [one] => format!("its one external command is {one}, or write `answered by nothing`"),
        [init @ .., last] => format!(
            "its external commands are {} and {last}, or write `answered by nothing`",
            init.join(", ")
        ),
    };
    for request in &context.requests {
        let of = &request.name;
        for answer in &request.answered_by {
            match context.commands.iter().find(|c| c.name == *answer) {
                None => {
                    return Err(syn::Error::new(
                        answer.span(),
                        format!(
                            "`{answer}` is not a command of `{}`: `answered by` names the \
                             external commands that may answer `{of}`; {}",
                            context.name,
                            choices()
                        ),
                    ));
                }
                Some(routed) if routed.kind == Kind::Internal => {
                    return Err(syn::Error::new(
                        answer.span(),
                        format!(
                            "`{answer}` is an internal command of `{}`, which only a reaction \
                             issues: an answer to `{of}` comes back from the outside, as an \
                             external command; {}",
                            context.name,
                            choices()
                        ),
                    ));
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

/// Refuses a request a row of `waiting` is asked by that nothing answers: a state cannot wait for
/// what a request brings when no command brings it back.
fn answered_for_a_wait(context: &BoundedContext, request: &Ident, name: &Ident) -> syn::Result<()> {
    let Some(declared) = context.requests.iter().find(|r| r.name == *request) else {
        return Ok(());
    };
    if declared.answered_by.is_empty() {
        return Err(syn::Error::new(
            request.span(),
            format!(
                "`{request}` is answered by nothing, and the row of `{name}` in `waiting` is \
                 asked by it: a state cannot wait for what a request brings when nothing answers \
                 the request. Ask the row by a request a command answers, or say in `requests` \
                 which external command answers `{request}`, as `AskPayment(OrderId), answered \
                 by RecordPayment;`"
            ),
        ));
    }
    Ok(())
}

/// Refuses a request a row of `policies` sends that `requests` does not declare, or with another
/// number of values than the types it holds.
fn issued_request(
    context: &BoundedContext,
    request: &Ident,
    arguments: &TokenStream,
) -> syn::Result<()> {
    let Some(Request { types, .. }) = context.requests.iter().find(|r| r.name == *request) else {
        return Err(syn::Error::new(
            request.span(),
            format!(
                "`{request}` is not a request of `{}`: `outside` sends one of {}, or declare it \
                 in `requests` with a doc comment, `/// What it asks.\n    {request}(OrderId), \
                 answered by nothing;`",
                context.name,
                if context.requests.is_empty() {
                    "its requests, and it declares none".to_string()
                } else {
                    context
                        .requests
                        .iter()
                        .map(|r| format!("`{}`", r.name))
                        .collect::<Vec<_>>()
                        .join(", ")
                }
            ),
        ));
    };
    let given = crate::across::arguments(arguments);
    if given != types.len() {
        return Err(syn::Error::new(
            request.span(),
            format!(
                "`{request}` holds {} value(s), and `outside {request}` gives it {given}: write one \
                 value for each type it holds, in order, as `{request}({})`",
                types.len(),
                types
                    .iter()
                    .map(|ty| format!("<a {}>", quote! { #ty }))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ));
    }
    Ok(())
}

/// Refuses a row of `waiting` that does not fit the context: an aggregate the context does not
/// hold by key; a state another row of its aggregate names already; a binding of the state that
/// hides the key; a value or a request that reads a table or `self`; and a request `requests`
/// does not declare.
fn wait_of_context(context: &BoundedContext, wait: &Wait) -> syn::Result<()> {
    let aggregate = &wait.aggregate;
    held_by_key(context, aggregate)?;
    // A state waits for one thing: no state is named twice, in one row or in two.
    for (at, state) in wait.states.iter().enumerate() {
        let earlier = context
            .waiting
            .iter()
            .take_while(|w| !std::ptr::eq(*w, wait))
            .find(|w| w.aggregate == *aggregate && w.states.iter().any(|p| p.name == state.name));
        let here = wait.states[..at].iter().any(|p| p.name == state.name);
        let said = match (earlier, here) {
            (Some(earlier), _) => format!("`{}` already, in the row above", earlier.name),
            (None, true) => "it already, in this row".to_string(),
            (None, false) => continue,
        };
        return Err(syn::Error::new(
            state.name.span(),
            format!(
                "`{}` of `{aggregate}` waits for {said}: a state waits for one thing, which an \
                 actor is told; write one row for it, asked by every request that brings the \
                 answer, `asked by AskKyc(id), WakeOn(id, application.due)`",
                state.name
            ),
        ));
    }
    wait_rest(context, wait)
}

/// Refuses a row of `waiting` of states that wait for nothing that does not fit the context: an
/// aggregate the context does not hold by key, and a state another row names already.
fn idle_of_context(context: &BoundedContext, idle: &Idle) -> syn::Result<()> {
    let aggregate = &idle.aggregate;
    held_by_key(context, aggregate)?;
    for (at, state) in idle.states.iter().enumerate() {
        let waits = context
            .waiting
            .iter()
            .find(|w| w.aggregate == *aggregate && w.states.iter().any(|p| p.name == state.name));
        let earlier = context
            .idle
            .iter()
            .take_while(|i| !std::ptr::eq(*i, idle))
            .any(|i| i.aggregate == *aggregate && i.states.iter().any(|p| p.name == state.name));
        let here = idle.states[..at].iter().any(|p| p.name == state.name);
        let said = match (waits, earlier || here) {
            (Some(wait), _) => format!(
                "a row says it waits for `{}`, and this one that it waits for nothing: a state \
                 waits for one thing or for nothing; delete one of the two",
                wait.name
            ),
            (None, true) => "another row says already that it waits for nothing: delete this \
                             one"
            .to_string(),
            (None, false) => continue,
        };
        return Err(syn::Error::new(
            state.name.span(),
            format!(
                "`{}` of `{aggregate}` is named twice in `waiting`: {said}",
                state.name
            ),
        ));
    }
    Ok(())
}

/// Refuses rows of `waiting` under an aggregate the context does not hold by key: an aggregate
/// alone waits for nothing, and one no table holds is no aggregate of the context.
fn held_by_key(context: &BoundedContext, aggregate: &Ident) -> syn::Result<()> {
    match context.tables.iter().find(|t| t.aggregate == *aggregate) {
        Some(held) if held.key.is_some() => {}
        Some(held) => {
            return Err(syn::Error::new(
                aggregate.span(),
                format!(
                    "`{aggregate}` is an aggregate alone (`{}` of `{}`), under no key, and waits \
                     for nothing: the rows of `waiting` stand under an aggregate a table holds by \
                     key, `Order(id) {{ .. }}`, and the actor of a command on an aggregate alone \
                     is told `Done`",
                    held.name, context.name
                ),
            ));
        }
        None => {
            let held: Vec<String> = context
                .tables
                .iter()
                .filter(|t| t.key.is_some())
                .map(|t| format!("`{}`", t.aggregate))
                .collect();
            return Err(syn::Error::new(
                aggregate.span(),
                format!(
                    "no table of `{}` holds `{aggregate}`: the rows of `waiting` stand under an \
                     aggregate a table holds by key, one of {}",
                    context.name,
                    held.join(", ")
                ),
            ));
        }
    }
    Ok(())
}

/// The rest of what refuses a row of `waiting` that names what its states wait for.
fn wait_rest(context: &BoundedContext, wait: &Wait) -> syn::Result<()> {
    let name = &wait.name;
    if let Some(bound) = shared_binding(&wait.states, WAIT_SEVERAL_EXAMPLE)? {
        crate::fields::not_hiding(std::slice::from_ref(&wait.key), &bound)?;
    }
    let read: TokenStream = wait
        .values
        .iter()
        .map(|value| quote! { #value })
        .chain(wait.asked.iter().map(|(_, arguments)| arguments.clone()))
        .collect();
    crate::fields::no_self(
        &read,
        "bounded_context",
        "the key and the state the row binds",
    )?;
    if let Some(other) = named_outside_fields(&read, &context.tables) {
        return Err(syn::Error::new(
            other.span(),
            format!(
                "the row of `{name}` reads the key and the state it binds, not the table \
                 `{other}`: what an aggregate waits for is told from where it stands, as in \
                 `WakeOn(id, application.due)`"
            ),
        ));
    }
    for (request, _) in &wait.asked {
        if !context.requests.iter().any(|r| r.name == *request) {
            return Err(syn::Error::new(
                request.span(),
                format!(
                    "`{request}` is not a request of `{}`: `asked by` names what the context \
                     sends out to bring what `{name}` waits for, a request of `requests`; declare \
                     it there with a doc comment and what answers it, `/// What it asks.\n    \
                     {request}(OrderId), answered by RecordPayment;`",
                    context.name
                ),
            ));
        }
        answered_for_a_wait(context, request, name)?;
    }
    Ok(())
}

/// What the rows of one table give for the aggregate under `key`, as a formula: the row whose
/// state the aggregate stands in gives `given`, with the row's key and its state bound to the
/// row's names, and `otherwise` where none does or nothing is stored under the key.
fn waits_formula(
    table: &Table,
    rows: &[(&Wait, &StatePat)],
    key: &Ident,
    given: &dyn Fn(&Wait) -> TokenStream,
    otherwise: &TokenStream,
) -> TokenStream {
    let (name, aggregate) = (&table.name, &table.aggregate);
    let found = crate::fields::own("found");
    let chain = waits_chain(rows, otherwise, |wait, state| {
        let row_key = &wait.key;
        let result = given(wait);
        let state_name = &state.name;
        if state.is_the_aggregate(aggregate) {
            let bind = state.bound().map(|b| quote! { let #b = #found; });
            (None, quote! { let #row_key = #key; #bind #result })
        } else {
            let field = Ident::new(&format!("{state_name}_0"), state_name.span());
            let bind = state.bound().map(|b| quote! { let #b = #found->#field; });
            let test = quote_spanned! {state_name.span()=> #found is #state_name };
            (Some(test), quote! { let #row_key = #key; #bind #result })
        }
    });
    quote! {
        if self.#name.contains_key(#key) {
            let #found = self.#name[#key];
            #chain
        } else {
            #otherwise
        }
    }
}

/// What the rows of one table give for the aggregate under `key`, as code: the same as
/// [`waits_formula`], over the table the unit of work holds.
fn waits_code(
    table: &Table,
    seen: &Ident,
    rows: &[(&Wait, &StatePat)],
    key: &Ident,
    given: &dyn Fn(&Wait) -> TokenStream,
    otherwise: &TokenStream,
) -> TokenStream {
    let (name, aggregate) = (&table.name, &table.aggregate);
    let found = crate::fields::own("found");
    let chain = waits_chain(rows, otherwise, |wait, state| {
        let row_key = &wait.key;
        let result = given(wait);
        if state.is_the_aggregate(aggregate) {
            let bind = state.bound().map(|b| quote! { let #b = #found; });
            (None, quote! { let #row_key = #key; #bind #result })
        } else {
            let pattern = state.pattern_for(aggregate, &result);
            (
                Some(quote! { let #pattern = #found }),
                quote! { let #row_key = #key; #result },
            )
        }
    });
    quote! {
        match Self::#seen(&mut self.port, &self.#name, #key) {
            Some(#found) => {
                #chain
            }
            None => #otherwise,
        }
    }
}

/// The rows of a table as one `if .. else if ..`: each row its test and what it gives, `otherwise`
/// at the end; a row of the one state of an aggregate of one state has no test and is the end.
fn waits_chain(
    rows: &[(&Wait, &StatePat)],
    otherwise: &TokenStream,
    row: impl Fn(&Wait, &StatePat) -> (Option<TokenStream>, TokenStream),
) -> TokenStream {
    let mut tests = Vec::new();
    let mut last = otherwise.clone();
    for (wait, state) in rows {
        match row(wait, state) {
            (Some(test), body) => tests.push((test, body)),
            (None, body) => {
                last = quote! { { #body } };
                break;
            }
        }
    }
    if tests.is_empty() {
        return last;
    }
    let arms = tests
        .iter()
        .map(|(test, body)| quote! { if #test { #body } });
    quote! { #(#arms)else* else { #last } }
}

/// The first table or list of keys the tokens name outside a field or a method (after `.`).
fn named_outside_fields(tokens: &TokenStream, tables: &[Table]) -> Option<Ident> {
    let trees: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Ident(name) => {
                let after_dot = at > 0
                    && matches!(&trees[at - 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == '.');
                if !after_dot
                    && tables
                        .iter()
                        .any(|t| t.name == *name || t.list.as_ref() == Some(name))
                {
                    return Some(name.clone());
                }
            }
            proc_macro2::TokenTree::Group(group) => {
                if let Some(found) = named_outside_fields(&group.stream(), tables) {
                    return Some(found);
                }
            }
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
    None
}

/// What Verus says where the row of `policies` of `command`'s `event`, on `aggregate`, does not
/// send what `waiting` asks for a state the event leaves the aggregate in: each row of `waiting`
/// of the aggregate's table, with the requests it is asked by.
fn waiting_not_asked(
    context: &BoundedContext,
    aggregate: &Ident,
    command: &Ident,
    event: &Ident,
) -> String {
    let rows: Vec<&Wait> = context
        .waiting
        .iter()
        .filter(|w| w.aggregate == *aggregate)
        .collect();
    let asked = |wait: &Wait| -> Vec<String> {
        wait.asked
            .iter()
            .map(|(request, arguments)| format!("`{request}{}`", crate::told::code(arguments)))
            .collect()
    };
    let waits: Vec<String> = rows
        .iter()
        .map(|wait| {
            let states: Vec<String> = wait
                .states
                .iter()
                .map(|s| format!("`{}`", s.name))
                .collect();
            format!(
                "{} is asked by {}",
                crate::document::text::listed(&states, "or"),
                crate::document::text::listed(&asked(wait), "and")
            )
        })
        .collect();
    let example = rows
        .first()
        .and_then(|wait| asked(wait).into_iter().next())
        .unwrap_or_else(|| "`AskPayment(id)`".to_string());
    let example = example.trim_matches('`');
    // What answers the requests of those rows, as far as this command goes: an internal command
    // answers nothing; an external one answers the requests that name it after `answered by`.
    let internal = context
        .commands
        .iter()
        .any(|c| c.name == *command && c.kind == Kind::Internal);
    let mut answered: Vec<String> = Vec::new();
    for wait in &rows {
        for (request, _) in &wait.asked {
            let answers = context
                .requests
                .iter()
                .any(|r| r.name == *request && r.answered_by.contains(command));
            let named = format!("`{request}`");
            if answers && !answered.contains(&named) {
                answered.push(named);
            }
        }
    }
    let why = if internal {
        format!("`{command}` is internal, and an internal command answers nothing")
    } else if answered.is_empty() {
        "what answers each request is written after `answered by` in `requests`".to_string()
    } else {
        format!(
            "`{command}` answers {}, after `answered by` in `requests`, so its event closes it",
            crate::document::text::listed(&answered, "and")
        )
    };
    // A request sent for each element of a list is not sent where the list is empty, so it does
    // not count.
    let fans = context.policies.iter().any(|group| {
        group.aggregate == *aggregate
            && group.rows.iter().any(|(c, e, _, thens)| {
                c == command
                    && e == event
                    && thens.iter().any(
                        |t| matches!(t, Then::Each(each) if matches!(each.item, Then::Outside(..))),
                    )
            })
    });
    let each = if fans {
        ". A request the row sends for each element of a list (`each .., |..| outside ..`) does \
         not count, since the list may be empty: send it beside the `each`"
    } else {
        ""
    };
    format!(
        "the row `{command}::{event}` of `policies` does not send what `waiting` asks: its event \
         leaves `{aggregate}` in a state that waits ({}), and the row sends each request that \
         state is asked by, under the aggregate's key, among whatever else it issues; add it, as \
         in `{command}::{event} => outside {example};`. A request need not be sent again only \
         where it is still open: `{aggregate}` waited for it before the step, with the same \
         arguments, and `{command}` does not answer it ({why}){each}",
        crate::document::text::listed(&waits, ";")
    )
}

/// The most commands a bounded context holds: the largest context measured to verify under 10 GB
/// with room (docs/domain.md, "How large a context can be"). Verus proves a crate in one process,
/// whose memory grows with each command and each thread: 150 commands peaked at 5.4 GB with one
/// thread, in some 9 minutes (28 November), and at 8.9 GB with the four threads `verify` gives it
/// under 10 GB, in 4 min 37 s (29 November); 200 at 8.7 GB with one, in 17 minutes (27 November).
pub(crate) const MOST_COMMANDS: usize = 150;

/// A context of more commands than `MOST_COMMANDS` refused at its name, with the cure: two
/// contexts that share values. Refused by the compiler, before Verus runs, so that its author never
/// meets the limit as Verus running out of memory inside what the block wrote.
fn most_commands(context: &BoundedContext) -> syn::Result<()> {
    let count = context.commands.len();
    if count <= MOST_COMMANDS {
        return Ok(());
    }
    Err(syn::Error::new(
        context.name.span(),
        format!(
            "`{name}` holds {count} commands, and a bounded context holds at most {MOST_COMMANDS}: \
             Verus proves a context in one process, whose memory grows with each command and \
             each thread, so that a context of {MOST_COMMANDS} commands needs some 5.4 GB and 9 \
             minutes with one thread, or 8.9 GB and 4 min 37 s with four, and one of 200 some 8.7 \
             GB and 17 minutes with one. Split it in two \
             bounded contexts, each a \
             crate with its own commands, that share their values through a crate of \
             `value_objects!` both depend on, and where one wants something of the other, send \
             a request the other answers with an external command. Where the two are one \
             business, whose commands read each other's tables or must change both in one unit \
             of work, tie them and join them into one bounded context, each still proved alone \
             (`trustbelt docs blocks tie joins`)",
            name = context.name,
        ),
    ))
}

/// What the context becomes; a context of more commands than `MOST_COMMANDS` is written all the
/// same, with its refusal beside it, so that its author reads the refusal and not an error at every
/// name of the context that the crate's other blocks read: rustc took more than twenty minutes over
/// those of a context of 150 commands before it ended.
pub fn expand(context: BoundedContext) -> syn::Result<TokenStream> {
    let too_large = most_commands(&context).err();
    let mut out = expand_whole(context)?;
    if let Some(refusal) = too_large {
        out.extend(refusal.to_compile_error());
    }
    Ok(out)
}

fn expand_whole(context: BoundedContext) -> syn::Result<TokenStream> {
    context.documented()?;
    let name = &context.name;
    // Each name once: the fields of the context (tables, lists of keys, aggregates alone), the
    // actors, the commands, the actors of each command, the requests, what is awaited, the
    // aggregates of `policies` and the events of each, and the invariants.
    once(
        context
            .tables
            .iter()
            .flat_map(|t| std::iter::once(&t.name).chain(t.list.iter())),
        &format!("the fields of `{name}`"),
    )?;
    once(context.actors.iter().map(|a| &a.name), "`actors`")?;
    once(context.commands.iter().map(|a| &a.name), "`commands`")?;
    for routed in &context.commands {
        if let SentBy::Listed(listed) = &routed.sent_by {
            once(
                listed.iter().map(|(actor, _)| actor),
                &format!("`sent by` of `{}`", routed.name),
            )?;
        }
        permit_of(&context, routed)?;
    }
    once(context.requests.iter().map(|r| &r.name), "`requests`")?;
    answers_of_context(&context)?;
    once(context.waiting.iter().map(|w| &w.name), "`waiting`")?;
    for wait in &context.waiting {
        wait_of_context(&context, wait)?;
    }
    for idle in &context.idle {
        idle_of_context(&context, idle)?;
    }
    once(context.policies.iter().map(|p| &p.aggregate), "`policies`")?;
    for group in &context.policies {
        let mut seen: Vec<(&Ident, &Ident)> = Vec::new();
        for (command, event, _, _) in &group.rows {
            if seen.iter().any(|(c, o)| *c == command && *o == event) {
                return Err(syn::Error::new(
                    event.span(),
                    format!(
                        "`{command}::{event}` is written twice in `policies` of `{}`: write \
                         each once, with everything it issues",
                        group.aggregate
                    ),
                ));
            }
            seen.push((command, event));
        }
    }
    once(context.invariants.iter().map(|i| &i.name), "`invariants`")?;
    let working = crate::names::working_of(name);
    let port = crate::names::port_of(name);
    let in_memory = crate::names::in_memory_of(name);
    // The names the context's port reads and writes each table by.
    let port_names = crate::port::names(&context.tables);
    // The names the block writes beside the author's text, which the author's text does not
    // read: its own, so that a table, a key, a field or a binding of the author's spelled the same
    // neither reads one nor hides one. What the author's text reads are the names it writes
    // itself (a table, the key a command or a row of `policies` names, what a pattern binds) and
    // `command` in a fact.
    let the_id = crate::fields::own("id");
    let the_command = crate::fields::own("command");
    let the_routed = crate::fields::own("routed");
    let the_actor = crate::fields::own("actor");
    let the_happened = crate::fields::own("happened");
    let the_example = crate::fields::own("example");
    let the_found = crate::fields::own("found");
    let the_rows = crate::fields::own("rows");
    let the_result = crate::fields::own("result");
    // What an invariant may read: each table, each aggregate alone, each list of keys.
    let table_names: Vec<Ident> = context
        .tables
        .iter()
        .flat_map(|t| std::iter::once(t.name.clone()).chain(t.list.clone()))
        .collect();
    let table_of = |table: &Ident| -> syn::Result<&Table> {
        context
            .tables
            .iter()
            .find(|t| t.name == *table)
            .ok_or_else(|| {
                syn::Error::new(
                    table.span(),
                    format!("`{table}` is not a table of `{name}`"),
                )
            })
    };
    let externals: Vec<&CommandDecl> = context
        .commands
        .iter()
        .filter(|a| a.kind == Kind::External)
        .collect();
    let internals: Vec<&CommandDecl> = context
        .commands
        .iter()
        .filter(|a| a.kind == Kind::Internal)
        .collect();
    if externals.is_empty() {
        return Err(syn::Error::new(
            name.span(),
            format!(
                "`{name}` routes no external command in `commands`: a bounded context holds at \
                 least one external command, which an actor sends and which starts every chain; \
                 route the `command!` the context carries out, `external <Command>(id) on \
                 <table>, sent by <actor>, facts: <condition or none>, shown by <scenario>;`"
            ),
        ));
    }
    // What a row issues at once is an internal command, and what it puts off an external one:
    // said at the row, before a cycle through it is.
    for group in &context.policies {
        for (_, _, _, thens) in &group.rows {
            for then in thens {
                let Some((issued, _, _)) = then.command() else {
                    continue;
                };
                if let Some(declared) = context.commands.iter().find(|c| c.name == *issued) {
                    issued_of_its_kind(then, declared)?;
                }
            }
        }
    }
    let weights = weights(&context)?;
    tied_where_joined(&context)?;

    let docs = &context.docs;
    let actors = context.actors.iter().map(|actor| {
        let (docs, name) = (&actor.docs, &actor.name);
        match &actor.carries {
            Some(carried) => quote! { #(#docs)* #name(#carried) },
            None => quote! { #(#docs)* #name },
        }
    });
    // A command with its key holds the key of its aggregate and the command, or the command alone
    // on an aggregate alone.
    let command_variant = |a: &CommandDecl| {
        let routed = &a.name;
        match a.keyed() {
            Some((_, key)) => quote! { #routed(#key, #routed) },
            None => quote! { #routed(#routed) },
        }
    };
    let external_variants = externals.iter().map(|a| command_variant(a));
    let kind_variants = externals.iter().map(|a| &a.name);
    // A case of `Rejection` for each external command, holding the error of its own decision
    // (`NoError` for a command of `errors: none`, which is never made): a block sees only its own
    // text, so this one names the error by the command's `Decider`.
    let rejection_variants = externals.iter().map(|a| {
        let routed = &a.name;
        let doc = format!(" `{routed}` rejected by its own decision, with its error.");
        quote_spanned! {routed.span()=>
            #[doc = #doc]
            #routed(<#routed as ::trustbelt_domain::decider::Decider>::Error)
        }
    });
    let internal_name = crate::names::fixed(crate::names::INTERNAL);
    let internal_variants = internals.iter().map(|a| command_variant(a));
    let internal_type = if internals.is_empty() {
        quote! {
            /// What only a reaction issues, inside a chain: nothing in this context, which routes no
            /// internal command. No policy issues it, and `step` rejects it.
            #[derive(Debug, PartialEq, Eq)]
            pub struct #internal_name;
        }
    } else {
        quote! {
            /// What only a reaction issues, inside a chain.
            #[derive(Debug, PartialEq, Eq)]
            pub enum #internal_name { #(#internal_variants),* }
        }
    };
    let happened_variants = context.tables.iter().map(|t| {
        let aggregate = &t.aggregate;
        let event = crate::names::event_of(aggregate);
        match &t.key {
            Some(key) => quote! { #aggregate(#key, #event) },
            None => quote! { #aggregate(#event) },
        }
    });
    let mut happens = Vec::new();
    let mut seen = Vec::new();
    for t in &context.tables {
        let aggregate = &t.aggregate;
        let event = crate::names::event_of(aggregate);
        let Some(key) = &t.key else {
            // An aggregate alone is named by nothing: what happens to it is its event alone.
            happens.push(quote! {
                impl ::trustbelt_domain::table::Happens<(), #event> for DomainEvent {
                    open spec fn of(_key: (), event: #event) -> Self {
                        DomainEvent::#aggregate(event)
                    }

                    fn made(_key: (), event: #event) -> (happened: Self) {
                        DomainEvent::#aggregate(event)
                    }
                }
            });
            continue;
        };
        let pair = format!("{} {}", quote! { #key }, event);
        if seen.contains(&pair) {
            return Err(syn::Error::new(
                t.name.span(),
                "two tables hold the same aggregate under the same key",
            ));
        }
        seen.push(pair);
        happens.push(quote! {
            impl ::trustbelt_domain::table::Happens<#key, #event> for DomainEvent {
                open spec fn of(key: #key, event: #event) -> Self {
                    DomainEvent::#aggregate(key, event)
                }

                fn made(key: #key, event: #event) -> (happened: Self) {
                    DomainEvent::#aggregate(key, event)
                }
            }
        });
    }
    let requests = context.requests.iter().map(|request| {
        let (d, r) = (&request.docs, &request.name);
        let types = types_list(&request.types);
        quote! { #(#d)* #r #types }
    });
    let waiting_variants: Vec<TokenStream> = context
        .waiting
        .iter()
        .map(|wait| {
            let (d, w) = (&wait.docs, &wait.name);
            let types = types_list(&wait.types);
            quote! { #(#d)* #w #types }
        })
        .collect();
    let awaited = crate::names::fixed(crate::names::AWAITED);
    let awaited_enum = if waiting_variants.is_empty() {
        quote! {
            /// What an actor may still wait for: nothing in this context.
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub struct #awaited;
        }
    } else {
        quote! {
            /// What the actor of a command may still wait for.
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum #awaited { #(#waiting_variants),* }
        }
    };
    let context_fields = context.tables.iter().map(|t| {
        let (docs, table, aggregate) = (&t.docs, &t.name, &t.aggregate);
        match (&t.key, &t.list) {
            (Some(key), Some(list)) => {
                let doc = format!(
                    " The keys of `{table}`, each once, in the order their aggregates were created."
                );
                quote! { #(#docs)* pub #table: ::vstd::prelude::Map<#key, #aggregate>, #[doc = #doc] pub #list: ::vstd::prelude::Seq<#key> }
            }
            (Some(key), None) => quote! { #(#docs)* pub #table: ::vstd::prelude::Map<#key, #aggregate> },
            (None, _) => quote! { #(#docs)* pub #table: #aggregate },
        }
    });
    // How one thing that happened is applied to the context: its event to the aggregate it names,
    // by that aggregate's `evolved`, the list of a table's keys given back by the events of its
    // table, and nothing else changed.
    let the_event = crate::fields::own("event");
    // Each arm a formula of the context of its own, so that Verus reads the context one event
    // leaves only where it is that event.
    let mut applied_fns = Vec::new();
    let mut applied_lemmas: Vec<Ident> = Vec::new();
    let applied_arms: Vec<TokenStream> = context.tables.iter().map(|t| {
        let (table, aggregate) = (&t.name, &t.aggregate);
        let event_type = crate::names::event_of(aggregate);
        let function = Ident::new(&format!("applied_to_{table}"), table.span());
        let doc = format!(" An event of `{aggregate}` applied to the context: its arm of `applied`.");
        let (parameters, arguments, pattern, body) = match (&t.key, &t.list) {
            (Some(key), Some(list)) => (
                quote! { #the_id: #key, #the_event: #event_type },
                quote! { #the_id, #the_event },
                quote! { DomainEvent::#aggregate(#the_id, #the_event) },
                quote! {
                    #name {
                        #table: ::trustbelt_domain::context::applied_in(self.#table, #the_id, #the_event),
                        #list: ::trustbelt_domain::context::listed_after(self.#list, self.#table, #the_id),
                        ..self
                    }
                },
            ),
            (Some(key), None) => (
                quote! { #the_id: #key, #the_event: #event_type },
                quote! { #the_id, #the_event },
                quote! { DomainEvent::#aggregate(#the_id, #the_event) },
                quote! {
                    #name {
                        #table: ::trustbelt_domain::context::applied_in(self.#table, #the_id, #the_event),
                        ..self
                    }
                },
            ),
            (None, _) => (
                quote! { #the_event: #event_type },
                quote! { #the_event },
                quote! { DomainEvent::#aggregate(#the_event) },
                quote! {
                    #name {
                        #table: <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::evolved(self.#table, #the_event),
                        ..self
                    }
                },
            ),
        };
        let lemma = Ident::new(&format!("lemma_applied_to_{table}"), table.span());
        let lemma_doc = format!(
            " An event of `{aggregate}` applied to the context, read where the event is of \
             `{aggregate}` (`{GROUP}`)."
        );
        applied_fns.push(quote! {
            #[doc = #doc]
            pub open spec fn #function(self, #parameters) -> #name {
                #body
            }

            #[doc = #lemma_doc]
            pub broadcast proof fn #lemma(self, #parameters)
                ensures
                    #[trigger] <#name as ::trustbelt_domain::context::BoundedContext>::applied(self, #pattern)
                        == self.#function(#arguments),
            {
            }
        });
        applied_lemmas.push(lemma);
        quote! { #pattern => self.#function(#arguments) }
    }).collect();
    // The invariants.
    // The name of the context in an invariant is the block's own, which the author's text cannot
    // name: a binding of the author's called `context` does not take its place.
    let the_context = Ident::new("context", Span::mixed_site());
    let mut invariants = Vec::new();
    let mut invariants_over_tables = Vec::new();
    let mut invariant_names = Vec::new();
    // The type of each field of the context an invariant may read.
    let table_types: Vec<(Ident, TokenStream)> = context
        .tables
        .iter()
        .flat_map(|t| {
            let aggregate = &t.aggregate;
            match &t.key {
                Some(key) => {
                    let mut fields = vec![(
                        t.name.clone(),
                        quote! { ::vstd::prelude::Map<#key, #aggregate> },
                    )];
                    if let Some(list) = &t.list {
                        fields.push((list.clone(), quote! { ::vstd::prelude::Seq<#key> }));
                    }
                    fields
                }
                None => vec![(t.name.clone(), quote! { #aggregate })],
            }
        })
        .collect();
    for Invariant {
        docs,
        name: invariant,
        formula: written,
        ..
    } in &context.invariants
    {
        let body = &invariant_read(written, &context.tables)?;
        // The invariant as a formula of the tables it reads alone, a function of the context's
        // type, and of the context, which reads those tables out of it: so that where a step does
        // not change a table an invariant reads, the invariant of the context after it is the
        // same term as before, and Verus has nothing to prove of it.
        let read = crate::formula::tables_read(body, &table_names);
        let over = formula(&crate::formula::over_tables(body, &table_names));
        let parameters = read.iter().map(|table| {
            let parameter = crate::fields::own(&table.to_string());
            let held = &table_types
                .iter()
                .find(|(name, _)| name == table)
                .expect("every table an invariant reads is a field of the context")
                .1;
            quote! { #parameter: #held }
        });
        let arguments = read.iter().map(|table| quote! { #the_context.#table });
        let doc = format!(
            " `{invariant}`, over the fields of the context it reads: {}.",
            read.iter()
                .map(|table| format!("`{table}`"))
                .collect::<Vec<_>>()
                .join(", ")
        );
        invariants.push(quote_spanned! {invariant.span()=>
            #(#docs)*
            pub open spec fn #invariant(#the_context: #name) -> bool {
                #name::#invariant(#(#arguments),*)
            }
        });
        invariants_over_tables.push(quote_spanned! {invariant.span()=>
            #[doc = #doc]
            pub open spec fn #invariant(#(#parameters),*) -> bool {
                #over
            }
        });
        invariant_names.push(invariant.clone());
    }
    // Every aggregate consistent, and the list of each table that has one holding every key of
    // its table, once.
    let steady = context.tables.iter().map(|t| {
        let (table, aggregate) = (&t.name, &t.aggregate);
        match (&t.key, &t.list) {
            (Some(_), Some(list)) => quote! {
                ::trustbelt_domain::context::each_consistent(self.#table)
                    && ::trustbelt_domain::context::listed_once(self.#table, self.#list)
            },
            (Some(_), None) => quote! { ::trustbelt_domain::context::each_consistent(self.#table) },
            (None, _) => {
                quote! { <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::consistent(&self.#table) }
            }
        }
    });

    // Each command: its step as a formula and as code.
    let mut steps = Vec::new();
    let mut applies: Vec<(Ident, Ident, TokenStream)> = Vec::new();
    let mut no_internal_apply: Option<TokenStream> = None;
    let mut apply_fns = Vec::new();
    let mut step_fns = Vec::new();
    let mut weight_arms = Vec::new();
    let mut meets = Vec::new();
    // Each command with the pattern of its arm, which is also its value, the parameters and the
    // arguments of a lemma about it (the key and the command, or the command alone), and the
    // frame's lemma of its step on its table.
    let mut routes: Vec<(
        &CommandDecl,
        TokenStream,
        TokenStream,
        TokenStream,
        TokenStream,
    )> = Vec::new();
    for routed in &context.commands {
        let table = table_of(&routed.table)?;
        let (command_name, aggregate) = (&routed.name, &table.aggregate);
        let table_name = &table.name;
        // How the working set reads the command's aggregate: what it wrote, or else the port.
        let seen = &port_names[context
            .tables
            .iter()
            .position(|t| t.name == table.name)
            .expect("the command's table is a table of the context")]
        .seen;
        let command_path = match routed.kind {
            Kind::External => quote_spanned! {command_name.span()=> External::#command_name },
            Kind::Internal => quote_spanned! {command_name.span()=> Internal::#command_name },
        };
        let wrap = |inner: TokenStream| match routed.kind {
            Kind::External => {
                quote_spanned! {command_name.span()=> ::trustbelt_domain::context::Routed::External(#inner) }
            }
            Kind::Internal => {
                quote_spanned! {command_name.span()=> ::trustbelt_domain::context::Routed::Internal(#inner) }
            }
        };
        let Some(key) = &table.key else {
            // A command on an aggregate alone: its decider on that aggregate, and the aggregate's
            // events.
            if routed.key.is_some() {
                return Err(syn::Error::new(
                    command_name.span(),
                    format!(
                        "`{}` is an aggregate alone, named by no key: write `{command_name} on {}`",
                        table.name, table.name
                    ),
                ));
            }
            if routed.creates {
                return Err(syn::Error::new(
                    command_name.span(),
                    format!(
                        "`{}` is an aggregate alone, there from the start: a command changes it (`on`)",
                        table.name
                    ),
                ));
            }
            let pattern = wrap(quote! { #command_path(#the_command) });
            routes.push((
                routed,
                pattern.clone(),
                quote! { #the_command: #command_name },
                quote! { #the_command },
                quote! { ::trustbelt_domain::context::lemma_handled_alone::<#command_name, DomainEvent>(self.#table_name, #the_command); },
            ));
            let at_command = crate::fields::own_at("command", command_name.span());
            // Why the command is refused: the error of its own decision, given out by its case of
            // `Rejection`; for an internal command, the frame's `ChainRejected`.
            let the_error = crate::fields::own("error");
            let (refused_alone, rejected_alone) = match routed.kind {
                Kind::External => (
                    quote_spanned! {command_name.span()=>
                        Rejection::#command_name(::trustbelt_domain::context::refused_alone::<#command_name>(self.#table_name, #at_command))
                    },
                    quote_spanned! {command_name.span()=> Rejection::#command_name(#the_error) },
                ),
                Kind::Internal => (
                    quote_spanned! {command_name.span()=> Rejection::ChainRejected },
                    quote_spanned! {command_name.span()=> Rejection::ChainRejected },
                ),
            };
            let (function, arm) = step_one(
                name,
                routed,
                &pattern,
                (
                    &quote! { #the_command: #command_name },
                    &quote! { #the_command },
                ),
                &quote_spanned! {command_name.span()=>
                    match ::trustbelt_domain::context::handled_alone::<#command_name, DomainEvent>(self.#table_name, #at_command) {
                        Some((#table_name, #the_happened)) => Ok((#name { #table_name, ..self }, #the_happened)),
                        None => Err(#refused_alone),
                    }
                },
            );
            step_fns.push(function);
            steps.push(arm);
            let (function, arm) = apply_one(
                name,
                routed,
                &pattern,
                (
                    &quote! { #the_command: #command_name },
                    &quote! { #the_command },
                ),
                &quote_spanned! {command_name.span()=>
                    let mut #table_name = Self::#seen(&mut self.port, &self.#table_name);
                    match ::trustbelt_domain::table::handle_alone::<#command_name, DomainEvent>(&mut #table_name, &#at_command) {
                        Ok(happened) => {
                            if happened.is_some() {
                                self.#table_name = Some(#table_name);
                            }
                            Ok(happened)
                        }
                        Err(#the_error) => Err(#rejected_alone),
                    }
                },
            );
            apply_fns.push(function);
            applies.push((table_name.clone(), routed.name.clone(), arm));
            if routed.kind == Kind::External {
                // The aggregate alone, which the command always meets: it is there from the start
                // and named by no key, so `Meets` names it by `()`.
                let only = only_arm(name);
                meets.push(quote_spanned! {command_name.span()=>
                    impl ::trustbelt_domain::context::Meets<#command_name> for #name {
                        type Key = ();

                        open spec fn routed(_key: (), #the_command: #command_name) -> External {
                            External::#command_name(#the_command)
                        }

                        /// The aggregate this command decides on: the aggregate alone, which is
                        /// there from the start.
                        open spec fn meets(self, _key: ()) -> Option<#aggregate> {
                            Some(self.#table_name)
                        }

                        proof fn step_decides_on_what_it_meets(self, _key: (), #the_command: #command_name) {
                            #only
                        }
                    }
                });
            }
            let weight = proc_macro2::Literal::u64_unsuffixed(weights[&command_name.to_string()]);
            let ignoring = wrap(quote! { #command_path(_) });
            weight_arms.push(quote! { #ignoring => #weight });
            continue;
        };
        if routed.key.is_none() {
            return Err(syn::Error::new(
                command_name.span(),
                format!(
                    "`{command_name}` changes an aggregate of the table `{}`, and names the name \
                     its key is bound to: `{command_name}(id)`",
                    table.name,
                ),
            ));
        }
        let pattern = wrap(quote! { #command_path(#the_id, #the_command) });
        let (model, lemma, code) = if routed.creates {
            (
                quote! { ::trustbelt_domain::context::created_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command) },
                quote! { ::trustbelt_domain::context::lemma_created_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command); },
                quote! { ::trustbelt_domain::table::create_in::<#key, #command_name, DomainEvent>(&mut self.#table_name, Ghost(self.port.shows().#table_name), #the_id, #the_found, &#the_command) },
            )
        } else {
            (
                quote! { ::trustbelt_domain::context::handled_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command) },
                quote! { ::trustbelt_domain::context::lemma_handled_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #the_command); },
                quote! { ::trustbelt_domain::table::handle_in::<#key, #command_name, DomainEvent>(&mut self.#table_name, Ghost(self.port.shows().#table_name), #the_id, #the_found, &#the_command) },
            )
        };
        // An aggregate created in a listed table puts its key at the end of the list; a creation
        // that decides nothing stores nothing and lists nothing. The unit of work shows the list
        // from its writes (`table::listed_through`): one write more, the frame's lemma says what.
        let listed = match (&table.list, routed.creates) {
            (Some(list), true) => quote! {
                #list: if #table_name.contains_key(#the_id) { self.#list.push(#the_id) } else { self.#list },
            },
            (Some(_), false) | (None, true) | (None, false) => quote! {},
        };
        let (rows_before, listing) = match &table.list {
            Some(list) => (
                quote! { let ghost #the_rows = self.#table_name.rows@; },
                quote! {
                    proof {
                        ::trustbelt_domain::table::lemma_one_write_more(
                            self.port.shows().#list,
                            self.port.shows().#table_name,
                            #the_rows,
                            (#the_id, self.#table_name@[#the_id]),
                        );
                    }
                },
            ),
            None => (quote! {}, quote! {}),
        };
        // Why the command is refused: no aggregate under its key, or one already there where it
        // creates, or the error of its own decision, given out by its case of `Rejection`; for an
        // internal command, the frame's `ChainRejected`.
        let the_why = crate::fields::own("why");
        let the_error = crate::fields::own("error");
        let (refused, rejected) = match routed.kind {
            Kind::External => {
                let not_handled = quote! { ::trustbelt_domain::table::NotHandled };
                let arms = quote_spanned! {command_name.span()=>
                    #not_handled::Unknown => Rejection::NotFound,
                    #not_handled::Taken => Rejection::AlreadyExists,
                    #not_handled::Rejected(#the_error) => Rejection::#command_name(#the_error),
                };
                let refusal = if routed.creates {
                    quote! { ::trustbelt_domain::context::refused_creating::<#key, #command_name>(self.#table_name, #the_id, #the_command) }
                } else {
                    quote! { ::trustbelt_domain::context::refused_in::<#key, #command_name>(self.#table_name, #the_id, #the_command) }
                };
                (
                    quote_spanned! {command_name.span()=> match #refusal { #arms } },
                    quote_spanned! {command_name.span()=> match #the_why { #arms } },
                )
            }
            Kind::Internal => (
                quote_spanned! {command_name.span()=> Rejection::ChainRejected },
                quote_spanned! {command_name.span()=> Rejection::ChainRejected },
            ),
        };
        let (function, arm) = step_one(
            name,
            routed,
            &pattern,
            (
                &quote! { #the_id: #key, #the_command: #command_name },
                &quote! { #the_id, #the_command },
            ),
            &quote_spanned! {command_name.span()=>
                match #model {
                    Some((#table_name, #the_happened)) => Ok((#name { #table_name, #listed ..self }, #the_happened)),
                    None => Err(#refused),
                }
            },
        );
        step_fns.push(function);
        steps.push(arm);
        let (function, arm) = apply_one(
            name,
            routed,
            &pattern,
            (
                &quote! { #the_id: #key, #the_command: #command_name },
                &quote! { #the_id, #the_command },
            ),
            &quote_spanned! {command_name.span()=>
                let #the_found = Self::#seen(&mut self.port, &self.#table_name, #the_id);
                #rows_before
                let #the_result = #code;
                #listing
                match #the_result {
                    Ok(happened) => Ok(happened),
                    Err(#the_why) => Err(#rejected),
                }
            },
        );
        apply_fns.push(function);
        applies.push((table_name.clone(), routed.name.clone(), arm));
        routes.push((
            routed,
            pattern.clone(),
            quote! { #the_id: #key, #the_command: #command_name },
            quote! { #the_id, #the_command },
            lemma.clone(),
        ));
        if routed.kind == Kind::External {
            // The aggregate the command decides on, so that a scenario can name its error, and the
            // frame's obligation that `step` decides the command on it, which Verus proves
            // against the arm of `step` above.
            let met = if routed.creates {
                quote! { ::trustbelt_domain::context::free_in(self.#table_name, #the_id) }
            } else {
                quote! { ::trustbelt_domain::context::held_in(self.#table_name, #the_id) }
            };
            let only = only_arm(name);
            meets.push(quote_spanned! {command_name.span()=>
                impl ::trustbelt_domain::context::Meets<#command_name> for #name {
                    type Key = #key;

                    open spec fn routed(#the_id: #key, #the_command: #command_name) -> External {
                        External::#command_name(#the_id, #the_command)
                    }

                    /// The aggregate this command decides on, under the key it is sent with:
                    /// `None` where the command is rejected before it is decided.
                    open spec fn meets(self, #the_id: #key) -> Option<#aggregate> {
                        #met
                    }

                    proof fn step_decides_on_what_it_meets(self, #the_id: #key, #the_command: #command_name) {
                        #only
                    }
                }
            });
        }
        let weight = proc_macro2::Literal::u64_unsuffixed(weights[&command_name.to_string()]);
        let ignoring = wrap(quote! { #command_path(_, _) });
        weight_arms.push(quote! { #ignoring => #weight });
    }

    // A context that routes no internal command holds a type of that kind all the same, since
    // the frame names one and Verus takes no enum without a variant: the unit `Internal`, which
    // no row of `policies` issues, and which `step` rejects.
    let no_internal = internals.is_empty();
    if no_internal {
        let routed = quote! { ::trustbelt_domain::context::Routed::Internal(Internal) };
        steps.push(quote! { #routed => Err(Rejection::ChainRejected) });
        no_internal_apply = Some(quote! { #routed => Err(Rejection::ChainRejected) });
        weight_arms.push(quote! { #routed => 0 });
    }

    // The policy of each event.
    let mut reactions = Vec::new();
    let mut reacts = Vec::new();
    let mut react_fns = Vec::new();
    let mut reaction_fns = Vec::new();
    let mut reaction_lemmas = Vec::new();
    let mut put_off_fns = Vec::new();
    let mut put_off_arms = Vec::new();
    let mut several_arms = Vec::new();
    let mut at_once_arms = Vec::new();
    for group in &context.policies {
        let Some(held) = context
            .tables
            .iter()
            .find(|t| t.aggregate == group.aggregate)
        else {
            return Err(syn::Error::new(
                group.aggregate.span(),
                format!(
                    "no table of `{name}` holds `{}`, so no event of it reaches these rows: \
                     `policies` has a group for each aggregate a table holds, one of {}, as \
                     `{}(id) {{ .. }}`; or hold `{}` in a table, `{}: {} by <key>,`",
                    group.aggregate,
                    context
                        .tables
                        .iter()
                        .map(|t| format!("`{}`", t.aggregate))
                        .collect::<Vec<_>>()
                        .join(", "),
                    context
                        .tables
                        .first()
                        .map_or("Order".to_string(), |t| t.aggregate.to_string()),
                    group.aggregate,
                    group.aggregate.to_string().to_lowercase(),
                    group.aggregate
                ),
            ));
        };
        match (&held.key, &group.key) {
            (Some(_), Some(_)) | (None, None) => {}
            (Some(_), None) => {
                return Err(syn::Error::new(
                    group.aggregate.span(),
                    format!(
                        "name the key of `{}`, which a table holds by key: `{}(id) {{ .. }}`",
                        group.aggregate, group.aggregate
                    ),
                ));
            }
            (None, Some(key)) => {
                return Err(syn::Error::new(
                    key.span(),
                    format!(
                        "`{}` is an aggregate alone, named by no key: write `{} {{ .. }}`",
                        group.aggregate, group.aggregate
                    ),
                ));
            }
        }
        // Each command issued names a key where its aggregate has one, and none on an aggregate
        // alone.
        for (_, _, _, thens) in &group.rows {
            for then in thens.iter().map(Then::inner) {
                let (routed, key) = match then {
                    Then::Now(routed, key, _)
                    | Then::Attempt(routed, key, _)
                    | Then::Later(routed, key, _, _) => (routed, key),
                    Then::Each(_) => continue,
                    Then::Outside(request, arguments) => {
                        issued_request(&context, request, arguments)?;
                        continue;
                    }
                };
                let Some(declared) = context.commands.iter().find(|a| a.name == *routed) else {
                    let of_kind = |kind: Kind| {
                        let names: Vec<String> = context
                            .commands
                            .iter()
                            .filter(|a| a.kind == kind)
                            .map(|a| format!("`{}`", a.name))
                            .collect();
                        if names.is_empty() {
                            "it declares none".to_string()
                        } else {
                            names.join(", ")
                        }
                    };
                    let (word, kind, which, declared) = match then {
                        Then::Later(..) => (
                            "later",
                            Kind::External,
                            "external",
                            format!(
                                "external {routed}(id) on <table>, sent by <actor>, facts: none, \
                                 shown by <scenario>;"
                            ),
                        ),
                        Then::Now(..) | Then::Each(..) => (
                            "now",
                            Kind::Internal,
                            "internal",
                            format!("internal {routed}(id) on <table>;"),
                        ),
                        Then::Attempt(..) | Then::Outside(..) => (
                            "attempt",
                            Kind::Internal,
                            "internal",
                            format!("internal {routed}(id) on <table>;"),
                        ),
                    };
                    return Err(syn::Error::new(
                        routed.span(),
                        format!(
                            "`{routed}` is not a command of `{name}`: `{word}` names one of its \
                             {which} commands ({}), or declare it in `commands`, `{declared}`",
                            of_kind(kind)
                        ),
                    ));
                };
                issued_of_its_kind(then, declared)?;
                match (&declared.key, key) {
                    (Some(_), Some(_)) | (None, None) => {}
                    (Some(_), None) => {
                        return Err(syn::Error::new(
                            routed.span(),
                            format!(
                                "name the key of the aggregate `{routed}` changes: `{routed}(key) {{ .. }}`"
                            ),
                        ));
                    }
                    (None, Some(key)) => {
                        return Err(syn::Error::new_spanned(
                            key,
                            format!(
                                "`{routed}` changes an aggregate alone, named by no key: write `{routed} {{ .. }}`"
                            ),
                        ));
                    }
                }
            }
        }
        // A row binds the key of its aggregate and the fields of its event, each to a name of its
        // own.
        for (_, event, fields, _) in &group.rows {
            if fields.is_empty() {
                continue;
            }
            let pattern =
                syn::parse::Parser::parse2(syn::Pat::parse_single, quote! { #event #fields })?;
            let mut seen: Vec<Ident> = group.key.iter().cloned().collect();
            crate::fields::binds(&mut seen, &pattern)?;
        }
        let aggregate = &group.aggregate;
        let aggregate_event = crate::names::event_of(aggregate);
        // The code of the policies of this aggregate's events, a function of the working set of
        // its own, so that Verus proves the rows of each aggregate alone.
        let mut group_reacts = Vec::new();
        let mut group_reactions = Vec::new();
        let mut key_used = false;
        for (command, event, fields, thens) in &group.rows {
            let event_type = crate::names::event_of(command);
            let pattern = row_fields(fields);
            let used: TokenStream = thens.iter().map(Then::tokens).collect();
            if let Some(key) = &group.key {
                key_used |= uses(&used, key);
            }
            // The fixed things of the row in stretches, and what each `each` issues for its list,
            // joined in the row's order.
            let eaches = thens.iter().filter(|t| matches!(t, Then::Each(..))).count();
            let (formula, code) = row_written(thens);
            group_reactions.push(quote_spanned! {event.span()=>
                #aggregate_event::#command(#event_type::#event #pattern) => #formula
            });
            // Anything but one command now, first and alone: a scenario walks what follows it
            // thing by thing, as many as there are; for each `each`, as many as a list holds.
            let at_once = thens
                .iter()
                .filter(|t| matches!(t.inner(), Then::Now(..) | Then::Attempt(..)))
                .count();
            let line = eaches == 0 && at_once == 1 && matches!(thens.first(), Some(Then::Now(..)));
            let one_by_one = proc_macro2::Literal::usize_unsuffixed(if eaches > 0 {
                thens.len() - eaches + eaches * crate::value_objects::LIST_CAPACITY as usize
            } else if at_once > 0 && !line {
                thens.len()
            } else {
                0
            });
            let any = match &group.key {
                Some(_) => quote_spanned! {event.span()=>
                    DomainEvent::#aggregate(_, #aggregate_event::#command(#event_type::#event { .. }))
                },
                None => quote_spanned! {event.span()=>
                    DomainEvent::#aggregate(#aggregate_event::#command(#event_type::#event { .. }))
                },
            };
            several_arms.push(quote_spanned! {event.span()=> #any => #one_by_one });
            let leads_on = eaches > 0 || at_once > 0;
            at_once_arms.push(quote_spanned! {event.span()=> #any => #leads_on });
            group_reacts.push(quote_spanned! {event.span()=>
                #aggregate_event::#command(#event_type::#event #pattern) => #code
            });
        }
        let function = Ident::new(&format!("react_{}", snake(aggregate)), aggregate.span());
        let doc = format!(" `Working::react` for an event of `{aggregate}`.");
        let the_event = crate::fields::own_at("event", aggregate.span());
        let then_type = quote! { ::trustbelt_domain::policy::Then<Internal, External, Request> };
        let same = extensionally_equal();
        // The key bears the name the rows read it by, or one of the block's own where none does,
        // which the code then leaves unused.
        let (parameters, happened, arm) = match (&group.key, &held.key) {
            (Some(key), Some(key_type)) => {
                let named = if key_used {
                    key.clone()
                } else {
                    crate::fields::own_at("_key", aggregate.span())
                };
                (
                    quote! { #named: #key_type, #the_event: #aggregate_event },
                    quote! { DomainEvent::#aggregate(#named, #the_event) },
                    quote_spanned! {aggregate.span()=>
                        DomainEvent::#aggregate(#named, #the_event) => Self::#function(#named, #the_event)
                    },
                )
            }
            _ => (
                quote! { #the_event: #aggregate_event },
                quote! { DomainEvent::#aggregate(#the_event) },
                quote_spanned! {aggregate.span()=>
                    DomainEvent::#aggregate(#the_event) => Self::#function(#the_event)
                },
            ),
        };
        // The policies of this aggregate's events as a formula of their own, and the lemma that
        // gives them where the event is of this aggregate, so that Verus reads the rows of one
        // aggregate where its event happened, and the rows of no other.
        let formula_fn = Ident::new(
            &format!("reaction_of_{}", snake(aggregate)),
            aggregate.span(),
        );
        let formula_lemma = Ident::new(
            &format!("lemma_reaction_of_{}", snake(aggregate)),
            aggregate.span(),
        );
        let arguments = match &group.key {
            Some(key) if key_used => quote! { #key, #the_event },
            Some(_) => {
                let unused = crate::fields::own_at("_key", aggregate.span());
                quote! { #unused, #the_event }
            }
            None => quote! { #the_event },
        };
        let formula_doc =
            format!(" The policies of the events of `{aggregate}`: its arm of `reaction`.");
        let lemma_doc = format!(
            " The policies of the events of `{aggregate}` read, where an event of `{aggregate}` \
             happened (`{GROUP}`)."
        );
        reaction_fns.push(quote_spanned! {aggregate.span()=>
            #[doc = #formula_doc]
            pub open spec fn #formula_fn(#parameters) -> ::vstd::prelude::Seq<#then_type> {
                match #the_event { #(#group_reactions,)* }
            }

            #[doc = #lemma_doc]
            pub broadcast proof fn #formula_lemma(#parameters)
                ensures
                    #[trigger] <#name as ::trustbelt_domain::context::BoundedContext>::reaction(#happened)
                        == #name::#formula_fn(#arguments),
            {
            }
        });
        reaction_lemmas.push(formula_lemma.clone());
        // `Chained::put_off_commands_carry_no_facts` for the events of this aggregate.
        let put_off_lemma = Ident::new(
            &format!("lemma_{}_puts_off_no_facts", snake(aggregate)),
            aggregate.span(),
        );
        let put_off_doc =
            format!(" `Chained::put_off_commands_carry_no_facts` for the events of `{aggregate}`.");
        let the_index = crate::fields::own("index");
        let only = only_arm(name);
        let reaction_here =
            quote! { <#name as ::trustbelt_domain::context::BoundedContext>::reaction(#happened) };
        put_off_fns.push(quote_spanned! {aggregate.span()=>
            #[doc = #put_off_doc]
            proof fn #put_off_lemma(self, #parameters, #the_index: ::vstd::prelude::int)
                requires
                    0 <= #the_index < #reaction_here.len(),
                ensures
                    ::trustbelt_domain::context::fits(self, #reaction_here[#the_index]),
            {
                #only
            }
        });
        put_off_arms.push(quote_spanned! {aggregate.span()=>
            DomainEvent::#aggregate(#arguments) => { self.#put_off_lemma(#arguments, index); }
        });
        let reaction_arm = match &group.key {
            Some(_) => quote_spanned! {aggregate.span()=>
                DomainEvent::#aggregate(#arguments) => #name::#formula_fn(#arguments)
            },
            None => quote_spanned! {aggregate.span()=>
                DomainEvent::#aggregate(#the_event) => #name::#formula_fn(#the_event)
            },
        };
        reactions.push(reaction_arm);
        react_fns.push(quote_spanned! {aggregate.span()=>
            #[doc = #doc]
            fn #function(#parameters) -> (then: Vec<#then_type>)
                ensures
                    then@ #same <#name as ::trustbelt_domain::context::BoundedContext>::reaction(#happened),
            {
                hide(<#name as ::trustbelt_domain::context::BoundedContext>::reaction);
                broadcast use #name::#formula_lemma;
                match #the_event { #(#group_reacts,)* }
            }
        });
        reacts.push(arm);
    }
    let policies_span = context
        .policies
        .first()
        .map_or(name.span(), |f| f.aggregate.span());

    // The fact each external command carries, as `truthful` and as `checks`; a command put off
    // carries none.
    let readable: Vec<crate::fact::Readable<'_>> = context
        .tables
        .iter()
        .zip(port_names.iter())
        .map(|(t, named)| crate::fact::Readable {
            name: &t.name,
            aggregate: &t.aggregate,
            key: t.key.as_ref(),
            read: named.read.clone(),
            singular: named.singular.clone(),
            across: None,
        })
        .collect();
    let mut truthful = Vec::new();
    let mut checks = Vec::new();
    let mut fact_checks = Vec::new();
    // The questions each fact asks of a whole table, by command, which the port names.
    let mut asked: Vec<(Ident, Vec<crate::fact::Question>)> = Vec::new();
    for routed in &externals {
        let command_name = &routed.name;
        let ignored = ignored(routed);
        match &routed.facts {
            None => {
                truthful.push(
                    quote_spanned! {command_name.span()=> External::#command_name #ignored => true },
                );
                checks.push(
                    quote_spanned! {command_name.span()=> External::#command_name #ignored => true },
                );
            }
            Some(fact) => {
                // The fact binds the command's key and `command`, and each walk and each read what
                // it binds: none hides another.
                let mut seen = vec![Ident::new("command", command_name.span())];
                seen.extend(routed.key.clone());
                // An aggregate alone is read by its name, which nothing the fact binds hides.
                seen.extend(
                    readable
                        .iter()
                        .filter(|t| t.key.is_none())
                        .map(|t| t.name.clone()),
                );
                crate::fact::bindings(fact, &readable, &seen)?;
                let formula = crate::fact::written(fact, &readable, Mode::Formula)?;
                let questions =
                    crate::fact::questions(command_name, routed.keyed(), fact, &readable)?;
                let (code, alone) = crate::fact::through_port(fact, &readable, &questions)?;
                asked.push((command_name.clone(), questions));
                // Each aggregate alone the code reads, read through the port once, first.
                let alone_reads = alone.iter().map(|alone| {
                    let read = &readable
                        .iter()
                        .find(|t| t.name == alone)
                        .expect("an aggregate alone of the context")
                        .read;
                    quote! { let #alone = self.port.#read(); }
                });
                let all = quote! { #fact };
                // The key, where the command names one: a command on an aggregate alone has
                // none.
                let key = routed.keyed().map(|(key_name, key_type)| {
                    if uses(&all, key_name) {
                        (quote! { #key_name }, key_type)
                    } else {
                        (quote! { _key }, key_type)
                    }
                });
                let command = if uses(&all, &Ident::new("command", Span::call_site())) {
                    quote! { command }
                } else {
                    quote! { _command }
                };
                let (held, arguments, parameters) = match &key {
                    Some((key, key_type)) => (
                        quote! { (#key, #command) },
                        quote! { #key, #command },
                        quote! { #key: #key_type, #command: #command_name },
                    ),
                    None => (
                        quote! { (#command) },
                        quote! { #command },
                        quote! { #command: #command_name },
                    ),
                };
                truthful.push(quote_spanned! {command_name.span()=> External::#command_name #held => #formula });
                // Each fact is checked in a function of its own, so that Verus proves each alone.
                let check = Ident::new(
                    &format!("checks_{}", snake(command_name)),
                    command_name.span(),
                );
                checks.push(quote_spanned! {command_name.span()=>
                    External::#command_name #held => self.#check(#arguments)
                });
                fact_checks.push(quote_spanned! {command_name.span()=>
                    /// Whether the fact the command carries is true of the context the store
                    /// showed when this unit of work was opened, read through the port's named
                    /// methods.
                    fn #check(&mut self, #parameters) -> (truthful: bool)
                        ensures
                            truthful == <#name as ::trustbelt_domain::context::BoundedContext>::truthful(
                                &<Self as ::trustbelt_domain::work::Working>::opened_on(::vstd::prelude::old(self)),
                                &External::#command_name #held,
                            ),
                            <Self as ::trustbelt_domain::work::Working>::view(final(self))
                                == <Self as ::trustbelt_domain::work::Working>::view(::vstd::prelude::old(self)),
                            <Self as ::trustbelt_domain::work::Working>::opened_on(final(self))
                                == <Self as ::trustbelt_domain::work::Working>::opened_on(::vstd::prelude::old(self)),
                    {
                        #(#alone_reads)*
                        #code
                    }
                });
            }
        }
    }
    for group in &context.policies {
        for (_, _, _, thens) in &group.rows {
            for then in thens {
                if let Then::Later(routed, _, _, _) = then
                    && let Some(declared) = externals.iter().find(|a| a.name == *routed)
                    && declared.facts.is_some()
                {
                    return Err(syn::Error::new(
                        routed.span(),
                        format!(
                            "`{routed}` carries a fact, and a command put off carries none: a fact \
                             enters only with a command an actor or the outside sends, and is \
                             checked when it is sent; put off a command of `facts: none`, or ask \
                             the outside with a request that whoever answers sends `{routed}`, as \
                             in `outside AskPayment(id)`"
                        ),
                    ));
                }
            }
        }
    }

    // How the working set reads the facts of each external command that states one: each field the
    // fact says what it equals, read from the context through the questions `checks` asks, the
    // rest of the command as it came. A fact that leaves a field free on some way through it is
    // refused, since it determines nothing there.
    let mut readings = Vec::new();
    for routed in &externals {
        let Some(fact) = &routed.facts else {
            continue;
        };
        let command_name = &routed.name;
        crate::fact::determined(fact).map_err(|(at, message)| syn::Error::new(at, message))?;
        let questions = asked
            .iter()
            .find(|(asking, _)| asking == command_name)
            .map(|(_, questions)| questions.as_slice())
            .unwrap_or_default();
        let reading = Ident::new("reading", Span::mixed_site());
        let (code, alone) = crate::fact::reading(fact, &readable, questions, &reading)?;
        let alone_reads = alone.iter().map(|alone| {
            let read = &readable
                .iter()
                .find(|t| t.name == alone)
                .expect("an aggregate alone of the context")
                .read;
            quote! { let #alone = self.port.#read(); }
        });
        let all = quote! { #fact };
        let given = Ident::new("given", Span::mixed_site());
        let read = Ident::new("read", Span::mixed_site());
        let (key_type, bound) = match routed.keyed() {
            Some((key_name, key_type)) if uses(&all, key_name) => {
                (quote! { #key_type }, quote! { let #key_name = *#given; })
            }
            Some((_, key_type)) => (quote! { #key_type }, quote! {}),
            None => (quote! { () }, quote! {}),
        };
        readings.push(quote_spanned! {command_name.span()=>
            impl<R: #port> ::trustbelt_domain::work::ReadsFacts<#command_name> for #working<R> {
                /// The command, with each field `from facts` read from the context the store
                /// showed when this unit of work was opened, as its fact says, and every other
                /// field as it came.
                fn read_facts(&mut self, #given: &#key_type, command: #command_name) -> (#read: #command_name) {
                    #bound
                    #(#alone_reads)*
                    let mut #reading = command;
                    #code
                    #reading
                }
            }
        });
    }

    // A command with a field `from facts` is held true by its row after `facts:`, and facts enter
    // only with an external command: a row of `facts: none`, an `internal` row and a row of
    // `policies` that issues a command each take a command whose every field is the sender's,
    // held by the compiler at the command's name in that row.
    let mut senders_alone: Vec<&Ident> = context
        .commands
        .iter()
        .filter(|c| c.kind == Kind::Internal || (c.facts.is_none() && c.tied.is_none()))
        .map(|c| &c.name)
        .collect();
    for group in &context.policies {
        for (_, _, _, thens) in &group.rows {
            for then in thens {
                if let Some((routed, _, _)) = then.command() {
                    senders_alone.push(routed);
                }
            }
        }
    }
    let senders_alone = senders_alone.iter().map(|routed| {
        quote_spanned! {routed.span()=> ::trustbelt_domain::decider::senders_alone::<#routed>(); }
    });
    let senders_alone = quote! {
        /// That each command a row of `facts: none`, an `internal` row or a row of `policies`
        /// takes has no field `from facts`, which the compiler holds at the row, in a plain build
        /// as under Verus.
        pub fn senders_alone() {
            #(#senders_alone)*
        }
    };

    // Who may send each external command, and what its actor waits for.
    let mut permitted = Vec::new();
    let mut awaited = Vec::new();
    let mut awaiting = Vec::new();
    let mut permits = Vec::new();
    for routed in &externals {
        let command_name = &routed.name;
        // The permit binds the command's key and `command` where a value an actor must carry
        // reads them, as a fact does; a command on an aggregate alone has no key.
        let read: TokenStream = match &routed.sent_by {
            SentBy::Anyone(_) => TokenStream::new(),
            SentBy::Listed(listed) => listed
                .iter()
                .filter_map(|(_, carries)| carries.as_ref())
                .map(|value| quote! { #value })
                .collect(),
        };
        let command = if uses(&read, &Ident::new("command", Span::call_site())) {
            quote! { command }
        } else {
            quote! { _ }
        };
        let held = match &routed.key {
            Some(key_name) => {
                let key = if uses(&read, key_name) {
                    quote! { #key_name }
                } else {
                    quote! { _ }
                };
                quote! { (#key, #command) }
            }
            None => quote! { (#command) },
        };
        let permit = |mode: Mode| match &routed.sent_by {
            SentBy::Anyone(anyone) => quote_spanned! {anyone.span()=> true },
            SentBy::Listed(listed) => {
                let senders = listed.iter().map(|(actor, carries)| match carries {
                    Some(value) => {
                        let value = twin(&quote! { #value }, mode);
                        quote_spanned! {actor.span()=> *#the_actor == Actor::#actor(#value) }
                    }
                    None => quote_spanned! {actor.span()=> *#the_actor == Actor::#actor },
                });
                quote! { #(#senders)||* }
            }
        };
        let (formula, code) = (permit(Mode::Formula), permit(Mode::Code));
        permitted.push(
            quote_spanned! {command_name.span()=> External::#command_name #held => #formula },
        );
        permits
            .push(quote_spanned! {command_name.span()=> External::#command_name #held => #code });
        // What its actor is told: what the state of the aggregate under its key waits for.
        let table = table_of(&routed.table)?;
        // Each row once for each state it names.
        let rows: Vec<(&Wait, &StatePat)> = context
            .waiting
            .iter()
            .filter(|w| w.aggregate == table.aggregate)
            .flat_map(|w| w.states.iter().map(move |state| (w, state)))
            .collect();
        // An aggregate alone stands in no row of `waiting`, so its actor waits for nothing.
        let ignored = ignored(routed);
        if rows.is_empty() {
            awaited.push(
                quote_spanned! {command_name.span()=> External::#command_name #ignored => None },
            );
            awaiting.push(
                quote_spanned! {command_name.span()=> External::#command_name #ignored => None },
            );
        } else {
            let told = |wait: &Wait, mode: Mode| {
                let w = &wait.name;
                let values = wait.values.iter().map(|v| twin(&quote! { #v }, mode));
                if wait.types.is_empty() {
                    quote_spanned! {w.span()=> Some(Awaited::#w) }
                } else {
                    quote_spanned! {w.span()=> Some(Awaited::#w(#(#values),*)) }
                }
            };
            let formula = waits_formula(
                table,
                &rows,
                &the_id,
                &|w| told(w, Mode::Formula),
                &quote! { None },
            );
            let seen = &port_names[context
                .tables
                .iter()
                .position(|t| t.name == table.name)
                .expect("the command's table is a table of the context")]
            .seen;
            let code = waits_code(
                table,
                seen,
                &rows,
                &the_id,
                &|w| told(w, Mode::Code),
                &quote! { None },
            );
            awaited.push(quote_spanned! {command_name.span()=> External::#command_name(#the_id, _) => #formula });
            awaiting.push(quote_spanned! {command_name.span()=> External::#command_name(#the_id, _) => #code });
        }
    }

    // What answers each request: a `match` over the requests, an arm for each, which holds for
    // the kinds of command its row names after `answered by` and is `false` where it says
    // `nothing`. Each arm names only its own answers, so it does not grow with the commands.
    let the_request = crate::fields::own("request");
    let mut answers = Vec::new();
    let mut answering = Vec::new();
    for request in &context.requests {
        let r = &request.name;
        let pattern = if request.types.is_empty() {
            quote_spanned! {r.span()=> Request::#r }
        } else {
            quote_spanned! {r.span()=> Request::#r(..) }
        };
        if request.answered_by.is_empty() {
            answers.push(quote_spanned! {r.span()=> #pattern => false });
            answering.push(quote_spanned! {r.span()=> #pattern => false });
            continue;
        }
        let kinds = request
            .answered_by
            .iter()
            .map(|a| quote_spanned! {a.span()=> (#the_routed is #a) });
        answers.push(quote_spanned! {r.span()=> #pattern => #(#kinds)||* });
        let patterns = request
            .answered_by
            .iter()
            .map(|a| quote_spanned! {a.span()=> External::#a(..) });
        answering
            .push(quote_spanned! {r.span()=> #pattern => matches!(*#the_routed, #(#patterns)|*) });
    }
    // A context that asks nothing of the outside has nothing to answer.
    let (answers_body, answering_body) = if context.requests.is_empty() {
        (quote! { false }, quote! { false })
    } else {
        (
            quote! { match #the_request { #(#answers,)* } },
            quote! { match *#the_request { #(#answering,)* } },
        )
    };

    // The requests each event leaves owed: what the aggregate it happened to now waits for, and
    // the requests its row is asked by.
    let mut asked_for = Vec::new();
    for t in &context.tables {
        let aggregate = &t.aggregate;
        if t.key.is_none() {
            asked_for.push(quote! { DomainEvent::#aggregate(_) => ::vstd::prelude::Seq::empty() });
            continue;
        }
        // Each row once for each state it names.
        let rows: Vec<(&Wait, &StatePat)> = context
            .waiting
            .iter()
            .filter(|w| w.aggregate == t.aggregate)
            .flat_map(|w| w.states.iter().map(move |state| (w, state)))
            .collect();
        if rows.is_empty() {
            asked_for
                .push(quote! { DomainEvent::#aggregate(_, _) => ::vstd::prelude::Seq::empty() });
            continue;
        }
        let requests = |wait: &Wait| {
            let asked = wait.asked.iter().map(|(request, arguments)| {
                let arguments = twin(arguments, Mode::Formula);
                quote_spanned! {request.span()=> Request::#request #arguments }
            });
            quote! { ::vstd::prelude::seq![#(#asked),*] }
        };
        let formula = waits_formula(
            t,
            &rows,
            &the_id,
            &requests,
            &quote! { ::vstd::prelude::Seq::empty() },
        );
        asked_for.push(quote! { DomainEvent::#aggregate(#the_id, _) => #formula });
    }
    // Enough fuel to read the longest row of `policies` to its end.
    let longest = context
        .policies
        .iter()
        .flat_map(|group| group.rows.iter())
        .map(|(_, _, _, thens)| thens.len())
        .max()
        .unwrap_or(0);
    let fuel = proc_macro2::Literal::u64_unsuffixed(longest as u64 + 1);
    // A row written in stretches, with an `each`, is read one stretch at a time.
    let sends_joined = if context
        .policies
        .iter()
        .flat_map(|group| group.rows.iter())
        .any(|(_, _, _, thens)| thens.iter().any(|t| matches!(t, Then::Each(..))))
    {
        quote! { broadcast use ::trustbelt_domain::context::lemma_sends_joined; }
    } else {
        TokenStream::new()
    };
    // The obligations of `Chained` that speak of every command, each proved one command at a
    // time: a lemma of the context for each command, which the obligation calls in an arm of its
    // own, so that Verus reads one command in each proof and the proofs grow with the commands one
    // by one. For each command: that its step keeps every aggregate consistent, and each list of
    // keys holding its table's keys, from the frame's lemma of its step on its table; that its
    // step is what happened; that each command its events
    // issue at once weighs less; and that the policy of each of its events sends what the
    // aggregate then waits for, but a request still open (waited for before the step, which the
    // command does not answer), asserted at the event's row of `policies`, so that a request a
    // row leaves out is reported there.
    let the_asked = crate::fields::own("asked");
    let the_before = crate::fields::own("before");
    let the_sent = crate::fields::own("sent");
    let the_done = crate::fields::own("done");
    let the_at = crate::fields::own("at");
    let the_index = crate::fields::own("index");
    let frame = quote! { ::trustbelt_domain::context };
    let as_context = quote! { <#name as #frame::BoundedContext> };
    let implies = crate::formula::implies();
    let mut chained_lemmas = Vec::new();
    // Each command's pattern and what each obligation proves under it, cut in pieces below.
    let (mut steady_by, mut happened_by, mut weigh_by, mut asked_by) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (routed, pattern, parameters, arguments, of_step) in &routes {
        let command_name = &routed.name;
        let snaked = snake(command_name);
        let lemma_named =
            |what: &str| Ident::new(&format!("lemma_{snaked}_{what}"), command_name.span());
        let (steady_lemma, happened_lemma, weigh_lemma, asked_lemma) = (
            lemma_named("keeps_steady"),
            lemma_named("is_what_happened"),
            lemma_named("issues_lighter"),
            lemma_named("asks_for_what_waits"),
        );
        let step = quote! { #as_context::step(self, #pattern) };
        // Only this command's arm of `step`, which its lemma gives where the command is this one.
        let only = only_arm(name);
        let doc_steady = format!(" `Chained::step_keeps_steady` for `{command_name}`.");
        let doc_happened = format!(" `Chained::step_is_what_happened` for `{command_name}`.");
        let doc_weigh = format!(" `Chained::issued_commands_weigh_less` for `{command_name}`.");
        let doc_asked = format!(" `Chained::waiting_is_asked_for` for `{command_name}`.");
        // Whether the command of the step answers the request asked for: an internal command
        // answers nothing.
        let answering = quote! {
            (#pattern matches #frame::Routed::<External, Internal>::External(#the_sent)
                && #as_context::answers(#the_asked, #the_sent))
        };
        let mut rows = Vec::new();
        for group in &context.policies {
            let aggregate = &group.aggregate;
            let aggregate_event = crate::names::event_of(aggregate);
            for (command, event, _, _) in &group.rows {
                if command != command_name {
                    continue;
                }
                let event_type = crate::names::event_of(command);
                let fields = quote! { { .. } };
                let row_pattern = match &group.key {
                    Some(_) => {
                        quote! { DomainEvent::#aggregate(_, #aggregate_event::#command(#event_type::#event #fields)) }
                    }
                    None => {
                        quote! { DomainEvent::#aggregate(#aggregate_event::#command(#event_type::#event #fields)) }
                    }
                };
                let at = event.span();
                let sends = crate::told::assert(
                    at,
                    &waiting_not_asked(&context, aggregate, command, event),
                    &quote_spanned! {at=>
                        #frame::sends::<#name>(#as_context::reaction(#the_happened), #the_asked)
                            || (#the_before.contains(#the_asked) && !#answering)
                    },
                );
                rows.push(quote_spanned! {at=>
                    if #the_happened matches #row_pattern {
                        #sends
                    }
                });
            }
        }
        chained_lemmas.push(quote! {
            #[doc = #doc_steady]
            proof fn #steady_lemma(self, #parameters)
                requires
                    #as_context::steady(&self),
                    #frame::true_of(self, #pattern),
                ensures
                    #step matches Ok(#the_done) #implies #as_context::steady(&#the_done.0),
            {
                #only
                #of_step
            }

            #[doc = #doc_happened]
            proof fn #happened_lemma(self, #parameters)
                ensures
                    #step matches Ok(#the_done) #implies #the_done.0 == match #the_done.1 {
                        Some(#the_happened) => #as_context::applied(self, #the_happened),
                        None => self,
                    },
            {
                #only
            }

            #[doc = #doc_weigh]
            proof fn #weigh_lemma(self, #parameters, #the_index: ::vstd::prelude::int)
                requires
                    #step is Ok,
                    #step->Ok_0.1 is Some,
                    0 <= #the_index < #as_context::reaction(#step->Ok_0.1->Some_0).len(),
                ensures
                    #frame::lighter::<#name>(
                        #as_context::reaction(#step->Ok_0.1->Some_0)[#the_index],
                        #as_context::weight(#pattern),
                    ),
            {
                #only
            }

            #[doc = #doc_asked]
            proof fn #asked_lemma(self, #parameters, #the_at: ::vstd::prelude::int)
                requires
                    #step is Ok,
                    #step->Ok_0.1 is Some,
                    0 <= #the_at < #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0).len(),
                ensures
                    #frame::sends::<#name>(
                        #as_context::reaction(#step->Ok_0.1->Some_0),
                        #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0)[#the_at],
                    ) || (#as_context::asked_for(&self, #step->Ok_0.1->Some_0).contains(
                        #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0)[#the_at],
                    ) && !(#pattern matches #frame::Routed::<External, Internal>::External(#the_sent)
                        && #as_context::answers(
                            #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0)[#the_at],
                            #the_sent,
                        ))),
            {
                #only
                #sends_joined
                reveal_with_fuel(#frame::sends, #fuel);
                let #the_happened = #step->Ok_0.1->Some_0;
                let #the_asked = #as_context::asked_for(&#step->Ok_0.0, #the_happened)[#the_at];
                // What the aggregate waited for before the step: a request asked for at the same
                // place, with the same arguments, is among it.
                let #the_before = #as_context::asked_for(&self, #the_happened);
                if #the_at < #the_before.len() && #the_before[#the_at] == #the_asked {
                    assert(#the_before.contains(#the_asked));
                }
                #(#rows)*
            }
        });
        steady_by.push((pattern.clone(), quote! { self.#steady_lemma(#arguments); }));
        happened_by.push((
            pattern.clone(),
            quote! { self.#happened_lemma(#arguments); },
        ));
        weigh_by.push((
            pattern.clone(),
            quote! { self.#weigh_lemma(#arguments, index); },
        ));
        asked_by.push((
            pattern.clone(),
            quote! { self.#asked_lemma(#arguments, at); },
        ));
    }
    // What each obligation over every command reads, which its arms take from the lemma of each
    // command as it is: hidden in it, so that Verus does not read the step of every command in
    // each arm. (Hiding more, the reaction and the weight too, was measured to cost more than it
    // saves.)
    let hidden = quote! { hide(#as_context::step); };
    // Each obligation a piece of commands at a time (`pieces`), each piece's lemma with `step`
    // hidden as the obligation was.
    let (mut steady_arms, mut happened_arms, mut weigh_arms, mut asked_arms) = {
        let tables: Vec<&Ident> = routes.iter().map(|route| &route.0.table).collect();
        let bare: Vec<TokenStream> = routes
            .iter()
            .map(|route| {
                let command_name = &route.0.name;
                match route.0.kind {
                    Kind::External => {
                        quote! { #frame::Routed::External(External::#command_name(..)) }
                    }
                    Kind::Internal => {
                        quote! { #frame::Routed::Internal(Internal::#command_name(..)) }
                    }
                }
            })
            .collect();
        let pieces = pieces(&tables);
        let the_routed = crate::fields::own("routed");
        let scrutinee = quote! { #the_routed };
        let step = quote! { #as_context::step(self, #the_routed) };
        let named = |what: &'static str| {
            move |piece: &str| Ident::new(&format!("lemma_{what}_{piece}"), Span::call_site())
        };
        let (lemmas, top) = in_pieces(
            &pieces,
            &bare,
            &steady_by,
            &scrutinee,
            named("steady_in"),
            |lemma, within, body| {
                quote! {
                    /// `Chained::step_keeps_steady` for a piece of the commands.
                    proof fn #lemma(self, #the_routed: #frame::Routed<External, Internal>)
                        requires
                            #as_context::steady(&self),
                            #frame::true_of(self, #the_routed),
                            #within,
                        ensures
                            #step matches Ok(#the_done) #implies #as_context::steady(&#the_done.0),
                    {
                        #hidden
                        #body
                    }
                }
            },
            |lemma| quote! { self.#lemma(#the_routed); },
        );
        chained_lemmas.extend(lemmas);
        let steady_arms = top;
        let (lemmas, top) = in_pieces(
            &pieces,
            &bare,
            &happened_by,
            &scrutinee,
            named("happened_in"),
            |lemma, within, body| {
                quote! {
                    /// `Chained::step_is_what_happened` for a piece of the commands.
                    proof fn #lemma(self, #the_routed: #frame::Routed<External, Internal>)
                        requires
                            #within,
                        ensures
                            #step matches Ok(#the_done) #implies #the_done.0 == match #the_done.1 {
                                Some(#the_happened) => #as_context::applied(self, #the_happened),
                                None => self,
                            },
                    {
                        #hidden
                        #body
                    }
                }
            },
            |lemma| quote! { self.#lemma(#the_routed); },
        );
        chained_lemmas.extend(lemmas);
        let happened_arms = top;
        let (lemmas, top) = in_pieces(
            &pieces,
            &bare,
            &weigh_by,
            &scrutinee,
            named("lighter_in"),
            |lemma, within, body| {
                quote! {
                    /// `Chained::issued_commands_weigh_less` for a piece of the commands.
                    proof fn #lemma(self, #the_routed: #frame::Routed<External, Internal>, index: ::vstd::prelude::int)
                        requires
                            #step is Ok,
                            #step->Ok_0.1 is Some,
                            0 <= index < #as_context::reaction(#step->Ok_0.1->Some_0).len(),
                            #within,
                        ensures
                            #frame::lighter::<#name>(
                                #as_context::reaction(#step->Ok_0.1->Some_0)[index],
                                #as_context::weight(#the_routed),
                            ),
                    {
                        #hidden
                        #body
                    }
                }
            },
            |lemma| quote! { self.#lemma(#the_routed, index); },
        );
        chained_lemmas.extend(lemmas);
        let weigh_arms = top;
        let (lemmas, top) = in_pieces(
            &pieces,
            &bare,
            &asked_by,
            &scrutinee,
            named("asked_in"),
            |lemma, within, body| {
                let asked = quote! {
                    #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0)[at]
                };
                quote! {
                    /// `Chained::waiting_is_asked_for` for a piece of the commands.
                    proof fn #lemma(self, #the_routed: #frame::Routed<External, Internal>, at: ::vstd::prelude::int)
                        requires
                            #step is Ok,
                            #step->Ok_0.1 is Some,
                            0 <= at < #as_context::asked_for(&#step->Ok_0.0, #step->Ok_0.1->Some_0).len(),
                            #within,
                        ensures
                            #frame::sends::<#name>(#as_context::reaction(#step->Ok_0.1->Some_0), #asked)
                                || (#as_context::asked_for(&self, #step->Ok_0.1->Some_0).contains(#asked)
                                    && !(#the_routed matches #frame::Routed::<External, Internal>::External(#the_sent)
                                        && #as_context::answers(#asked, #the_sent))),
                    {
                        #hidden
                        #body
                    }
                }
            },
            |lemma| quote! { self.#lemma(#the_routed, at); },
        );
        chained_lemmas.extend(lemmas);
        (steady_arms, happened_arms, weigh_arms, top)
    };
    // The unit `Internal` of a context that routes no internal command, which `step` rejects: said
    // by a lemma of its own, which reads `step`, since each obligation over every command hides it.
    if no_internal {
        let routed = quote! { #frame::Routed::Internal(Internal) };
        let the_routed = crate::fields::own("routed");
        // Public where the context is opened, so that a tie's proof of the commands of its left
        // that stay in it reads it too.
        let visible = if context.open.is_some() {
            quote! { pub }
        } else {
            quote! {}
        };
        chained_lemmas.push(quote! {
            /// `step` rejects the internal command of a context that routes none.
            #visible proof fn lemma_no_internal_command_is_carried_out(self, #the_routed: #frame::Routed<External, Internal>)
                requires
                    #the_routed is Internal,
                ensures
                    #as_context::step(self, #the_routed) is Err,
            {
            }
        });
        for arms in [
            &mut steady_arms,
            &mut happened_arms,
            &mut weigh_arms,
            &mut asked_arms,
        ] {
            arms.push(quote! { #routed => { self.lemma_no_internal_command_is_carried_out(#the_routed); } });
        }
    }

    // The invariants hold: the context each refuses, the proofs named, the examples carried.
    let known: Vec<(Ident, String)> = context
        .tables
        .iter()
        .filter_map(|t| {
            let key = t.key.as_ref()?;
            Some((t.name.clone(), quote! { #key }.to_string()))
        })
        .collect();
    let invariant_type = crate::names::invariant_of(name);
    let the_invariant = crate::fields::own("invariant");
    let named = if context.invariants.is_empty() {
        NamedInvariants {
            declared: quote! {},
            of_type: quote! { ::trustbelt_domain::aggregate::NoInvariant },
            keeps: quote! { true },
            refused: quote! { None },
            sound_proof: quote! {},
            refused_proof: quote! {},
            initial_proof: quote! {},
        }
    } else {
        let mut variants = Vec::new();
        let mut keeps_arms = Vec::new();
        let mut refused_arms = Vec::new();
        let mut instances = Vec::new();
        let mut refusals = Vec::new();
        let mut initially = Vec::new();
        for invariant in &context.invariants {
            let function = &invariant.name;
            let variant = camel(function);
            let broken = &invariant.broken;
            let doc = format!(" The invariant `{function}`.");
            variants.push(quote_spanned! {function.span()=> #[doc = #doc] #variant });
            keeps_arms.push(quote_spanned! {function.span()=>
                #invariant_type::#variant => #function(*self)
            });
            broken.covers(&context.tables)?;
            let value = broken.value(&Unnamed::Known(&context.tables))?;
            refused_arms.push(quote_spanned! {function.span()=>
                #invariant_type::#variant => Some(#value)
            });
            instances.push(quote! {
                assert(<#name as ::trustbelt_domain::context::Sound>::keeps(&self, #invariant_type::#variant));
            });
            // That the context before anything happened keeps this invariant, asserted at its
            // name, so that an invariant the initial context breaks is reported there.
            initially.push(crate::told::assert(
                function.span(),
                &format!(
                    "the context before anything happened, each table empty and each aggregate \
                     alone as its `initial` writes it, breaks `{function}`: an invariant holds from \
                     the start, before any command is sent; write it so that the initial context \
                     keeps it"
                ),
                &quote_spanned! {function.span()=>
                    #function(<#name as ::trustbelt_domain::context::BoundedContext>::initial())
                },
            ));
            let whose = format!("the context `{function}` refuses");
            let distinct = broken.distinct(&whose);
            let mut facts = broken.holds(&quote! { #the_example }, &known);
            facts.extend(broken.listed(&quote! { #the_example }, &context.tables, &whose));
            let mut consistent = broken.consistent(
                &whose,
                "the context written after `refuses` is steady, each aggregate as the invariant of its \
                 state allows, and breaks the invariant across them alone",
            )?;
            // An aggregate alone `rest: empty` covers is its initial value, which keeps the
            // invariant of its state by the frame's obligation.
            if let Some(Rest::Empty(word)) = &broken.rest {
                for alone in context.tables.iter().filter(|t| t.key.is_none()) {
                    if !broken.tables.iter().any(|(t, _)| *t == alone.name) {
                        let aggregate = &alone.aggregate;
                        consistent.push(quote_spanned! {word.span()=>
                            <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::initial_is_consistent();
                        });
                    }
                }
            }
            // That the context refused breaks this invariant, asserted at its word `refuses`, so
            // that a context the invariant keeps is reported there. An invariant that the
            // invariants of the aggregates' states imply is kept by every steady context: no
            // context can be written here, and the invariant says nothing they do not.
            let word = invariant.word.span();
            let refuses = crate::told::assert(
                word,
                &format!(
                    "the context written after `refuses` keeps `{function}`: write a steady context that \
                     `{function}` refuses; if none can be written, `{function}` follows from the \
                     invariants of the states, or holds of every context, and says nothing of its \
                     own: delete it"
                ),
                &quote_spanned! {word=> !#function(#the_example) },
            );
            refusals.push(quote_spanned! {function.span()=>
                #invariant_type::#variant => {
                    #(#distinct)*
                    let #the_example = <#name as ::trustbelt_domain::context::Sound>::unsound_example(#the_invariant)->Some_0;
                    #(#facts)*
                    #(#consistent)*
                    #refuses
                }
            });
        }
        let doc = format!(
            " The invariants of `{name}`: one for each of `invariants`, of its name in upper camel \
             case."
        );
        NamedInvariants {
            declared: quote! {
                #[doc = #doc]
                pub enum #invariant_type { #(#variants),* }
            },
            of_type: quote! { #invariant_type },
            keeps: quote! { match #the_invariant { #(#keeps_arms,)* } },
            refused: quote! { match #the_invariant { #(#refused_arms,)* } },
            sound_proof: quote! {
                if <#name as ::trustbelt_domain::context::BoundedContext>::steady(&self)
                    && forall|#the_invariant: #invariant_type| #[trigger] <#name as ::trustbelt_domain::context::Sound>::keeps(&self, #the_invariant)
                {
                    #(#instances)*
                }
            },
            refused_proof: quote! { match #the_invariant { #(#refusals)* } },
            initial_proof: quote! { #(#initially)* },
        }
    };
    let NamedInvariants {
        declared: invariant_enum,
        of_type: invariant_of,
        keeps: keeps_invariant,
        refused: unsound_example,
        sound_proof,
        refused_proof: unsound_proof,
        initial_proof,
    } = named;
    let apart =
        crate::formula::texts_told_apart(crate::formula::holds_a_written_text(&unsound_example));
    let mut keeps = Vec::new();
    let mut in_one_step = Vec::new();
    let mut carried_examples = Vec::new();
    let mut carried_proofs = Vec::new();
    let mut carried_lemmas = Vec::new();
    for routed in &externals {
        let command_name = &routed.name;
        let lemma = match &routed.proved {
            Some(lemma) => lemma.clone(),
            None => {
                let (lemma, written) = one_step(&context, routed, table_of(&routed.table)?)?;
                in_one_step.push(written);
                lemma
            }
        };
        let lemma = &lemma;
        let (id, command) = (
            crate::fields::own_at("id", lemma.span()),
            crate::fields::own_at("command", lemma.span()),
        );
        // The proof takes the command's key and the command, or the command alone on an
        // aggregate alone; the lemma `one step` writes is the context's own.
        let arguments = match routed.key {
            Some(_) => quote_spanned! {lemma.span()=> #id, #command },
            None => quote_spanned! {lemma.span()=> #command },
        };
        let call = match routed.proved {
            Some(_) => {
                let whole = whole_chain(&context, routed, lemma, &arguments);
                quote_spanned! {lemma.span()=> #lemma(self, #arguments); #whole }
            }
            None => quote_spanned! {lemma.span()=> self.#lemma(#arguments); },
        };
        keeps.push((
            quote_spanned! {lemma.span()=> External::#command_name(#arguments) },
            call,
        ));
        // The example starts from a context its history reaches from the initial one, which the
        // scenario proves from the endings of the scenarios before it; a context reached is sound
        // by the frame's theorem. The parser reads `shown by` in the row of every external
        // command.
        let Some(scenario) = &routed.shown else {
            return Err(syn::Error::new(
                command_name.span(),
                format!(
                    "`{command_name}` names no scenario in which it is carried out: write `, shown \
                     by a_scenario` last in its row, naming a `scenario!` whose actor may send it"
                ),
            ));
        };
        let history = crate::names::of_scenario(scenario, crate::names::HISTORY);
        let actor = crate::names::of_scenario(scenario, crate::names::ACTOR_FN);
        let sent = crate::names::of_scenario(scenario, crate::names::COMMAND_FN);
        let reached = crate::names::of_scenario(scenario, crate::names::IS_REACHED);
        carried_examples.push(quote_spanned! {scenario.span()=>
            ExternalKind::#command_name => (#history(), #actor(), #sent())
        });
        // Each kind proved in a lemma of its own, so that Verus reads one scenario in each.
        let carried_lemma = Ident::new(
            &format!("lemma_{}_example_is_carried", snake(command_name)),
            scenario.span(),
        );
        let example = quote_spanned! {scenario.span()=>
            <#name as ::trustbelt_domain::context::Sound>::carried_example(ExternalKind::#command_name)
        };
        let (the_reached, the_done) = (
            crate::fields::own_at("context", scenario.span()),
            crate::fields::own_at("done", scenario.span()),
        );
        let doc = format!(" `Sound::example_is_carried` for `{command_name}`.");
        carried_lemmas.push(quote_spanned! {scenario.span()=>
            #[doc = #doc]
            proof fn #carried_lemma()
                ensures
                    <#name as ::trustbelt_domain::context::BoundedContext>::permitted(&#example.1, &#example.2),
                    <#name as ::trustbelt_domain::context::BoundedContext>::external_kind(&#example.2) == ExternalKind::#command_name,
                    ::trustbelt_domain::context::reached::<#name>(#example.0) matches Some(#the_reached)
                        && <#name as ::trustbelt_domain::context::BoundedContext>::truthful(&#the_reached, &#example.2)
                        && (::trustbelt_domain::context::carried(#the_reached, ::trustbelt_domain::context::Routed::External(#example.2)) matches Ok(#the_done)
                            && #the_done.happened.len() > 0),
            {
                #reached();
                #scenario();
            }
        });
        carried_proofs.push((
            quote_spanned! {scenario.span()=> ExternalKind::#command_name },
            quote_spanned! {scenario.span()=> #name::#carried_lemma(); },
        ));
    }
    // `command_keeps_sound` and `example_is_carried` a piece of the external commands at a time
    // (`pieces`), as the obligations of `Chained`.
    let (keeps, carried_proofs) = {
        let tables: Vec<&Ident> = externals.iter().map(|routed| &routed.table).collect();
        let pieces = pieces(&tables);
        let the_routed = crate::fields::own("routed");
        let the_done = crate::fields::own("done");
        let the_reached = crate::fields::own("context");
        let frame = quote! { ::trustbelt_domain::context };
        let as_context = quote! { <#name as #frame::BoundedContext> };
        let bare: Vec<TokenStream> = externals
            .iter()
            .map(|routed| {
                let command_name = &routed.name;
                quote! { External::#command_name(..) }
            })
            .collect();
        let (lemmas, keeps) = in_pieces(
            &pieces,
            &bare,
            &keeps,
            &quote! { #the_routed },
            |piece| Ident::new(&format!("lemma_sound_in_{piece}"), Span::call_site()),
            |lemma, within, body| {
                let routed = quote! { #frame::Routed::External(#the_routed) };
                quote! {
                    /// `Sound::command_keeps_sound` for a piece of the external commands.
                    proof fn #lemma(self, #the_routed: External)
                        requires
                            #as_context::sound(&self),
                            #as_context::truthful(&self, &#the_routed),
                            #within,
                        ensures
                            #frame::carried(self, #routed) matches Ok(#the_done) #implies #as_context::sound(&#the_done.context),
                            #as_context::step(self, #routed) is Ok #implies #frame::carried(self, #routed) is Ok,
                    {
                        #body
                    }
                }
            },
            |lemma| quote! { self.#lemma(#the_routed); },
        );
        carried_lemmas.extend(lemmas);
        let kinds: Vec<TokenStream> = externals
            .iter()
            .map(|routed| {
                let command_name = &routed.name;
                quote! { ExternalKind::#command_name }
            })
            .collect();
        // Named as `example_is_carried` names it.
        let kind = quote! { kind };
        let (lemmas, carried_proofs) = in_pieces(
            &pieces,
            &kinds,
            &carried_proofs,
            &quote! { #kind },
            |piece| Ident::new(&format!("lemma_examples_in_{piece}"), Span::call_site()),
            |lemma, within, body| {
                let example = quote! {
                    <#name as #frame::Sound>::carried_example(#kind)
                };
                quote! {
                    /// `Sound::example_is_carried` for a piece of the kinds of external command.
                    proof fn #lemma(#kind: ExternalKind)
                        requires
                            #within,
                        ensures
                            #as_context::permitted(&#example.1, &#example.2),
                            #as_context::external_kind(&#example.2) == #kind,
                            #frame::reached::<#name>(#example.0) matches Some(#the_reached)
                                && #as_context::truthful(&#the_reached, &#example.2)
                                && (#frame::carried(#the_reached, #frame::Routed::External(#example.2)) matches Ok(#the_done)
                                    && #the_done.happened.len() > 0),
                    {
                        #body
                    }
                }
            },
            |lemma| quote! { #name::#lemma(#kind); },
        );
        carried_lemmas.extend(lemmas);
        (keeps, carried_proofs)
    };
    let kind_arms = externals.iter().map(|a| {
        let routed = &a.name;
        quote! { External::#routed(..) => ExternalKind::#routed }
    });
    let sound = if invariant_names.is_empty() {
        quote! { self.steady() }
    } else {
        quote! { self.steady() #(&& #invariant_names(*self))* }
    };
    // Each field as the context starts, as code, as the unit of work shows it, and set aside.
    let each = |table: &dyn Fn(&Ident) -> TokenStream,
                list: &dyn Fn(&Ident) -> TokenStream,
                alone: &dyn Fn(&Ident, &Ident) -> TokenStream| {
        context
            .tables
            .iter()
            .map(|t| match (&t.key, &t.list) {
                (Some(_), Some(listed)) => {
                    let (table, list) = (table(&t.name), list(listed));
                    quote! { #table, #list }
                }
                (Some(_), None) => table(&t.name),
                (None, _) => alone(&t.name, &t.aggregate),
            })
            .collect::<Vec<TokenStream>>()
    };
    let initial_tables = each(
        &|t| quote! { #t: ::vstd::prelude::Map::empty() },
        &|l| quote! { #l: ::vstd::prelude::Seq::empty() },
        &|t, s| quote! { #t: <#s as ::trustbelt_domain::aggregate::Aggregate>::initial() },
    );
    let happened_at = crate::fields::own_at("happened", policies_span);
    let reaction_match = quote_spanned! {policies_span=> match #happened_at };
    let react_match = quote_spanned! {policies_span=> match *#happened_at };

    // Each field compared, for a scenario that ends in `rest`.
    let same_fields = crate::names::fixed(crate::names::SAME_FIELDS);
    let other = crate::fields::own("other");
    let same = extensionally_equal();
    let field_by_field: Vec<TokenStream> = context
        .tables
        .iter()
        .flat_map(|t| match &t.key {
            Some(_) => std::iter::once(&t.name)
                .chain(t.list.as_ref())
                .map(|field| quote! { self.#field #same #other.#field })
                .collect::<Vec<_>>(),
            None => {
                let alone = &t.name;
                vec![quote! { self.#alone == #other.#alone }]
            }
        })
        .collect();

    // The fixed names every context writes, as `crate::names` lists them.
    let actor = crate::names::fixed(crate::names::ACTOR);
    let external = crate::names::fixed(crate::names::EXTERNAL);
    let external_kind = crate::names::fixed(crate::names::EXTERNAL_KIND);
    let domain_event = crate::names::fixed(crate::names::DOMAIN_EVENT);
    let request = crate::names::fixed(crate::names::REQUEST);
    let rejection = crate::names::fixed(crate::names::REJECTION);
    // `apply` in two levels, the commands of each table in a function of its own, so that the
    // code of no function reads every command: the arms of `apply` (one for each table) and the
    // functions.
    let ignored_of = |command: &Ident| {
        let routed = context
            .commands
            .iter()
            .find(|c| c.name == *command)
            .expect("each arm of `apply` is a command of the context");
        let ignored = ignored(routed);
        match routed.kind {
            Kind::External => {
                quote! { ::trustbelt_domain::context::Routed::External(External::#command #ignored) }
            }
            Kind::Internal => {
                quote! { ::trustbelt_domain::context::Routed::Internal(Internal::#command #ignored) }
            }
        }
    };
    let mut apply_tables: Vec<Ident> = Vec::new();
    for (table, _, _) in &applies {
        if !apply_tables.contains(table) {
            apply_tables.push(table.clone());
        }
    }
    let mut apply_arms = Vec::new();
    for table in &apply_tables {
        let own: Vec<&(Ident, Ident, TokenStream)> =
            applies.iter().filter(|(t, _, _)| t == table).collect();
        let others: Vec<TokenStream> = applies
            .iter()
            .filter(|(t, _, _)| t != table)
            .map(|(_, command, _)| ignored_of(command))
            .chain(
                no_internal
                    .then(|| quote! { ::trustbelt_domain::context::Routed::Internal(Internal) }),
            )
            .collect();
        let mine: Vec<TokenStream> = own
            .iter()
            .map(|(_, command, _)| ignored_of(command))
            .collect();
        let arms = own.iter().map(|(_, _, arm)| arm);
        let function = Ident::new(&format!("apply_in_{table}"), table.span());
        let doc = format!(" `Working::apply` for the commands of `{table}`.");
        let the_routed = crate::fields::own("routed");
        let is_mine: Vec<TokenStream> = mine
            .iter()
            .map(|p| quote! { (*#the_routed matches #p) })
            .collect();
        let rest = if others.is_empty() {
            quote! {}
        } else {
            quote! { #(#others)|* => Err(Rejection::ChainRejected), }
        };
        let (frame, working_trait) = (
            quote! { ::trustbelt_domain::context },
            quote! { ::trustbelt_domain::work::Working },
        );
        apply_fns.push(quote! {
            #[doc = #doc]
            fn #function(&mut self, #the_routed: &#frame::Routed<External, Internal>) -> (applied: Result<Option<DomainEvent>, Rejection>)
                requires
                    <#name as #frame::BoundedContext>::steady(&<Self as #working_trait>::view(::vstd::prelude::old(self))),
                    #(#is_mine)||*,
                ensures
                    match applied {
                        Ok(happened) => <#name as #frame::BoundedContext>::step(<Self as #working_trait>::view(::vstd::prelude::old(self)), *#the_routed) matches Ok(done)
                            && done.0 == <Self as #working_trait>::view(final(self)) && done.1 == happened,
                        Err(rejection) => <#name as #frame::BoundedContext>::step(<Self as #working_trait>::view(::vstd::prelude::old(self)), *#the_routed) matches Err(why)
                            && why == rejection && <Self as #working_trait>::view(final(self)) == <Self as #working_trait>::view(::vstd::prelude::old(self)),
                    },
                    <Self as #working_trait>::opened_on(final(self)) == <Self as #working_trait>::opened_on(::vstd::prelude::old(self)),
            {
                match *#the_routed { #(#arms,)* #rest }
            }
        });
        apply_arms.push(quote! { #(#mine)|* => self.#function(#the_routed) });
    }
    apply_arms.extend(no_internal_apply);
    let traits = crate::names::spec_traits();
    let group = crate::names::fixed(GROUP);
    let arm_lemmas: Vec<Ident> = routes
        .iter()
        .map(|(routed, ..)| {
            Ident::new(
                &format!("lemma_step_{}", snake(&routed.name)),
                routed.name.span(),
            )
        })
        .collect();
    // What the context opens to the contexts tied to it: `Open`, `Joinable` and `Completes`, the
    // proof of each entry, and a method of the port for each question.
    let opened = match &context.open {
        Some(opened) => {
            let written = crate::open::written(&crate::open::Inputs {
                context: &context,
                opened,
                weights: &weights,
                readable: &readable,
                working: &working,
                port: &port,
            })?;
            in_one_step.extend(written.lemmas);
            if !written.questions.is_empty() {
                asked.push((name.clone(), written.questions));
            }
            Some((written.impls, written.apply))
        }
        None => None,
    };
    let apply_body = match &opened {
        Some((_, apply)) => apply.clone(),
        None => quote! { match *#the_routed { #(#apply_arms,)* } },
    };
    let opened_impls = opened.map(|(impls, _)| impls);
    // The functions of the working set beside `Working`, in an `impl` written only where there
    // are some.
    let ported = crate::port::Ported {
        name,
        working: &working,
        port: &port,
        in_memory: &in_memory,
        tables: &context.tables,
        named: &port_names,
        questions: &asked,
        tied: context
            .commands
            .iter()
            .find(|c| c.tied.is_some())
            .map(|c| &c.name),
    };
    let port_trait = ported.port_trait();
    let working_struct = ported.working_struct();
    let working_items = ported.working_items();
    let working_reads = ported.reads();
    let working_writes = ported.writes();
    let over = ported.over();
    let (held, held_impls) = ported.in_memory();
    // What the context proves stands in modules of its own beside its types (`crate::apart`): the
    // frame's traits for the context and the working set in one, `<context>_context`, and, in a
    // context of more than `COMMANDS_A_PIECE` commands, the lemmas of its commands and tables and
    // the working set's functions shared out among pieces of about that many commands each,
    // `<context>_context_1`, `_2`, ..: Verus proves a module in one process of the solver, one
    // function after another, and the pieces in parallel, each of comparable weight, since each
    // takes its share of every kind of function.
    let pieces = pieces_of(context.commands.len());
    let step_fns = share(step_fns, pieces);
    let reaction_fns = share(reaction_fns, pieces);
    let applied_fns = share(applied_fns, pieces);
    let invariants_over_tables = share(invariants_over_tables, pieces);
    let in_one_step = share(in_one_step, pieces);
    let chained_lemmas = share(chained_lemmas, pieces);
    let put_off_fns = share(put_off_fns, pieces);
    let carried_lemmas = share(carried_lemmas, pieces);
    let working_reads = share(working_reads, pieces);
    let working_writes = share(working_writes, pieces);
    let fact_checks = share(fact_checks, pieces);
    let apply_fns = share(apply_fns, pieces);
    let react_fns = share(react_fns, pieces);
    let meets = share(meets, pieces);
    let readings = share(readings, pieces);
    let piece_items: Vec<(TokenStream, TokenStream)> = (0..pieces)
        .map(|at| {
            let (step_fns, reaction_fns, applied_fns, invariants_over_tables) = (
                &step_fns[at],
                &reaction_fns[at],
                &applied_fns[at],
                &invariants_over_tables[at],
            );
            let (in_one_step, chained_lemmas, put_off_fns, carried_lemmas) = (
                &in_one_step[at],
                &chained_lemmas[at],
                &put_off_fns[at],
                &carried_lemmas[at],
            );
            let (working_reads, working_writes, fact_checks, apply_fns, react_fns) = (
                &working_reads[at],
                &working_writes[at],
                &fact_checks[at],
                &apply_fns[at],
                &react_fns[at],
            );
            let (meets, readings) = (&meets[at], &readings[at]);
            let lemmas = crate::apart::visible_from_parent(quote! {
                impl #name {
                    #(#step_fns)*

                    #(#reaction_fns)*

                    #(#applied_fns)*

                    #(#invariants_over_tables)*

                    #(#in_one_step)*

                    #(#chained_lemmas)*

                    #(#put_off_fns)*

                    #(#carried_lemmas)*
                }
            });
            let working_fns = crate::apart::visible_from_parent(quote! {
                impl<R: #port> #working<R> {
                    #(#working_reads)*

                    #(#working_writes)*

                    #(#fact_checks)*

                    #(#apply_fns)*

                    #(#react_fns)*
                }
            });
            (
                quote! {
                    #lemmas

                    #(#meets)*
                },
                quote! {
                    #working_fns

                    #(#readings)*
                },
            )
        })
        .collect();
    let context_module = crate::apart::named(name, "context");
    let context_doc = format!(
        "What `bounded_context!` writes for `{name}`: its types, the frame's traits for the \
         context and for its working set, and the port that holds it in memory{}.",
        if pieces == 1 {
            ", with the lemmas of its commands and tables and the working set's functions"
        } else {
            "; the lemmas of its commands and tables stand in the pieces `_proofs_` beside it, \
             and the working set's functions in the pieces `_working_`"
        }
    );
    let own_impl = crate::apart::visible_from_parent(quote! {
        impl #name {
            /// Whether each field of the context holds what it holds in `other`, a table and
            /// a list by what it holds, an aggregate alone as a value: what a scenario that
            /// ends in `rest` asserts of the context its command ends in and the one it
            /// states, so that each field it does not name is compared too.
            pub open spec fn #same_fields(self, #other: Self) -> bool {
                #(#field_by_field)&&*
            }

            #senders_alone
        }
    });
    // Verus takes no enum without variants: a context that asks nothing of the outside has a
    // request type that holds nothing, which no policy sends, as `Internal` of a context that
    // routes no internal command.
    let request_type = if context.requests.is_empty() {
        quote! {
            /// What the context asks of the outside: nothing in this context, which declares no
            /// request. No policy sends it, and no command answers it.
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub struct #request;
        }
    } else {
        quote! {
            /// What the context asks of the outside.
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum #request { #(#requests),* }
        }
    };
    let types = quote! {
            /// Who can act in the context.
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #actor { #(#actors),* }

            /// What can start a chain.
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #external { #(#external_variants),* }

            /// The kinds of external commands: one for each variant of `External`, of the same
            /// name.
            pub enum #external_kind { #(#kind_variants),* }

            #internal_type

            /// Everything that can happen.
            #[derive(Debug, PartialEq, Eq)]
            pub enum #domain_event { #(#happened_variants),* }


            #request_type

            /// Why a command was not carried out: a refusal of the frame, or the error the
            /// command's own decision gives, with what it carries. Nothing after its first step
            /// rejects a command sent to a sound context with its facts true
            /// (`Sound::command_keeps_sound`), so a rejection is the first command's own error,
            /// `NotFound` or `AlreadyExists`; `ChainRejected` stands only where that is not so.
            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum #rejection {
                /// No aggregate stands under the key the command names.
                NotFound,
                /// An aggregate stands already under the key of a command that creates one.
                AlreadyExists,
                /// A command the chain issued at once was rejected, and the whole command with it:
                /// never in a sound context with the command's facts true.
                ChainRejected,
                #(#rejection_variants),*
            }

            #awaited_enum

            #(#docs)*
            pub struct #name { #(#context_fields),* }

            #(#invariants)*

            #invariant_enum

            /// The arm of `step` of each command, of `reaction` of each aggregate and of `applied`
            /// of each table, each read where its command or its event is the one: what a proof
            /// the block writes uses (`broadcast use`) with `step` hidden, the lemma of each part
            /// of a scenario's ending among them, so that what one command does costs nothing
            /// where another is carried out, and a proof does not grow with the context.
            pub broadcast group #group {
                #(#name::#arm_lemmas,)*
                #(#name::#reaction_lemmas,)*
                #(#name::#applied_lemmas),*
            }

            #port_trait

            #working_struct
            #held
    };
    let context_items = quote! {
            #(#happens)*
            impl Actor {
                /// Whether this actor may send the command.
                pub open spec fn may_send(self, #the_routed: External) -> bool {
                    <#name as ::trustbelt_domain::context::BoundedContext>::permitted(&self, &#the_routed)
                }
            }

            impl DomainEvent {
                /// How many things the policy of this event issues where a scenario walks them
                /// one at a time: all of them where it issues at once anything but one command,
                /// first and alone (several commands, an attempt, or a command after something
                /// else); none where it issues one command at once, first and alone, or nothing
                /// at once. It states nothing and no proof rests on it: it tells a scenario which
                /// of the frame's lemmas walk the chain that follows the event, a line
                /// (`lemma_one_command_follows`) or each thing issued (`lemma_link`), and how many
                /// links there are, so that Verus never reads a walk of another shape, or a link
                /// that is not there.
                pub open spec fn issued_one_by_one(self) -> ::vstd::prelude::nat {
                    match self { #(#several_arms,)* }
                }

                /// Whether the policy of this event issues anything at once: a command, an
                /// attempt, or a command for each element of a list. It states nothing and no
                /// proof rests on it: with `issued_one_by_one`, read of each event a scenario's
                /// `events:` writes, it tells the scenario which walk of the chain to take, a line,
                /// the things one event issues, or depth first.
                pub open spec fn issues_at_once(self) -> bool {
                    match self { #(#at_once_arms,)* }
                }
            }

            #own_impl

            impl ::trustbelt_domain::context::Commands for External {
                type Context = #name;
            }

            impl ::trustbelt_domain::context::BoundedContext for #name {
                type External = External;

                type Internal = Internal;

                type ExternalKind = ExternalKind;

                type DomainEvent = DomainEvent;

                type Request = Request;

                type Rejection = Rejection;

                type Waiting = Awaited;

                type Actor = Actor;

                open spec fn initial() -> Self {
                    #name { #(#initial_tables),* }
                }

                open spec fn steady(&self) -> bool {
                    #(#steady)&&*
                }

                open spec fn sound(&self) -> bool {
                    #sound
                }

                open spec fn truthful(&self, #the_routed: &External) -> bool {
                    match *#the_routed { #(#truthful,)* }
                }

                open spec fn external_kind(#the_routed: &External) -> ExternalKind {
                    match *#the_routed { #(#kind_arms,)* }
                }

                open spec fn step(self, #the_routed: ::trustbelt_domain::context::Routed<External, Internal>) -> Result<(Self, Option<DomainEvent>), Rejection> {
                    match #the_routed { #(#steps,)* }
                }

                open spec fn applied(self, #the_happened: DomainEvent) -> Self {
                    match #the_happened { #(#applied_arms,)* }
                }

                open spec fn reaction(#the_happened: DomainEvent) -> ::vstd::prelude::Seq<::trustbelt_domain::policy::Then<Internal, External, Request>> {
                    #reaction_match { #(#reactions,)* }
                }

                open spec fn weight(#the_routed: ::trustbelt_domain::context::Routed<External, Internal>) -> ::vstd::prelude::nat {
                    match #the_routed { #(#weight_arms,)* }
                }

                open spec fn permitted(#the_actor: &Actor, #the_routed: &External) -> bool {
                    match *#the_routed { #(#permitted,)* }
                }

                open spec fn answers(#the_request: Request, #the_routed: External) -> bool {
                    #answers_body
                }

                open spec fn awaited(&self, #the_routed: &External) -> Option<Awaited> {
                    match *#the_routed { #(#awaited,)* }
                }

                open spec fn asked_for(&self, #the_happened: DomainEvent) -> ::vstd::prelude::Seq<Request> {
                    match #the_happened { #(#asked_for,)* }
                }
            }

            impl ::trustbelt_domain::context::Chained for #name {
                proof fn step_keeps_steady(self, #the_routed: ::trustbelt_domain::context::Routed<External, Internal>) {
                    #hidden
                    match #the_routed { #(#steady_arms)* }
                }

                proof fn step_is_what_happened(self, #the_routed: ::trustbelt_domain::context::Routed<External, Internal>) {
                    #hidden
                    match #the_routed { #(#happened_arms)* }
                }

                proof fn put_off_commands_carry_no_facts(self, happened: DomainEvent, index: ::vstd::prelude::int) {
                    #hidden
                    match happened { #(#put_off_arms)* }
                }

                proof fn issued_commands_weigh_less(self, #the_routed: ::trustbelt_domain::context::Routed<External, Internal>, index: ::vstd::prelude::int) {
                    #hidden
                    match #the_routed { #(#weigh_arms)* }
                }

                proof fn waiting_is_asked_for(self, #the_routed: ::trustbelt_domain::context::Routed<External, Internal>, at: ::vstd::prelude::int) {
                    #hidden
                    match #the_routed { #(#asked_arms)* }
                }
            }

            impl ::trustbelt_domain::context::Sound for #name {
                type Invariant = #invariant_of;

                open spec fn keeps(&self, #the_invariant: #invariant_of) -> bool {
                    #keeps_invariant
                }

                open spec fn unsound_example(#the_invariant: #invariant_of) -> Option<Self> {
                    #unsound_example
                }

                proof fn sound_is_every_invariant_kept(self) {
                    #sound_proof
                }

                proof fn unsound_example_is_unsound(#the_invariant: #invariant_of) {
                    #apart
                    #unsound_proof
                }

                proof fn initial_is_sound() {
                    #initial_proof
                }

                proof fn command_keeps_sound(self, #the_routed: External) {
                    match #the_routed { #(#keeps)* }
                }

                open spec fn carried_example(kind: ExternalKind) -> (::vstd::prelude::Seq<External>, Actor, External) {
                    match kind { #(#carried_examples,)* }
                }

                proof fn example_is_carried(kind: ExternalKind) {
                    match kind { #(#carried_proofs)* }
                }
            }

            impl<R: #port> ::trustbelt_domain::work::Working for #working<R> {
                type Context = #name;

                #working_items

                fn apply(&mut self, #the_routed: &::trustbelt_domain::context::Routed<External, Internal>) -> (applied: Result<Option<DomainEvent>, Rejection>) {
                    #apply_body
                }

                fn react(#the_happened: &DomainEvent) -> (then: Vec<::trustbelt_domain::policy::Then<Internal, External, Request>>) {
                    hide(<#name as ::trustbelt_domain::context::BoundedContext>::reaction);
                    #react_match { #(#reacts,)* }
                }

                fn checks(&mut self, #the_routed: &External) -> (truthful: bool) {
                    match *#the_routed { #(#checks,)* }
                }

                fn permits(#the_actor: &Actor, #the_routed: &External) -> (permitted: bool) {
                    match *#the_routed { #(#permits,)* }
                }

                fn answering(#the_request: &Request, #the_routed: &External) -> (answers: bool) {
                    #answering_body
                }

                fn awaiting(&mut self, #the_routed: &External) -> (waiting: Option<Awaited>) {
                    match *#the_routed { #(#awaiting,)* }
                }

                fn same_command(first: &External, second: &External) -> (same: bool) {
                    *first == *second
                }

                fn same_actor(first: &Actor, second: &Actor) -> (same: bool) {
                    *first == *second
                }

            }

            #over

            #held_impls

            #opened_impls
    };
    let apart = if pieces == 1 {
        let (lemmas, working_fns) = &piece_items[0];
        crate::apart::whole(
            &context_module,
            &context_doc,
            quote! { #types #context_items #lemmas #working_fns },
        )
    } else {
        let mut modules = crate::apart::whole(
            &context_module,
            &context_doc,
            quote! { #types #context_items },
        );
        for (at, (lemmas, working_fns)) in piece_items.iter().enumerate() {
            let proofs = crate::apart::named(name, &format!("proofs_{}", at + 1));
            let doc = format!(
                "Piece {} of {pieces} of the lemmas `bounded_context!` proves of `{name}`: its \
                 share of those of each command and table.",
                at + 1
            );
            modules.extend(crate::apart::module(&proofs, &doc, lemmas.clone()));
            let working = crate::apart::named(name, &format!("working_{}", at + 1));
            let doc = format!(
                "Piece {} of {pieces} of the functions of the working set `bounded_context!` \
                 writes for `{name}`: its share of those of each command and table.",
                at + 1
            );
            modules.extend(crate::apart::module(&working, &doc, working_fns.clone()));
        }
        modules
    };
    let carrier = context
        .open
        .as_ref()
        .map(|_| crate::open::carrier(name, &context.text));
    let names = context
        .open
        .as_ref()
        .map(|_| crate::open::names_module(&context));
    Ok(quote! {
        ::vstd::prelude::verus! {
            #traits
            #apart
            #names
        }
        #carrier
    })
}

/// Refuses a command whose fact a tie states in a context that is not joined, and a command put
/// off that a tie states a fact of: a tie states it only of a context it joins with others, which
/// says so with `open`, and a fact enters only with a command an actor or the outside sends.
fn tied_where_joined(context: &BoundedContext) -> syn::Result<()> {
    let name = &context.name;
    for routed in &context.commands {
        let Some(tied) = &routed.tied else {
            continue;
        };
        if context.open.is_none() {
            return Err(syn::Error::new(
                tied.span(),
                format!(
                    "`{}` says that a tie states its fact of another context, and `{name}` is not joined with any: a context joined with others writes `open` last, what it opens to the contexts tied to it, or `open: nothing,` where it opens nothing",
                    routed.name
                ),
            ));
        }
    }
    for group in &context.policies {
        for (_, _, _, thens) in &group.rows {
            for then in thens {
                if let Then::Later(routed, _, _, _) = then.inner()
                    && let Some(declared) = context.commands.iter().find(|a| a.name == *routed)
                    && declared.tied.is_some()
                {
                    return Err(syn::Error::new(
                        routed.span(),
                        format!(
                            "`{routed}` carries a fact a tie states, and a command put off carries none: a fact enters only with a command an actor or the outside sends, and is checked when it is sent; put off a command of `facts: none`, or ask the outside with a request whose answer is `{routed}`"
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}
