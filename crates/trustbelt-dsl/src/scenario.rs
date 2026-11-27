//! `scenario!`: one command carried out in a stated context, and everything it gives, proved on
//! concrete values.
//!
//! ```text
//! scenario! {
//!     /// A buyer places an order: it waits for its first payment, which is asked for.
//!     an_order_is_placed_and_its_payment_asked_for {
//!         let address = Address("12 Mill Lane");
//!         let lines   = Lines([Line { item: ItemId(3), quantity: Quantity(2) }]);
//!         given:   initial,
//!         when:    Buyer(BuyerId(1)) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines },
//!         then:    Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address, lines, attempts: Attempts::THREE } } },
//!         events:  [Order(OrderId(7)): PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],
//!         outside: [AskPayment(OrderId(7))],
//!         reply:   Waiting(Payment(OrderId(7))),
//!     }
//! }
//! ```
//!
//! `let` at the top names a value two places of the scenario or more write, read in place of its
//! name (`crate::fields::named_values`); a field written alone, `{ address }`, is the field of
//! that name with the value the name names.
//!
//! A scenario starts from the context before anything happened (`given: initial`), from the
//! context another scenario ends in (`given: after <scenario>`), which it proves reached from the
//! initial context by the commands of the scenarios before it, each carried out; or from a context
//! written out and supposed, which no command need reach (`given: supposing Shop { .. }`), which
//! ends in `rest: empty` (what it does not name is empty, or the initial value of an aggregate
//! alone) or `rest: after <scenario>` (the context that scenario ends in, with the rows it names
//! put in). A scenario that an example of the bounded context names starts from a context
//! reached.
//!
//! `then` says what changed: in each table it names, the aggregates the command and its chain
//! changed or created, each under its key; every other aggregate, every table it does not name,
//! each list of keys and each aggregate alone it does not name, is as it was in `given`. An
//! aggregate that stays in its state writes the fields that changed and `..before` for the rest;
//! `then: nothing` says that nothing changed. It becomes the context `given` with these rows put
//! in (`given().orders.insert(..)`), a closed term, so the ending still states the whole context;
//! and assertions, each at the line it is about, that each row, each field written beside
//! `..before`, each list and each aggregate alone differs from what `given` held, so that what
//! `then` lists is exactly what changed.
//!
//! A scenario ends in `then` and what follows it: `events`, `outside` (the requests sent out) and
//! `reply`, written also where a list is empty, and `later` only where the chain puts a command
//! off. An ending states values: an operation called in it is refused, so that it checks the
//! operation and does not compute it again. It ends in `rejected: Command::Error`, the error the
//! command's own decision rejects it with in the aggregate it meets, with the value of each field
//! it carries (`rejected: Repay::MoreThanOwed { owed: Paise(5000000) }`), or in the frame's
//! refusal that rejects it elsewhere: `rejected: NotFound` (no aggregate under its key),
//! `AlreadyExists` (one stands already where it creates) or `ChainRejected` (a command issued
//! after it is rejected); the block proves the chain gives exactly that case of the context's
//! `Rejection`, with the error's value. It ends in `untrue`, when the facts the command
//! carries are not true of `given`, so that the unit of work turns it away before any step; or,
//! for an actor who may not send the command, in `unauthorized` (with no `given`). The lemma's
//! proof is written here: the fuel to unfold the chain, and the extensional equality of each
//! table.
//!
//! The lemma stands under the scenario's name, and everything else the scenario writes beside it,
//! in the scenario's file, each item under its name and the scenario's (`then_of_a_paid_order`),
//! and given back its own name in a module of the scenario's name (`a_paid_order::then()`), so
//! that one import of the name brings both; the file is one module of Verus, whatever the number
//! of its scenarios (`beside`).

use proc_macro2::{Delimiter, TokenStream};
use quote::{quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Expr, Ident, Token};

use crate::bounded_context::{ContextValue, Held, OutAt, Rest, Unnamed};
use crate::fields::{Block, Ends, Field, Place, docs, documented, end_of_entry, is_word, word};
use crate::formula::extensionally_equal;

pub(crate) const FIELDS: &[Field] = &[
    Field {
        key: "given",
        decides: "the context the command meets: `initial`, the context before anything happened; `after <scenario>`, the context that scenario ends in; or `supposing <context>`, a context written out that no command need reach, ending in `rest: empty` or `rest: after <scenario>`",
        example: "given: after a_paid_order_is_packed_in_the_same_unit_of_work,",
    },
    Field {
        key: "when",
        decides: "who sends which command: an actor, with the value it carries where it carries who it is (`Buyer(BuyerId(1))`)",
        example: "when: PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
    },
    Field {
        key: "then",
        decides: "what the command and everything that follows it at once changed: in each table it names, each aggregate changed or created, under its key, an aggregate that stays in its state with the fields that changed and `..before`; every other is as it was in `given`. `nothing` where nothing changed",
        example: "then: Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
    },
    Field {
        key: "events",
        decides: "everything that happened, in order: each aggregate with its key, and the event; `[]` where nothing happened",
        example: "events: [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
    },
    Field {
        key: "outside",
        decides: "the requests the policies sent out (`outside`), in order; `[]` where nobody is asked or told",
        example: "outside: [TellClosed(OrderId(7))],",
    },
    Field {
        key: "later",
        decides: "the commands the policies put off, in order, each with its reason; written only where the chain puts a command off",
        example: "later: [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
    },
    Field {
        key: "reply",
        decides: "what the actor is told: `Done`, or what it still waits for",
        example: "reply: Done,",
    },
    Field {
        key: "proved by",
        decides: "the lemma written by hand that proves the ending, written only where no walk of the block takes the chain: it ensures `carried(<scenario>::given(), Routed::External(<scenario>::command())) == Ok(<scenario>::ended())`, and the block asserts each part of the ending from it, at the part's line",
        example: "proved by lemma_a_voucher_of_five_postings_and_a_fee,",
    },
];

/// The refusals of the frame, the cases of a context's `Rejection` that are no command's own
/// error, each with when it is given: what `rejected:` names where the command's own decision
/// does not reject it.
pub(crate) const REFUSALS: [(&str, &str); 3] = [
    (
        "NotFound",
        "no aggregate stands under the key the command names",
    ),
    (
        "AlreadyExists",
        "an aggregate stands already under the key of a command that creates one",
    ),
    (
        "ChainRejected",
        "a command the chain issues at once is rejected, and the whole command with it",
    ),
];

/// The refusals of the frame as a message lists them.
fn refusals() -> String {
    REFUSALS
        .iter()
        .map(|(refusal, when)| format!("`rejected: {refusal}` ({when})"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The words of the block's grammar that stand where a value may, which no `let` names.
const WORDS: &[&str] = &[
    "given",
    "when",
    "then",
    "events",
    "outside",
    "later",
    "reply",
    "rejected",
    "untrue",
    "unauthorized",
    "initial",
    "after",
    "supposing",
    "sends",
    "nothing",
    "rest",
    "empty",
    "before",
    "because",
    "proved",
];

/// The shape of chain a scenario walks (`expand`): a line of `line` commands at most, each issued
/// at once by the event of the one before, first and alone, down to one leading to nothing at once;
/// and,
/// where `issued` is not zero, a command whose event issues at most `issued` things, each command
/// among them leading to nothing at once. `read_out` bounds the things a reaction sends out and
/// puts off.
struct Walked {
    line: usize,
    issued: usize,
    read_out: usize,
    first_event: TokenStream,
}

/// A chain walked (`expand`): what every walk starts with, the walk of a line, the walk of what
/// the first event issues one at a time (empty where none is walked), and the condition under
/// which the second is the one, read from the policy of the first event.
struct Walks {
    start: TokenStream,
    line: TokenStream,
    star: TokenStream,
    several: TokenStream,
}

/// The links walked beyond those an ending counts.
const BEYOND: usize = 3;

/// How many elements the lists an event of an ending carries hold: each list of example data is
/// written as a formula as `EMPTY` with each element added (`Attendees::EMPTY.spec_with(..)`).
fn elements_written(event: &TokenStream) -> usize {
    event
        .clone()
        .into_iter()
        .map(|tree| match tree {
            proc_macro2::TokenTree::Ident(name) => usize::from(name == "spec_with"),
            proc_macro2::TokenTree::Group(group) => elements_written(&group.stream()),
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => 0,
        })
        .sum()
}

/// The things the first event issues that a `rejected:` scenario walks, one at a time.
const REJECTED_LINKS: usize = 6;

/// The most events of a chain walked depth first: measured on 26 November in `example/grammar`,
/// the walk of 7 events proves, at under 4% of the solver's limit in each lemma, and Z3 follows
/// the links of a chain of 8 no further, far within that limit. A scenario whose `events:` lists
/// more, of a chain neither of the other walks takes, is told so at its name, and not walked: its
/// ending is proved by a lemma written by hand (`proved by`).
pub(crate) const DEPTH_FIRST_EVENTS: usize = 7;

/// The links a chain walked depth first takes after the step of its command (the frame's
/// `walked_on`), for an ending that gives `happened` events, sends `sent` requests and puts off
/// `later` commands: two for each event but the first (the command that gives it, and the end of
/// the things its event issues), one for the end of the things the first event issues, one for
/// each request sent and each command put off, and `BEYOND` more, for a link that leaves no trace
/// in the ending (a command that decides nothing, an attempt rejected) and so that an ending that
/// leaves one out is walked as far as the chain goes. Past the end of the chain a link changes
/// nothing.
fn links_of_ending(happened: usize, sent: usize, later: usize) -> usize {
    (2 * happened).saturating_sub(1) + sent + later + BEYOND
}

impl Walked {
    /// The shapes of a chain that gives `happened` events, sends `sent` requests and puts off
    /// `later` commands: a line of a command for each event and one more, so that an ending that
    /// leaves out the event of the last command fails at `events:` alone; and a command whose event issues each
    /// request, each command put off and a command for each other event, walked a few links
    /// further than the ending counts (`BEYOND`), for a command that leaves no trace in it (an
    /// attempt rejected, or a command that decides nothing), and so that an ending that leaves out
    /// a request or a command put off is walked as far as the chain goes, and fails at the part it
    /// makes false, with that part's message. A link past the end of a chain is not taken.
    /// Where one event happened, its policy may still issue things that leave no trace (an attempt
    /// rejected), and both shapes are walked in the one lemma of each part. A first event that
    /// carries a list may issue a command for each of its elements (`each`), some of which
    /// may give no event: the walk takes a link more for each element written in it.
    fn of_ending(happened: usize, sent: usize, later: usize, first_event: TokenStream) -> Self {
        let elements = elements_written(&first_event);
        Walked {
            first_event,
            line: happened + 1,
            issued: if happened > 0 {
                sent + later + happened + BEYOND + elements
            } else {
                0
            },
            read_out: happened + sent + later + BEYOND + 1,
        }
    }

    /// The shapes a `rejected:` scenario walks: it states nothing of its chain, so it is walked
    /// as far as a chain is rejected in a command a level in: a line of two, or the things the
    /// first event issues, `REJECTED_LINKS` at most, whatever their order. `first_event` is the
    /// first event of the command's step, which tells the two apart.
    fn of_rejection(first_event: TokenStream) -> Self {
        Walked {
            line: 2,
            issued: REJECTED_LINKS,
            read_out: 4,
            first_event,
        }
    }
}

pub(crate) struct Sent {
    /// The word `when`, where facts that are not true of `given` are reported.
    pub(crate) word: Ident,
    pub(crate) actor: Ident,
    /// The value the actor carries, as written (`BuyerId(1)`), for an actor that carries who it
    /// is.
    pub(crate) carries: Option<Expr>,
    pub(crate) routed: Ident,
    /// The key of the aggregate the command is sent to; `None` for an aggregate alone.
    pub(crate) key: Option<Expr>,
    pub(crate) command: TokenStream,
    /// The command as the author wrote it: `RecordPayment(OrderId(7)) { .. }`.
    pub(crate) written: TokenStream,
}

/// One thing that happened: the aggregate, its key (none for an aggregate alone), the command and
/// the event with its fields.
type DomainEventRow = (Ident, Option<Expr>, Ident, Ident, TokenStream);

/// A scenario whose command is carried out, and everything it gives.
pub(crate) struct Carried {
    /// What changed; `None` for `then: nothing`.
    pub(crate) then: Option<ContextValue>,
    pub(crate) happened: Vec<DomainEventRow>,
    pub(crate) outside: Vec<(Ident, TokenStream)>,
    /// Each command put off: its name, its key (none for an aggregate alone), the command, and
    /// why it is put off.
    pub(crate) later: Vec<(Ident, Option<Expr>, TokenStream, Ident)>,
    pub(crate) reply: TokenStream,
    /// `then`, `events`, `outside` and `reply`, each as the author wrote it.
    pub(crate) written: [TokenStream; 4],
    /// The names of the fields `then`, `events`, `outside`, `later` and `reply`, where a part of
    /// the ending that does not hold is reported; `later` at the scenario's name where it is not
    /// written.
    pub(crate) keys: [Ident; 5],
    /// Whether `later` is written.
    pub(crate) puts_off: bool,
    /// The lemma written by hand that proves the ending (`proved by <lemma>`), for a chain no walk
    /// of the block takes.
    pub(crate) proved_by: Option<Ident>,
}

/// Where a scenario starts.
pub(crate) enum Given {
    /// `initial`: the context before anything happened. The word, where it is reported.
    Initial(Ident),
    /// `after <scenario>`: the context the scenario named ends in.
    After(Ident),
    /// `supposing <context>`: a context written out, which no command need reach. The word, and
    /// the context.
    Supposed(Ident, ContextValue),
}

impl Given {
    /// The context written out, for a supposed one.
    pub(crate) fn written(&self) -> Option<&ContextValue> {
        match self {
            Given::Supposed(_, value) => Some(value),
            Given::Initial(_) | Given::After(_) => None,
        }
    }
}

pub(crate) enum Ending {
    Carried(Box<Carried>),
    /// The case of the context's `Rejection`: a refusal of the frame (`NotFound`,
    /// `AlreadyExists`, `ChainRejected`), or the command's own, and then its error: the command,
    /// the error, and what it carries as written (`{ owed: Paise(5000000) }`), when it carries
    /// anything.
    Rejected(Ident, Option<(Ident, Ident, Option<proc_macro2::Group>)>),
    Untrue,
    Unauthorized,
}

pub(crate) struct Scenario {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// Whether the scenario writes a text with its content, `Address("12 Mill Lane")`: then each
    /// of its proofs uses the frame's lemmas that tell two texts apart.
    pub(crate) writes_text: bool,
    /// The word `given`, where an aggregate of it that breaks the invariant of its state is
    /// reported.
    pub(crate) given_key: Option<Ident>,
    pub(crate) given: Option<Given>,
    pub(crate) when: Sent,
    pub(crate) ending: Ending,
}

fn listed<T>(
    input: ParseStream<'_>,
    place: &Place,
    each: impl Fn(ParseStream<'_>) -> syn::Result<T>,
) -> syn::Result<Vec<T>> {
    place.group(
        input,
        Delimiter::Bracket,
        "the list in square brackets, `[]` when it is empty",
    )?;
    let inside;
    syn::bracketed!(inside in input);
    let mut out = Vec::new();
    while !inside.is_empty() {
        out.push(each(&inside)?);
        if inside.peek(Token![,]) {
            let _comma: Token![,] = inside.parse()?;
        }
    }
    Ok(out)
}

/// `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`, or `Adjust { .. }` without a key
/// for a command on an aggregate alone; a command that carries nothing by its name alone,
/// `Pack(OrderId(7))`.
fn routed(
    input: ParseStream<'_>,
    place: &Place,
) -> syn::Result<(Ident, Option<Expr>, TokenStream)> {
    let routed = place.name(input, "the name of the command")?;
    let key = if input.peek(syn::token::Paren) {
        let key;
        syn::parenthesized!(key in input);
        let read = place.expr(&key)?;
        place.ended(&key, &format!("nothing after the key of `{routed}`"))?;
        Some(read)
    } else {
        None
    };
    if !input.peek(syn::token::Brace) {
        return Ok((routed.clone(), key, quote! { #routed }));
    }
    let fields: proc_macro2::Group = input.parse()?;
    crate::bounded_context::no_empty_fields(&routed, &fields)?;
    Ok((routed.clone(), key, quote! { #routed #fields }))
}

/// What follows `given:`: `initial`, `after <scenario>`, or `supposing <context> { .. }`.
fn given(input: ParseStream<'_>, name: &Ident) -> syn::Result<Given> {
    let forms = "`given: initial,` (the context before anything happened), `given: after \
                 <scenario>,` (the context that scenario ends in), or `given: supposing Shop { .., \
                 rest: empty },` (a context written out, which no command need reach)";
    if is_word(input, "initial") && !input.peek2(syn::token::Brace) {
        return Ok(Given::Initial(input.parse()?));
    }
    if is_word(input, "after") && !input.peek2(syn::token::Brace) {
        let after: Ident = input.parse()?;
        if !input.peek(Ident) {
            return Err(syn::Error::new(
                after.span(),
                "name the scenario whose ending this one starts from: `given: after \
                 a_paid_order_is_packed_in_the_same_unit_of_work,`",
            ));
        }
        let earlier: Ident = input.parse()?;
        if earlier == *name {
            return Err(syn::Error::new(
                earlier.span(),
                format!(
                    "`{name}` cannot start where it ends itself: name the scenario before it, \
                     `given: after <scenario>,`, or start from `given: initial,`"
                ),
            ));
        }
        return Ok(Given::After(earlier));
    }
    if is_word(input, "supposing") && !input.peek2(Token![,]) {
        let word: Ident = input.parse()?;
        let supposed = ContextValue::read(
            input,
            &Place::new(
                "scenario",
                format!("in the context `{name}` supposes, after `given: supposing`"),
                "given: supposing Shop { orders: { OrderId(7) => Order::Paid }, rest: empty },",
            ),
            OutAt::Supposed,
        )?;
        if let Some(Rest::After(_, earlier)) = &supposed.rest
            && earlier == name
        {
            return Err(syn::Error::new(
                earlier.span(),
                format!(
                    "`{name}` cannot start where it ends itself: name the scenario before it, \
                     `rest: after <scenario>`, or write `rest: empty`"
                ),
            ));
        }
        return Ok(Given::Supposed(word, supposed));
    }
    if input.peek(Ident) && input.peek2(syn::token::Brace) {
        let context: Ident = input.fork().parse()?;
        return Err(syn::Error::new(
            context.span(),
            format!(
                "a context written out is supposed, not reached by any command: say so, `given: \
                 supposing {context} {{ .., rest: empty }},`, and the document says it too; or start where \
                 the context is, {forms}. A scenario an example of the bounded context names \
                 starts from `initial` or `after` another"
            ),
        ));
    }
    Err(crate::fields::here(
        input,
        format!("`given` is one of {forms}"),
    ))
}

impl Parse for Scenario {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let writes_text = crate::formula::writes_a_text(&input.fork().parse::<TokenStream>()?);
        let docs = docs(input)?;
        let head = Place::new(
            "scenario",
            "in the head of the block",
            "a_paid_order_is_packed_in_the_same_unit_of_work { given: .., when: .., .. }",
        );
        let name = head.name(input, "the name of the scenario after its doc comment")?;
        let block = Block {
            macro_name: "scenario",
            name: name.to_string(),
            fields: FIELDS,
        };
        head.group(
            input,
            Delimiter::Brace,
            &format!("the fields of `{name}` in braces after its name"),
        )?;
        // The values `let` names are read in place of their names before anything else.
        let body: proc_macro2::Group = input.parse()?;
        let body = crate::fields::named_values(
            &body,
            &head.at(
                format!("in a `let` of `{name}`"),
                "let address = Address(\"12 Mill Lane\");",
            ),
            WORDS,
        )?;
        let (given_key, given, when, ending) = syn::parse::Parser::parse2(
            |outer: ParseStream<'_>| {
                let input;
                syn::braced!(input in outer);
                let read = fields_of(&input, &name, &block, &head)?;
                block.end(&input)?;
                Ok(read)
            },
            quote! { #body },
        )?;
        if given.is_none() && !matches!(ending, Ending::Unauthorized) {
            return Err(syn::Error::new(name.span(), block.missing("given")));
        }
        // Whether an actor may send a command is decided by `sent by` on the actor and the
        // command alone, so a scenario that turns an actor away starts from no context: one way
        // to write it.
        if let (Some(key), Ending::Unauthorized) = (&given_key, &ending) {
            return Err(syn::Error::new(
                key.span(),
                format!(
                    "`scenario!` for `{name}` ends `unauthorized`, and writes a `given`: whether an \
                     actor may send a command is decided by `sent by` on the actor and the command \
                     alone, in no context, so a scenario that turns an actor away writes none; \
                     delete `given: ..,`, and start with `when:`"
                ),
            ));
        }
        Ok(Scenario {
            docs,
            name,
            writes_text,
            given_key,
            given,
            when,
            ending,
        })
    }
}

/// What a scenario reads in its braces, after its `let`s.
type Fields = (Option<Ident>, Option<Given>, Sent, Ending);

/// The fields of the scenario `name`, after its `let`s.
fn fields_of(
    input: ParseStream<'_>,
    name: &Ident,
    block: &Block,
    head: &Place,
) -> syn::Result<Fields> {
    let (given_key, given) = if is_word(input, "when") {
        (None, None)
    } else {
        let begin = input.cursor();
        let key = block.key_colon(input, "given")?;
        let given = given(input, name)?;
        end_of_entry(input, begin, Ends::Comma)?;
        (Some(key), Some(given))
    };
    let begin = input.cursor();
    let when_key = block.key_colon(input, "when")?;
    let when = block.place("when");
    let actor = when.name(input, "the actor who sends the command")?;
    let carries = if input.peek(syn::token::Paren) {
        let held;
        syn::parenthesized!(held in input);
        let value: Expr = held.parse().map_err(|error| {
            syn::Error::new(
                error.span(),
                format!(
                    "write the value `{actor}` carries, who it is: `{actor}(BuyerId(1)) sends \
                     PlaceOrder(OrderId(7)) {{ buyer: BuyerId(1) }}`"
                ),
            )
        })?;
        if !held.is_empty() {
            return Err(crate::fields::here(
                &held,
                format!("an actor carries one value: `{actor}(BuyerId(1)) sends ..`"),
            ));
        }
        Some(value)
    } else {
        None
    };
    word(
        input,
        "sends",
        "write `Actor sends Command(key) { .. }`, or `Actor(BuyerId(1)) sends Command(key) { .. }` \
         for an actor that carries who it is",
    )?;
    let ((command_name, key, command), command_written) =
        crate::fields::written(input, |input| routed(input, &when))?;
    // The command is data of a formula: each operation of a value in it names its formula.
    let key = match key {
        Some(key) => Some(syn::parse2::<Expr>(crate::formula::formula(
            &quote! { #key },
        ))?),
        None => None,
    };
    let command = crate::formula::formula(&command);
    end_of_entry(input, begin, Ends::Comma)?;
    let when = Sent {
        word: when_key,
        actor,
        carries,
        routed: command_name,
        key,
        command,
        written: command_written,
    };

    let begin = input.cursor();
    let ending = if is_word(input, "unauthorized") {
        let _unauthorized: Ident = input.parse()?;
        end_of_entry(input, begin, Ends::Comma)?;
        Ending::Unauthorized
    } else if is_word(input, "untrue") {
        let _untrue: Ident = input.parse()?;
        end_of_entry(input, begin, Ends::Comma)?;
        Ending::Untrue
    } else if is_word(input, "rejected") {
        let _rejected: Ident = input.parse()?;
        let place = head.at(
            format!("in `rejected` of `{name}`"),
            "rejected: Repay::MoreThanOwed { owed: Paise(5000000) },    or    rejected: NotFound,",
        );
        let _colon: Token![:] = place.token(input, "`:` after `rejected`")?;
        let first = place.name(
            input,
            "the command and its error, or the frame's refusal: `NotFound`, `AlreadyExists` or \
             `ChainRejected`",
        )?;
        let ending = if input.peek(Token![::]) {
            let _path: Token![::] = input.parse()?;
            let error = place.name(input, &format!("the error of `{first}` after `::`"))?;
            let carries = if input.peek(syn::token::Brace) {
                let group = input.parse::<proc_macro2::Group>()?;
                stated(&group.stream(), "rejected")?;
                Some(group)
            } else {
                None
            };
            if first != when.routed {
                return Err(syn::Error::new(
                    first.span(),
                    format!(
                        "the command is `{}`: name one of its own errors, \
                         `rejected: {}::{error}`",
                        when.routed, when.routed
                    ),
                ));
            }
            Ending::Rejected(first.clone(), Some((first, error, carries)))
        } else if REFUSALS.iter().any(|(refusal, _)| first == refusal) {
            Ending::Rejected(first, None)
        } else if first == "NotCarriedOut" {
            // Renamed: the rejection now says why.
            return Err(syn::Error::new(
                first.span(),
                format!(
                    "`NotCarriedOut` is no longer a rejection: a rejection says why. Name the \
                     refusal you mean: {}",
                    refusals()
                ),
            ));
        } else {
            return Err(syn::Error::new(
                first.span(),
                format!(
                    "a rejection is one of the command's own errors, \
                     `rejected: {}::{first}`, or a refusal of the frame: {}",
                    when.routed,
                    refusals()
                ),
            ));
        };
        end_of_entry(input, begin, Ends::Comma)?;
        ending
    } else {
        let begin = input.cursor();
        let then_key = block.key_colon(input, "then")?;
        let (then, then_written) = crate::fields::written(input, |input| {
            if is_word(input, "nothing") && !input.peek2(syn::token::Brace) {
                let _nothing: Ident = input.parse()?;
                Ok(None)
            } else {
                ContextValue::read(input, &block.place("then"), OutAt::Then).map(Some)
            }
        })?;
        stated(&then_written, "then")?;
        end_of_entry(input, begin, Ends::Comma)?;
        let begin = input.cursor();
        let happened_key = block.key_colon(input, "events")?;
        let place = block.place("events");
        let line = place.at(
            format!("in an entry of `events` of `{name}`"),
            "Order(OrderId(7)): RecordPayment::Paid { address: Address(\"12 Mill Lane\"), items: Quantity(2) },",
        );
        let (happened, happened_written) = crate::fields::written(input, |input| {
            listed(input, &place, |input| {
                let aggregate = line.name(input, "the aggregate the event happened to")?;
                // An aggregate alone is named by no key: `Book: Post::Posted { .. }`.
                let key = if input.peek(syn::token::Paren) {
                    let key;
                    syn::parenthesized!(key in input);
                    let read = line.expr(&key)?;
                    line.ended(&key, &format!("nothing after the key of `{aggregate}`"))?;
                    Some(read)
                } else {
                    None
                };
                let _colon: Token![:] = line.token(
                    input,
                    &format!("`:` after `{aggregate}` and its key, then the command and the event"),
                )?;
                let command = line.name(input, "the command whose event it is")?;
                let _path: Token![::] =
                    line.token(input, &format!("`::` and the event after `{command}`"))?;
                let event = line.name(input, &format!("the event of `{command}` after `::`"))?;
                let fields = if input.peek(syn::token::Brace) {
                    let group: proc_macro2::Group = input.parse()?;
                    crate::formula::formula(&quote! { #group })
                } else {
                    TokenStream::new()
                };
                Ok((aggregate, key, command, event, fields))
            })
        })?;
        stated(&happened_written, "events")?;
        end_of_entry(input, begin, Ends::Comma)?;
        if crate::fields::is_key(input, "sent") {
            let sent: Ident = input.parse()?;
            return Err(syn::Error::new(
                sent.span(),
                "the requests the policies send out are written `outside: [..]`, the word of the \
                 policy that sends them, as `later` is: `outside: [AskPayment(OrderId(7))],`",
            ));
        }
        let begin = input.cursor();
        let outside_key = block.key_colon(input, "outside")?;
        let place = block.place("outside");
        let (outside, outside_written) = crate::fields::written(input, |input| {
            listed(input, &place, |input| {
                let request = place.name(input, "the request sent out")?;
                place.group(
                    input,
                    Delimiter::Parenthesis,
                    &format!("the arguments of `{request}` in parentheses"),
                )?;
                let arguments: proc_macro2::Group = input.parse()?;
                Ok((request, crate::formula::formula(&quote! { #arguments })))
            })
        })?;
        stated(&outside_written, "outside")?;
        end_of_entry(input, begin, Ends::Comma)?;
        // `later` is written only where the chain puts a command off.
        let (later_key, later) = if crate::fields::is_key(input, "later") {
            let begin = input.cursor();
            let later_key = block.key_colon(input, "later")?;
            let place = block.place("later");
            let entry = place.at(
                format!("in an entry of `later` of `{name}`"),
                "later: [Settle(LoanId(1)) because HotAggregate],",
            );
            let (later, later_written) = crate::fields::written(input, |input| {
                listed(input, &place, |input| {
                    let (routed, key, command) = routed(input, &entry)?;
                    word(
                        input,
                        "because",
                        "a command put off says why: `because HotAggregate`",
                    )?;
                    let reason = entry.name(input, "the reason after `because`")?;
                    Ok((routed, key, command, reason))
                })
            })?;
            if later.is_empty() {
                return Err(syn::Error::new(
                    later_key.span(),
                    "`later: []` says that nothing is put off, which a scenario says by writing no \
                     `later`: delete it; `later` is written only where the chain puts a command \
                     off, `later: [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],`",
                ));
            }
            stated(&later_written, "later")?;
            end_of_entry(input, begin, Ends::Comma)?;
            (later_key, later)
        } else {
            (Ident::new("later", name.span()), Vec::new())
        };
        let puts_off = !later.is_empty();
        let begin = input.cursor();
        let reply_key = block.key_colon(input, "reply")?;
        let place = block.place("reply").at(
            format!("in `reply` of `{name}`"),
            "reply: Done,    or    reply: Waiting(Payment(OrderId(7))),",
        );
        let reply_begin = input.fork();
        let reply_word = place.name(
            input,
            "`Done`, or `Waiting(..)` and what the actor waits for",
        )?;
        let reply = if reply_word == "Done" {
            quote_spanned! {reply_word.span()=> ::trustbelt_domain::reply::Reply::<Rejection, Awaited>::Done }
        } else if reply_word == "Waiting" {
            place.group(
                input,
                Delimiter::Parenthesis,
                "what the actor waits for in parentheses after `Waiting`",
            )?;
            let inside;
            syn::parenthesized!(inside in input);
            let waited = place.name(&inside, "what the actor waits for")?;
            let arguments: TokenStream = inside.parse()?;
            quote_spanned! {reply_word.span()=> ::trustbelt_domain::reply::Reply::<Rejection, Awaited>::Waiting(Awaited::#waited #arguments) }
        } else {
            return Err(syn::Error::new(
                reply_word.span(),
                "a reply is `Done` or `Waiting(..)`",
            ));
        };
        let reply_written = crate::fields::written(&reply_begin, |fork| {
            let _word: Ident = fork.parse()?;
            if fork.peek(syn::token::Paren) {
                let _group: proc_macro2::Group = fork.parse()?;
            }
            Ok(())
        })?
        .1;
        stated(&reply_written, "reply")?;
        end_of_entry(input, begin, Ends::Comma)?;
        // `proved by <lemma>`, written only where no walk of the block proves the ending.
        let proved_by = if crate::fields::is_word(input, "proved") {
            let begin = input.cursor();
            let _proved: Ident = input.parse()?;
            word(
                input,
                "by",
                "a lemma that proves the ending is named after `proved by`: `proved by \
                 lemma_two_entries_under_one_payment,`",
            )?;
            let lemma = block.place("proved by").name(
                input,
                "the lemma written by hand that proves the ending, after `proved by`",
            )?;
            end_of_entry(input, begin, Ends::Comma)?;
            Some(lemma)
        } else {
            None
        };
        Ending::Carried(Box::new(Carried {
            then,
            happened,
            outside,
            later,
            reply,
            written: [
                then_written,
                happened_written,
                outside_written,
                reply_written,
            ],
            keys: [then_key, happened_key, outside_key, later_key, reply_key],
            puts_off,
            proved_by,
        }))
    };
    Ok((given_key, given, when, ending))
}

/// Refuses an operation called in a part of an ending (`field`), `Day(100).later_by(Days(7))` or
/// `later_by(..)`: an ending states the value it expects, so that it checks the operation rather
/// than computing it again. A constant (`Attempts::THREE`) is a value.
fn stated(tokens: &TokenStream, field: &str) -> syn::Result<()> {
    let trees: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Ident(name)
                if name.to_string().starts_with(|c: char| c.is_lowercase())
                    && matches!(trees.get(at + 1), Some(proc_macro2::TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis) =>
            {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "`{name}(..)` is an operation, and `{field}` states the value the scenario \
                         expects, so that it checks the operation rather than computing it again: \
                         write the value, as `due: Day(107)`, not `due: Day(100).later_by(Days(7))`"
                    ),
                ));
            }
            proc_macro2::TokenTree::Group(group) => stated(&group.stream(), field)?,
            proc_macro2::TokenTree::Ident(_)
            | proc_macro2::TokenTree::Punct(_)
            | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
    Ok(())
}

/// Where a scenario starts, whether it ends in `then`, and what its `events` names, for the rules
/// that read every scenario of a crate together.
pub(crate) fn shape(scenario: &Scenario) -> crate::ScenarioShape {
    crate::ScenarioShape {
        name: scenario.name.clone(),
        start: match &scenario.given {
            Some(Given::Initial(word)) => crate::Start::Initial(word.clone()),
            Some(Given::After(earlier)) => crate::Start::After(earlier.clone()),
            Some(Given::Supposed(word, _)) => crate::Start::Supposed(word.clone()),
            None => crate::Start::Nowhere,
        },
        sent: (scenario.when.routed.clone(), scenario.when.key.is_some()),
        ends_in_then: matches!(scenario.ending, Ending::Carried(_)),
        events: match &scenario.ending {
            Ending::Carried(carried) => carried
                .happened
                .iter()
                .map(|(aggregate, _, command, event, _)| {
                    (aggregate.clone(), command.clone(), event.clone())
                })
                .collect(),
            Ending::Rejected(_, _) | Ending::Untrue | Ending::Unauthorized => Vec::new(),
        },
        supposed_after: match &scenario.given {
            Some(Given::Supposed(
                _,
                ContextValue {
                    rest: Some(Rest::After(_, earlier)),
                    ..
                },
            )) => Some(earlier.clone()),
            Some(Given::Supposed(_, _) | Given::Initial(_) | Given::After(_)) | None => None,
        },
    }
}

impl Scenario {
    /// Refuses a scenario without a doc comment: the document tells each story in its words.
    pub fn documented(&self) -> syn::Result<()> {
        documented(
            &self.docs,
            &self.name,
            "scenario",
            "the scenario",
            "/// The payment fails with attempts left: another payment is asked for.\n    a_failed_payment_asks_again_and_packs_nothing { .. }",
        )
    }
}

/// The context a scenario starts from, as its formulas read it.
struct Started {
    /// Its type: the context written out, or the context whose commands the scenario sends.
    context: TokenStream,
    /// Its value as a formula.
    value: TokenStream,
    /// What Verus is told to read a context written out: which keys each table holds.
    holds: Vec<TokenStream>,
}

/// The context of the commands a scenario sends, which a scenario that starts from a context
/// reached does not write out.
fn of_the_commands(span: proc_macro2::Span) -> TokenStream {
    quote_spanned! {span=> <External as ::trustbelt_domain::context::Commands>::Context }
}

fn start(given: &Given, given_fn: &TokenStream) -> syn::Result<Started> {
    Ok(match given {
        Given::Supposed(_, value) => {
            let mut holds = Vec::new();
            // A context supposed after a scenario is read as that scenario's ending is, with the
            // rows it names put in.
            // What Verus was told of that ending is said of `given`, with the tables written
            // here put back as the ending had them.
            if let Some(Rest::After(word, earlier)) = &value.rest {
                let at = word.span();
                let read = crate::names::of_scenario_at(earlier, crate::names::THEN_IS_READ, at);
                let reads = crate::names::of_scenario_at(earlier, crate::names::THEN_READS, at);
                let then = crate::names::of_scenario_at(earlier, crate::names::THEN_FN, at);
                let name = &value.name;
                let named: Vec<&Ident> = value.tables.iter().map(|(table, _)| table).collect();
                let back =
                    quote_spanned! {at=> #name { #(#named: (#then()).#named,)* ..#given_fn() } };
                holds.push(quote_spanned! {at=>
                    #read();
                    assert(#back == #then());
                    assert(#reads(#back));
                });
            }
            holds.extend(value.holds(&quote! { #given_fn() }, &[]));
            Started {
                context: {
                    let name = &value.name;
                    quote! { #name }
                },
                value: value.value(&Unnamed::Initial)?,
                holds,
            }
        }
        Given::Initial(word) => {
            let context = of_the_commands(word.span());
            Started {
                value: quote_spanned! {word.span()=>
                    <#context as ::trustbelt_domain::context::BoundedContext>::initial()
                },
                context,
                holds: Vec::new(),
            }
        }
        Given::After(earlier) => {
            let then = crate::names::of_scenario(earlier, crate::names::THEN_FN);
            let read = crate::names::of_scenario(earlier, crate::names::THEN_IS_READ);
            Started {
                context: of_the_commands(earlier.span()),
                value: quote_spanned! {earlier.span()=> #then() },
                holds: vec![quote_spanned! {earlier.span()=> #read(); }],
            }
        }
    })
}

/// For a scenario that starts from a context reached: the commands that lead to it from the
/// initial context, and the lemma that they reach it, each carried out, from the endings of the
/// scenarios before it. Nothing for a context supposed.
fn history(name: &Ident, given: &Given, context: &TokenStream, apart: &TokenStream) -> TokenStream {
    let history_def = crate::names::in_scenario(crate::names::HISTORY, name.span());
    let reached_def = crate::names::in_scenario(crate::names::IS_REACHED, name.span());
    let history_fn = crate::names::of_scenario(name, crate::names::HISTORY);
    let given_fn = crate::names::of_scenario(name, crate::names::GIVEN_FN);
    let frame = quote! { ::trustbelt_domain::context };
    let (commands, proof, at) = match given {
        Given::Supposed(_, _) => return TokenStream::new(),
        Given::Initial(word) => (
            quote! { ::vstd::prelude::Seq::<External>::empty() },
            quote! {},
            word.span(),
        ),
        Given::After(earlier) => {
            let span = earlier.span();
            let history = crate::names::of_scenario_at(earlier, crate::names::HISTORY, span);
            let command = crate::names::of_scenario_at(earlier, crate::names::COMMAND_FN, span);
            let reached = crate::names::of_scenario_at(earlier, crate::names::IS_REACHED, span);
            (
                quote_spanned! {span=> #history().push(#command()) },
                quote_spanned! {span=>
                    #reached();
                    #earlier();
                    #frame::lemma_reached_one_more::<#context>(#history(), #command());
                },
                span,
            )
        }
    };
    quote_spanned! {at=>
        /// The commands that lead from the initial context to the context the scenario starts
        /// from, first to last.
        pub open spec fn #history_def() -> ::vstd::prelude::Seq<External> {
            #commands
        }

        /// The context the scenario starts from is reached from the initial context by its
        /// history, each command true and carried out.
        pub proof fn #reached_def()
            ensures
                #frame::reached::<#context>(#history_fn()) == Some(#given_fn()),
        {
            #apart
            #proof
        }
    }
}

/// What the scenario asserts of the keys it writes in a table: each is another value.
fn distinct_keys(scenario: &Scenario) -> Vec<TokenStream> {
    let given = scenario
        .given
        .iter()
        .filter_map(Given::written)
        .flat_map(|given| given.distinct("the context `supposing` writes"));
    let then = match &scenario.ending {
        Ending::Carried(carried) => carried
            .then
            .iter()
            .flat_map(|then| then.distinct("the context `then:` writes"))
            .collect(),
        Ending::Rejected(_, _) | Ending::Untrue | Ending::Unauthorized => Vec::new(),
    };
    given.chain(then).collect()
}

/// Whether the scenario writes a lemma that each key it writes in a table is another value: when
/// a table it writes out holds two keys or more.
pub(crate) fn writes_keys_once(scenario: &Scenario) -> bool {
    !distinct_keys(scenario).is_empty()
}

pub fn expand(scenario: Scenario) -> syn::Result<TokenStream> {
    written(scenario).map(|(out, _)| out)
}

/// The names of the items a scenario writes beside its lemma in its file (`beside`), each with
/// the plain name its module gives it back: names the scenario takes there, besides its own.
pub(crate) fn written_beside(scenario: Scenario) -> syn::Result<Vec<(Ident, Ident)>> {
    written(scenario).map(|(_, names)| names)
}

/// What a scenario becomes, and the names of the items it writes beside its lemma.
fn written(scenario: Scenario) -> syn::Result<(TokenStream, Vec<(Ident, Ident)>)> {
    scenario.documented()?;
    let apart = crate::formula::texts_told_apart(scenario.writes_text);
    let name = &scenario.name;
    let docs = &scenario.docs;
    // Each function the scenario writes beside its lemma is written under the name it has in the
    // scenario's module (`*_def`), which `beside` joins to the scenario's, and is named through
    // the module, `a_paid_order::given()`.
    let at_name = |function: &str| crate::names::in_scenario(function, name.span());
    let actor_def = at_name(crate::names::ACTOR_FN);
    let command_def = at_name(crate::names::COMMAND_FN);
    let given_def = at_name(crate::names::GIVEN_FN);
    let then_def = at_name(crate::names::THEN_FN);
    let actor_fn = crate::names::of_scenario(name, crate::names::ACTOR_FN);
    let command_fn = crate::names::of_scenario(name, crate::names::COMMAND_FN);
    let given_fn = crate::names::of_scenario(name, crate::names::GIVEN_FN);
    let then_fn = crate::names::of_scenario(name, crate::names::THEN_FN);
    let Sent {
        word: when_key,
        actor,
        carries,
        routed,
        key,
        command,
        written: _,
    } = &scenario.when;
    // The value the actor carries is data of a formula, as the command is.
    let actor_value = match carries {
        Some(value) => {
            let value = crate::formula::formula(&quote! { #value });
            quote_spanned! {actor.span()=> Actor::#actor(#value) }
        }
        None => quote_spanned! {actor.span()=> Actor::#actor },
    };
    // The command with its key, or the command alone on an aggregate alone, which `Meets` names
    // by `()`.
    let (sent_command, met_key) = match key {
        Some(key) => (
            quote! { External::#routed(#key, #command) },
            quote! { #key },
        ),
        None => (quote! { External::#routed(#command) }, quote! { () }),
    };
    let mut out = quote_spanned! {name.span()=>
        /// The actor of the scenario.
        pub open spec fn #actor_def() -> Actor {
            #actor_value
        }

        /// The command of the scenario.
        pub open spec fn #command_def() -> External {
            #sent_command
        }
    };
    // Each key of a table written out is another key: a lemma of its own, each pair asserted at
    // the line of the later key.
    let distinct = distinct_keys(&scenario);
    if writes_keys_once(&scenario) {
        let once = at_name(crate::names::WRITES_EACH_KEY_ONCE);
        out.extend(quote_spanned! {name.span()=>
            /// Each key the scenario writes in a table is another value.
            pub proof fn #once() {
                #apart
                #(#distinct)*
            }
        });
    }
    // A context supposed: every aggregate of it keeps the invariant of its state, a lemma of its
    // own at `given`, each aggregate asserted at its own line, so that a scenario starts from a
    // steady context. It may break an invariant of the context across aggregates (a rejection
    // inside a chain is shown so). A context reached is sound, by the frame's theorem, and so
    // steady.
    if let (Some(given_key), Some(Given::Supposed(_, given))) =
        (&scenario.given_key, &scenario.given)
    {
        let context = &given.name;
        let consistent = given.consistent(
            "the context `supposing` writes",
            "a scenario starts from a steady context, each aggregate as the invariant of its state \
             allows, though it may break an invariant across them",
        )?;
        let steady = crate::names::in_scenario(crate::names::GIVEN_IS_STEADY, given_key.span());
        let given_value = given.value(&Unnamed::Initial)?;
        // A context supposed after a scenario holds what that scenario ends in, which is reached
        // from the initial context, and so sound and steady, by the frame's theorem.
        let reached = match &given.rest {
            Some(Rest::After(word, earlier)) => {
                let at = word.span();
                let history = crate::names::of_scenario_at(earlier, crate::names::HISTORY, at);
                let command = crate::names::of_scenario_at(earlier, crate::names::COMMAND_FN, at);
                let is_reached =
                    crate::names::of_scenario_at(earlier, crate::names::IS_REACHED, at);
                let then = crate::names::of_scenario_at(earlier, crate::names::THEN_FN, at);
                let read = crate::names::of_scenario_at(earlier, crate::names::THEN_IS_READ, at);
                let mut lemma = earlier.clone();
                lemma.set_span(at);
                quote_spanned! {at=>
                    #is_reached();
                    #lemma();
                    #read();
                    ::trustbelt_domain::context::lemma_reached_one_more::<#context>(#history(), #command());
                    ::trustbelt_domain::context::lemma_reached_is_sound::<#context>(#history().push(#command()));
                    <#context as ::trustbelt_domain::context::Sound>::sound_is_every_invariant_kept(#then());
                }
            }
            Some(Rest::Empty(_)) | None => quote! {},
        };
        // The rest of `steady`, once every aggregate is consistent: the list of each listed table
        // holds the keys of its table, which the scenario does not know, so it is asserted whole,
        // at the first list written, or at `given` where the context writes none.
        let places = given.places(&given_value);
        let at = given
            .tables
            .iter()
            .find(|(_, held)| matches!(held, Held::List(_)))
            .map_or(given_key.span(), |(list, _)| list.span());
        let lists = crate::told::assert(
            at,
            "a list of keys in the context `supposing` writes does not hold the key of each \
             aggregate of its table once and no other key: the bounded context keeps the keys of a \
             table listed in a list (`loans: Loan by LoanId, listed in opened`) in that list, each \
             once, in the order their aggregates were created, and a scenario starts from a steady \
             context; write the list beside its table, with the key of each aggregate written \
             there (`opened: [LoanId { application: ApplicationId(1) }]`)",
            &quote_spanned! {at=> <#context as ::trustbelt_domain::context::BoundedContext>::steady(&#given_value) },
        );
        out.extend(quote_spanned! {given_key.span()=>
            /// Every aggregate the command of the scenario meets keeps the invariant of its state,
            /// and the list of each listed table holds the keys of its table.
            pub proof fn #steady()
                ensures
                    <#context as ::trustbelt_domain::context::BoundedContext>::steady(&#given_value),
            {
                #apart
                #reached
                #(#consistent)*
                #(#places)*
                #lists
            }
        });
    }
    // The context the scenario starts from: its type, its value, and what Verus is told to read
    // a context written out. A context reached is named through its commands, since the scenario
    // writes no context of its own there.
    let started = match &scenario.given {
        Some(given) => Some(start(given, &given_fn)?),
        None => None,
    };
    if let (Some(given), Some(Started { context, .. })) = (&scenario.given, &started) {
        out.extend(history(name, given, context, &apart));
    }
    // The facts the command carries are true of the context it meets, a part of its own at `when`.
    let facts_def = crate::names::in_scenario(crate::names::FACTS_HOLD, when_key.span());
    let facts_fn = crate::names::of_scenario_at(name, crate::names::FACTS_HOLD, when_key.span());
    let mut facts = quote! {};
    let mut facts_call = quote! {};
    if let Some(Started {
        context,
        value,
        holds,
    }) = &started
        && !matches!(scenario.ending, Ending::Untrue)
    {
        out.extend(quote_spanned! {name.span()=>
            /// The context the command of the scenario meets.
            pub open spec fn #given_def() -> #context {
                #value
            }
        });
        let at = when_key.span();
        let told = crate::told::assert(
            at,
            &format!(
                "the facts `{routed}` carries are false of the context it meets: write a `given` \
                 they are true of, or end the scenario `untrue`, which states that the command is \
                 refused for them"
            ),
            &quote_spanned! {at=> <#context as ::trustbelt_domain::context::BoundedContext>::truthful(&#given_fn(), &#command_fn()) },
        );
        out.extend(quote_spanned! {at=>
            /// The facts the command of the scenario carries are true of the context it meets.
            pub proof fn #facts_def()
                ensures
                    <#context as ::trustbelt_domain::context::BoundedContext>::truthful(&#given_fn(), &#command_fn()),
            {
                #apart
                #(#holds)*
                #told
            }
        });
        facts = quote! { <#context as ::trustbelt_domain::context::BoundedContext>::truthful(&#given_fn(), &#command_fn()), };
        facts_call = quote! { #facts_fn(); };
    }
    let carried = quote! { ::trustbelt_domain::context::carried };
    let group = crate::names::fixed(crate::names::GROUP_CONTEXT);
    let routed_sent = quote! { ::trustbelt_domain::context::Routed::External(#command_fn()) };
    // The chain, walked with the frame's lemmas, in the two shapes the examples have: a line of
    // commands, each issued at once by the event of the one before, first and alone
    // (`lemma_one_command_follows`), down to the last, whose event leads to nothing at once; and a
    // command whose event issues several things, each request, command put off, and command
    // carried out at once that leads to nothing at once, an attempt rejected included, taken one
    // link at a time (`lemma_link`); a command for each element of a list the first event carries
    // (`each`) is that shape, with a link for each element. Each lemma is called only where
    // what it requires holds, and
    // says what it gives only where the chain has its shape, so that a chain that is rejected, or
    // that is not what the ending says, fails at the part of the ending it makes false, with that
    // part's message. What a command whose event leads to nothing at once sends out and puts off
    // is read from the policy of its event (`lemma_quiet_or_rejected`), as far as it goes.
    // Each part of an ending walks the chain with the frame's lemmas that state that part alone
    // (`part`: `context`, `happened`, `outbox` or `later`), and reads only the formulas of that
    // part, so that Verus does not read the others; a rejected chain, which states no part, with
    // those that state the whole (`None`).
    let walk = |shape: &Walked, context: &TokenStream, part: Option<&str>| {
        let frame = quote! { ::trustbelt_domain::context };
        let named = |lemma: &str| match part {
            Some(part) => Ident::new(&format!("{lemma}_{part}"), proc_macro2::Span::call_site()),
            None => Ident::new(lemma, proc_macro2::Span::call_site()),
        };
        let quiet = named("lemma_quiet_or_rejected");
        let gives = named("lemma_one_command_follows");
        let command_type = quote! {
            #frame::Routed::<<#context as #frame::BoundedContext>::External, <#context as #frame::BoundedContext>::Internal>
        };
        let given = quote! { #given_fn() };
        let first_event = &shape.first_event;
        // The line: `shape.line` commands at most; where a command does not issue one command at
        // once, first and alone, it is read as one that leads to nothing at once.
        let last = shape.line.max(1) - 1;
        let mut line = {
            let here = crate::fields::own(&format!("context_{last}"));
            let acting = crate::fields::own(&format!("command_{last}"));
            quote! { #frame::#quiet::<#context>(#here, #acting); }
        };
        let first_context = crate::fields::own("context_0");
        let first_command = crate::fields::own("command_0");
        // The command whose event issues several things: `shape.issued` links at most.
        let mut star = quote! {};
        if shape.issued > 0 {
            let done = crate::fields::own("done");
            let thens = crate::fields::own("thens");
            let chain = |at: usize| crate::fields::own(&format!("chain_{at}"));
            let start = chain(0);
            let mut inner = quote! {
                #frame::lemma_carried_reacts::<#context>(#first_context, #first_command);
                let #start = #frame::begun::<#context>(#done);
            };
            for at in 0..shape.issued {
                let so_far = chain(at);
                let next = chain(at + 1);
                let index = proc_macro2::Literal::usize_unsuffixed(at);
                inner.extend(quote! {
                    if #index < (#first_event).issued_one_by_one() && #index < #thens.len() {
                        #frame::lemma_link::<#context>(#so_far, #thens, #index);
                        if #thens[#index] is Now {
                            #frame::#quiet::<#context>(#so_far.context, #frame::Routed::Internal(#thens[#index]->Now_0));
                        }
                        if #thens[#index] is Attempt {
                            #frame::#quiet::<#context>(#so_far.context, #frame::Routed::Internal(#thens[#index]->Attempt_0));
                        }
                    }
                    let #next = #frame::linked_at::<#context>(#so_far, #thens, #index);
                });
            }
            star.extend(quote! {
                let #done = <#context as #frame::BoundedContext>::step(#first_context, #first_command)->Ok_0;
                let #thens = <#context as #frame::BoundedContext>::reaction(#done.1->Some_0);
                #inner
            });
        }
        for level in (0..last).rev() {
            let here = crate::fields::own(&format!("context_{level}"));
            let acting = crate::fields::own(&format!("command_{level}"));
            let next_context = crate::fields::own(&format!("context_{}", level + 1));
            let next_command = crate::fields::own(&format!("command_{}", level + 1));
            // The step and what its event issues, each named once: Verus keeps a record of every
            // call that names the context's traits, for each module it proves, so a term written
            // again at each of its uses costs memory that grows with the context.
            let step = crate::fields::own(&format!("step_{level}"));
            let first = crate::fields::own(&format!("issued_{level}"));
            let deeper = line.clone();
            line = quote! {
                let #step = <#context as #frame::BoundedContext>::step(#here, #acting);
                let #first = <#context as #frame::BoundedContext>::reaction(#step->Ok_0.1->Some_0);
                if #step is Ok && #step->Ok_0.1 is Some && #first.len() > 0 && #first[0] is Now
                    && #frame::leads_with::<#context>(#first, #first[0]->Now_0)
                    && <#context as #frame::BoundedContext>::weight(#command_type::Internal(#first[0]->Now_0))
                        < <#context as #frame::BoundedContext>::weight(#acting)
                {
                    #frame::#gives::<#context>(#here, #acting, #first[0]->Now_0);
                    let #next_context = #step->Ok_0.0;
                    let #next_command = #command_type::Internal(#first[0]->Now_0);
                    #deeper
                } else {
                    #frame::#quiet::<#context>(#here, #acting);
                }
            };
        }
        // What the policy of an event sends out and puts off is read as far as the ending counts.
        let reactions = proc_macro2::Literal::usize_unsuffixed(shape.read_out);
        let sent_fuel = quote! {
            reveal_with_fuel(#frame::requests_in, #reactions);
        };
        let later_fuel = quote! {
            reveal_with_fuel(#frame::put_off_in, #reactions);
        };
        let fuel = match part {
            None => quote! { #sent_fuel #later_fuel },
            Some("outbox") => sent_fuel,
            Some("later") => later_fuel,
            Some(_) => quote! {},
        };
        let start = quote! {
            #fuel
            let #first_context = #given;
            let #first_command = #routed_sent;
        };
        // Which shape is walked is told by the policy of the first event as the ending writes it
        // (`issued_one_by_one`).
        let several = quote! { (#first_event).issued_one_by_one() > 0 };
        Walks {
            start,
            line,
            star,
            several,
        }
    };
    // The chain walked depth first, the order its events happen in, one thing issued at a time,
    // for `links` links after the step of its command (`lemma_walk_begins`, then `lemma_walk_on`
    // for each link), never unfolding `carried`: the walk reads the shape of the chain from the
    // policies of the events it meets, on the scenario's values, each link read by the frame's
    // `group_walk` for the values it has, so that it is the same walk for a chain of any shape and
    // calls no lemma under a condition. It is taken where neither of the two walks above is
    // (`expand`, the parts of an ending), as far as `DEPTH_FIRST_EVENTS`.
    let walk_depth_first = |links: usize, context: &TokenStream| {
        let frame = quote! { ::trustbelt_domain::context };
        let step = |at: usize| crate::fields::own(&format!("walk_{at}"));
        let first = step(0);
        let mut out = quote! {
            #frame::lemma_walk_begins::<#context>(#given_fn(), #routed_sent);
            let #first = #frame::walk_begun::<#context>(#given_fn(), #routed_sent);
        };
        for at in 0..links {
            let here = step(at);
            let next = step(at + 1);
            out.extend(quote! {
                #frame::lemma_walk_on::<#context>(#here);
                let #next = #frame::walked_on::<#context>(#here);
            });
        }
        let last = step(links);
        out.extend(quote! { #frame::lemma_walk_on::<#context>(#last); });
        out
    };
    // The chain walked depth first for `links` links, as one term: `walked_on` of the walk before,
    // from the step of the command.
    let walked_for = |links: usize, context: &TokenStream| {
        let frame = quote! { ::trustbelt_domain::context };
        let mut term = quote! { #frame::walk_begun::<#context>(#given_fn(), #routed_sent) };
        for _ in 0..links {
            term = quote! { #frame::walked_on::<#context>(#term) };
        }
        term
    };
    // The names the block writes beside the author's values, which the author's text does not
    // read: its own, so that a value of the author's never names one, each at the place the
    // plain name had, so that what Verus says of it is said there.
    let done = crate::fields::own("done");
    // The command's name, for the messages, before the name is taken by what it is sent as.
    let sent_name = routed.to_string();
    let may_send = crate::told::assert(
        name.span(),
        &format!(
            "`{actor}` may not send `{routed}`: its `sent by` leaves `{actor}` out, or asks another \
             value of it; name an actor it permits, or end the scenario `unauthorized`"
        ),
        &quote_spanned! {name.span()=> #actor_fn().may_send(#command_fn()) },
    );
    let lemma = match &scenario.ending {
        Ending::Unauthorized => {
            let told = crate::told::assert(
                name.span(),
                &format!(
                    "`{actor}` may send `{routed}`, and the scenario says `unauthorized`: name an \
                     actor that `sent by` of `{routed}` leaves out"
                ),
                &quote_spanned! {name.span()=> !#actor_fn().may_send(#command_fn()) },
            );
            quote_spanned! {name.span()=>
                #(#docs)*
                pub proof fn #name()
                    ensures
                        !#actor_fn().may_send(#command_fn()),
                {
                    #apart
                    #told
                }
            }
        }
        Ending::Untrue => {
            let Started {
                context,
                value,
                holds,
            } = started.as_ref().expect(
                "a scenario that is not `unauthorized` has `given`, checked when it is read",
            );
            let untrue = crate::told::assert(
                name.span(),
                &format!(
                    "the facts `{routed}` carries are true of the context it meets, and the \
                     scenario says `untrue`: write a `given` they are false of"
                ),
                &quote_spanned! {name.span()=> !<#context as ::trustbelt_domain::context::BoundedContext>::truthful(&#given_fn(), &#command_fn()) },
            );
            out.extend(quote_spanned! {name.span()=>
                /// The context the command of the scenario meets.
                pub open spec fn #given_def() -> #context {
                    #value
                }
            });
            quote_spanned! {name.span()=>
                #(#docs)*
                pub proof fn #name()
                    ensures
                        #actor_fn().may_send(#command_fn()),
                        !<#context as ::trustbelt_domain::context::BoundedContext>::truthful(&#given_fn(), &#command_fn()),
                {
                    #apart
                    #(#holds)*
                    #may_send
                    #untrue
                }
            }
        }
        Ending::Rejected(rejection, error) => {
            let context = &started.as_ref().map(|s| s.context.clone());
            // A rejected chain states nothing of its links, so it is walked as far as a chain is
            // rejected a level in: its own step, the one command its event issues, or any of the
            // things its event issues, in whatever order the row writes them.
            let walk = {
                let first_event = quote! {
                    <#context as ::trustbelt_domain::context::BoundedContext>::step(#given_fn(), #routed_sent)->Ok_0.1->Some_0
                };
                let Walks {
                    start,
                    line,
                    star,
                    several,
                } = walk(
                    &Walked::of_rejection(first_event),
                    &quote! { #context },
                    None,
                );
                quote! { #start if #several { #star } else { #line } }
            };
            // The command's own error, in the aggregate it meets; and the rejection the chain
            // gives, its case of `Rejection` with that error, or the frame's refusal named.
            let (rejected_by, rejected_by_proof, rejected_with, shown) = match error {
                Some((cmd, error, carries)) => {
                    let met = crate::fields::own_at("aggregate", error.span());
                    let error_type = crate::names::error_of(cmd);
                    let holds = started
                        .as_ref()
                        .map(|s| s.holds.clone())
                        .unwrap_or_default();
                    let lemma_def =
                        crate::names::in_scenario(crate::names::ERROR_HOLDS, error.span());
                    let lemma =
                        crate::names::of_scenario_at(name, crate::names::ERROR_HOLDS, error.span());
                    // What the error carries is data of a formula, as the command is.
                    let carried = match carries {
                        Some(group) => crate::formula::formula(&quote! { #group }),
                        None => TokenStream::new(),
                    };
                    let stated = quote_spanned! {error.span()=>
                        <#context as ::trustbelt_domain::context::Meets<#cmd>>::meets(#given_fn(), #met_key) matches Some(#met)
                            && <#cmd as ::trustbelt_domain::decider::Decider>::decided(&#met, &(#command))
                                == Err::<Option<<#cmd as ::trustbelt_domain::decider::Decider>::Event>, #error_type>(#error_type::#error #carried)
                    };
                    let told = crate::told::assert(
                        error.span(),
                        &format!(
                            "`decide` of `{cmd}` does not reject the command with `{error}`{} in the \
                             aggregate it meets: write a `given` or a command that it rejects so, \
                             or name the error `decide` gives",
                            if carries.is_some() {
                                " and what it carries"
                            } else {
                                ""
                            }
                        ),
                        &stated,
                    );
                    out.extend(quote_spanned! {error.span()=>
                        /// The decision on the command of the scenario rejects it with the error
                        /// named.
                        pub proof fn #lemma_def()
                            ensures
                                #stated,
                        {
                            #apart
                            #(#holds)*
                            #told
                        }
                    });
                    (
                        quote! { #stated, },
                        quote! { #lemma(); },
                        quote_spanned! {error.span()=> Rejection::#cmd(#error_type::#error #carried) },
                        format!("{cmd}::{error}"),
                    )
                }
                // Rejected elsewhere than by the command's own decision: where that decision
                // rejects it, the scenario names its error, the stronger ending.
                None => {
                    let at = rejection.span();
                    let met = crate::fields::own_at("aggregate", at);
                    let holds = started
                        .as_ref()
                        .map(|s| s.holds.clone())
                        .unwrap_or_default();
                    let lemma_def = crate::names::in_scenario(crate::names::REJECTED_ELSEWHERE, at);
                    let lemma =
                        crate::names::of_scenario_at(name, crate::names::REJECTED_ELSEWHERE, at);
                    let stated = quote_spanned! {at=>
                        !(<#context as ::trustbelt_domain::context::Meets<#routed>>::meets(#given_fn(), #met_key) matches Some(#met)
                            && <#routed as ::trustbelt_domain::decider::Decider>::decided(&#met, &(#command)) is Err)
                    };
                    let told = crate::told::assert(
                        at,
                        &format!(
                            "`decide` of `{routed}` rejects the command itself, in the aggregate \
                             it meets: name the error it gives, `rejected: {routed}::<error>`, with \
                             what the error carries; `rejected: {rejection}` is for a command \
                             rejected outside its own decision ({})",
                            REFUSALS
                                .iter()
                                .find(|(refusal, _)| rejection == refusal)
                                .map_or("", |(_, when)| when)
                        ),
                        &stated,
                    );
                    out.extend(quote_spanned! {at=>
                        /// The command of the scenario is not rejected by its own decision.
                        pub proof fn #lemma_def()
                            ensures
                                #stated,
                        {
                            #apart
                            #(#holds)*
                            #told
                        }
                    });
                    (
                        quote! { #stated, },
                        quote! { #lemma(); },
                        quote_spanned! {at=> Rejection::#rejection },
                        rejection.to_string(),
                    )
                }
            };
            let told = crate::told::assert(
                name.span(),
                &format!(
                    "`{routed}` is not rejected with `{shown}`: it is carried out, with every \
                     command that follows it at once, or rejected for another reason; write a \
                     `given` or a command that is rejected so, name the rejection it meets, or \
                     end the scenario in `then:`"
                ),
                &quote_spanned! {name.span()=>
                    #carried(#given_fn(), ::trustbelt_domain::context::Routed::External(#command_fn()))
                        == Err::<::trustbelt_domain::context::Carried<#context>, Rejection>(#rejected_with)
                },
            );
            quote_spanned! {name.span()=>
                #(#docs)*
                pub proof fn #name()
                    ensures
                        #actor_fn().may_send(#command_fn()),
                        #facts
                        #rejected_by
                        #carried(#given_fn(), ::trustbelt_domain::context::Routed::External(#command_fn()))
                            == Err::<::trustbelt_domain::context::Carried<#context>, Rejection>(#rejected_with),
                {
                    broadcast use #group;
                    #apart
                    #facts_call
                    #rejected_by_proof
                    #walk
                    #may_send
                    #told
                }
            }
        }
        Ending::Carried(carried_out) => {
            let Carried {
                then,
                happened,
                outside,
                later,
                reply,
                written: _,
                keys,
                puts_off,
                proved_by,
            } = carried_out.as_ref();
            let keys = keys.clone();
            let Started {
                context,
                holds: given_holds,
                ..
            } = started
                .as_ref()
                .expect("a scenario that ends in `then` has `given`, checked when it is read");
            let given = quote! { #given_fn() };
            // The context by its own name, where a context written out says it (`then`, or the
            // context supposed); else as the commands name it.
            let named_context = then
                .as_ref()
                .or(scenario.given.as_ref().and_then(Given::written))
                .map(|value| value.name.clone());
            let context_type = match &named_context {
                Some(named_context) => quote! { #named_context },
                None => context.clone(),
            };
            // The context the chain ends in: `given` with what `then` names put in, or `given`
            // itself where nothing changed.
            let then_value = match then {
                Some(then) => then.put_in(&given)?,
                None => given.clone(),
            };
            let happened_values: Vec<TokenStream> = happened.iter().map(|(aggregate, key, command, event, fields)| {
                let aggregate_event = crate::names::event_of(aggregate);
                let event_type = crate::names::event_of(command);
                match key {
                    Some(key) => quote_spanned! {event.span()=> DomainEvent::#aggregate(#key, #aggregate_event::#command(#event_type::#event #fields)) },
                    None => quote_spanned! {event.span()=> DomainEvent::#aggregate(#aggregate_event::#command(#event_type::#event #fields)) },
                }
            }).collect();
            let outside_values: Vec<TokenStream> = outside
                .iter()
                .map(|(request, arguments)| {
                    quote_spanned! {request.span()=> Request::#request #arguments }
                })
                .collect();
            let later_values: Vec<TokenStream> = later.iter().map(|(routed, key, command, why)| {
                let command = crate::formula::formula(command);
                let put_off = match key {
                    Some(key) => {
                        let key = crate::formula::formula(&quote! { #key });
                        quote! { External::#routed(#key, #command) }
                    }
                    None => quote! { External::#routed(#command) },
                };
                quote_spanned! {routed.span()=> (#put_off, ::trustbelt_domain::policy::Deferral::#why) }
            }).collect();
            // A level for each event at most, each with as many things issued as the ending
            // allows.
            let shape = Walked::of_ending(
                happened.len(),
                outside.len(),
                later.len(),
                happened_values.first().cloned().unwrap_or_default(),
            );
            let same = extensionally_equal();
            // The part `then`, which proves the context the chain ends in; the reply is read from
            // it.
            let then_part = crate::names::of_scenario_at(
                name,
                &crate::names::part_of_ending(&keys[0]).to_string(),
                keys[0].span(),
            );
            // Each table and list `then` names, compared at its line; then every field, at
            // `then`, so that a field the chain changes and `then` does not name, or an aggregate
            // alone it leaves otherwise than `then` writes it, is reported there.
            let mut equal_tables: Vec<TokenStream> = then
                .iter()
                .flat_map(|then| then.tables.iter())
                .filter_map(|(table, held)| {
                    let message = match held {
                        Held::Rows(_) => format!(
                            "`{table}` is not what the command leaves in it: write in `then:` each \
                             aggregate the chain changes or creates in `{table}`, under its key, as \
                             the chain leaves it"
                        ),
                        Held::List(_) => format!(
                            "`{table}` is not the list the command leaves: write it whole, as the \
                             chain leaves it"
                        ),
                        Held::One(_) => return None,
                    };
                    let done = crate::fields::own_at("done", table.span());
                    let at = table.span();
                    Some(crate::told::assert(
                        at,
                        &message,
                        &quote_spanned! {at=> #done.context.#table #same #then_fn().#table },
                    ))
                })
                .collect();
            {
                let at = keys[0].span();
                let done = crate::fields::own_at("done", at);
                let same_fields = crate::names::fixed(crate::names::SAME_FIELDS);
                let message = if then.is_some() {
                    "the context the command ends in is not the one `then:` writes: the chain \
                     changes a table or a list `then` does not name, or leaves an aggregate alone \
                     otherwise than `then` writes it; name in `then:` each thing the chain changes, \
                     as it leaves it"
                } else {
                    "the command changes the context, and `then: nothing` says it changes nothing: \
                     name in `then:` what the chain changes, `Shop { orders: { .. } }`"
                };
                equal_tables.push(crate::told::assert(
                    at,
                    message,
                    &quote_spanned! {at=> #done.context.#same_fields(#then_fn()) },
                ));
            }
            // That what `then` writes is what changed, a lemma of its own at `then`, each
            // assertion at the line it is about.
            if let Some(then) = then {
                let changed = then.changed(&given)?;
                if !changed.is_empty() {
                    let at = keys[0].span();
                    let lemma =
                        crate::names::in_scenario(crate::names::THEN_NAMES_WHAT_CHANGED, at);
                    out.extend(quote_spanned! {at=>
                        /// What `then` names is what the command changed: each row, each field
                        /// written beside `..before`, each list and each aggregate alone differs
                        /// from what the context the scenario starts from held.
                        pub proof fn #lemma() {
                            #apart
                            #(#given_holds)*
                            #(#changed)*
                        }
                    });
                }
            }
            // Each part of the ending is a lemma of its own, at the line that states it, so that a
            // part that does not hold is reported there, even when Verus gives up on it.
            let [then_key, happened_key, outside_key, later_key, reply_key] = keys;
            let rejected = format!("`{sent_name}` is rejected, or carried out otherwise than");
            let parts = [
                (
                    then_key,
                    quote! { #done.context == #then_fn() },
                    format!(
                        "{rejected} `then:` says: the context the command ends in is not the one \
                         `then:` writes; write what the chain changes"
                    ),
                ),
                (
                    happened_key,
                    quote! { #done.happened == ::vstd::prelude::seq![#(#happened_values),*] },
                    format!(
                        "{rejected} `events:` says: list each event the command and the commands \
                         that follow it give, in the order they happen"
                    ),
                ),
                (
                    outside_key,
                    quote! { #done.outbox == ::vstd::prelude::seq![#(#outside_values),*] },
                    format!(
                        "{rejected} `outside:` says: list each request the policies of its events \
                         send out, in the order they are sent"
                    ),
                ),
                (
                    later_key,
                    quote! { #done.later == ::vstd::prelude::seq![#(#later_values),*] },
                    if *puts_off {
                        format!(
                            "{rejected} `later:` says: list each command the policies of its events \
                             put off, with its reason, in the order they are put off"
                        )
                    } else {
                        format!(
                            "`{sent_name}` is rejected, or its chain puts a command off, and the \
                             scenario writes no `later`: write after `outside` each command the \
                             policies put off, with its reason, `later: [Settle(TillId(1)) {{ .. }} \
                             because HotAggregate],`"
                        )
                    },
                ),
                (
                    reply_key,
                    quote! { ::trustbelt_domain::reply::reply_to(#done.context, #command_fn()) == #reply },
                    format!(
                        "{rejected} `reply:` says: write what the actor is told, `Done`, or what \
                         the aggregate then waits for as `waiting` names it"
                    ),
                ),
            ];
            let mut calls = Vec::new();
            // Which walk a chain of more than one event takes, read from the events `events:`
            // writes, as the policy of each says (`issued_one_by_one`, `issues_at_once`): the
            // things the first event issues, where it issues things one at a time and no other
            // event issues anything at once; a line, where no event issues anything at once but
            // one command, first and alone; and depth first otherwise. An `events:` that is not
            // the chain's fails at that part whatever the walk.
            let first_event = happened_values.first().cloned().unwrap_or_default();
            let later_events = happened_values.iter().skip(1);
            let star_fits = quote! {
                ((#first_event).issued_one_by_one() > 0 #(&& !(#later_events).issues_at_once())*)
            };
            let every_event = happened_values.iter();
            let line_fits = quote! { (true #(&& (#every_event).issued_one_by_one() == 0)*) };
            let depth_first = quote! { (!#star_fits && !#line_fits) };
            let walk_ends_def = at_name(crate::names::WALK_ENDS);
            let walk_ends_fn = crate::names::of_scenario(name, crate::names::WALK_ENDS);
            let links = links_of_ending(happened.len(), outside.len(), later.len());
            let the_walk = walk_depth_first(links, &quote! { #context });
            let hidden_walk = match &named_context {
                Some(named_context) => quote! {
                    hide(<#named_context as ::trustbelt_domain::context::BoundedContext>::step);
                    broadcast use #group, ::trustbelt_domain::context::group_walk;
                },
                None => quote! {
                    broadcast use #group, ::trustbelt_domain::context::group_walk;
                },
            };
            // A scenario proved by hand states its ending as one value, which the lemma it names
            // ensures the chain gives.
            if let Some(lemma) = proved_by {
                let ended_def = at_name(crate::names::ENDED);
                let carried_type = quote! { ::trustbelt_domain::context::Carried<#context> };
                out.extend(quote_spanned! {lemma.span()=>
                    /// What the chain of the scenario gives, as its ending writes it: what the
                    /// lemma named after `proved by` ensures carrying the command out gives.
                    pub open spec fn #ended_def() -> #carried_type {
                        ::trustbelt_domain::context::Carried {
                            context: #then_fn(),
                            happened: ::vstd::prelude::seq![#(#happened_values),*],
                            outbox: ::vstd::prelude::seq![#(#outside_values),*],
                            later: ::vstd::prelude::seq![#(#later_values),*],
                        }
                    }
                });
            }
            if proved_by.is_none() && crate::names::walked_one_by_one(happened.len()) {
                let events = happened.len();
                if events <= DEPTH_FIRST_EVENTS {
                    // That the walk depth first ends: a lemma of its own at the scenario's name,
                    // which each part walked so calls, so that a true ending of a chain the walk
                    // does not carry to its end is told once, there, and no part of it is blamed.
                    // Where the walk meets a rejection it says nothing: each part then says the
                    // command is rejected.
                    let walked = {
                        let term = walked_for(links, &quote! { #context });
                        let reached = crate::fields::own("reached");
                        let implies = crate::formula::implies();
                        quote_spanned! {name.span()=>
                            #term matches Ok(#reached) #implies #reached.1 is Nothing
                        }
                    };
                    let ends = crate::told::assert(
                        name.span(),
                        &format!(
                            "the chain of `{sent_name}` is too long for the walk of its shape: it is \
                             neither a line nor the things its first event issues, none of which \
                             leads on, so it is walked depth first, in the order its events happen, \
                             one thing issued at a time, and after {links} links (two for each \
                             event `events:` lists, one for each request and each command put off, \
                             and {BEYOND} more) something is still to carry out. Either `events:` \
                             leaves out events of the chain: check it against the policies of its \
                             events; or the chain has more links that leave no trace in the ending \
                             (a command that decides nothing, an attempt rejected) than the walk \
                             takes: write fewer of them in the scenario's data. Where the chain is as \
                             `events:` says, prove the ending by hand and name the lemma after the \
                             ending, `proved by lemma_..,` (`trustbelt docs proofs scenario`)"
                        ),
                        &walked,
                    );
                    out.extend(quote_spanned! {name.span()=>
                        /// The chain of the scenario, walked depth first as far as its ending
                        /// counts and a few links more, leaves nothing to carry out, unless it is
                        /// rejected.
                        pub proof fn #walk_ends_def()
                            requires
                                #depth_first,
                            ensures
                                #walked,
                        {
                            #hidden_walk
                            #apart
                            #ends
                        }
                    });
                } else {
                    // Past the depth the walk reaches: told at the scenario's name.
                    let ends = crate::told::assert(
                        name.span(),
                        &format!(
                            "the chain of `{sent_name}` is too long for the walk of its shape: it is \
                             neither a line nor the things its first event issues, none of which \
                             leads on, and a chain of another shape is walked depth first as far as \
                             {DEPTH_FIRST_EVENTS} events, and `events:` lists {events}. Write fewer \
                             elements in a list of the scenario's data where a policy issues a \
                             command for each (`each`), or write in `policies` the command that \
                             leads on first and alone in its row, which makes the chain a line, \
                             walked as far as 20 events; or prove the ending by hand and name the \
                             lemma after the ending, `proved by lemma_..,`, which ensures \
                             `carried({name}::given(), Routed::External({name}::command())) == \
                             Ok({name}::ended())` (`trustbelt docs proofs scenario`)"
                        ),
                        &quote_spanned! {name.span()=> !#depth_first },
                    );
                    out.extend(quote_spanned! {name.span()=>
                        /// The chain of the scenario is a line, or the things its first event
                        /// issues, none of which leads on: a chain of another shape this long is
                        /// not walked.
                        pub proof fn #walk_ends_def()
                            ensures
                                !#depth_first,
                        {
                            #apart
                            #ends
                        }
                    });
                }
            }
            // What a chain is, which the frame's lemmas say link by link: hidden in each part, so
            // that Verus does not unfold it into the steps of every command; and the step of each
            // command of the chain read where it is carried out (the context's `group_context`).
            // `hide` takes the context by its own name, which a context written out says; where
            // none is (`then: nothing` after a context reached), the step is not hidden.
            let hidden = match &named_context {
                Some(named_context) => quote! {
                    hide(<#named_context as ::trustbelt_domain::context::BoundedContext>::step);
                    broadcast use #group;
                },
                None => quote! {
                    broadcast use #group;
                },
            };
            // The reply is read from the context the chain ends in, which the part `then` proves
            // is the one it writes: that part is called, and the chain is not walked again.
            for (key, holds, message) in parts {
                let part = crate::names::part_of_ending(&key);
                let part_fn = crate::names::of_scenario_at(name, &part.to_string(), key.span());
                let reads_then = key == "reply";
                let stated = match key.to_string().as_str() {
                    "then" => "context",
                    "events" => "happened",
                    "outside" => "outbox",
                    _ => "later",
                };
                let Walks {
                    start,
                    line,
                    star,
                    several,
                } = &walk(&shape, &quote! { #context }, Some(stated));
                // The part `then` compares the context the chain ends in table by table, each at its
                // own line, before the whole.
                let equal = if key == "then" {
                    equal_tables.clone()
                } else {
                    Vec::new()
                };
                let goal =
                    quote! { #carried(#given_fn(), #routed_sent) matches Ok(#done) && #holds };
                // The part, asserted at the end of the lemma at the line that states it, with what
                // it means where it fails; the lemma's `ensures` follows, without a message, which
                // would hide it from the lemmas that call this one.
                let at = key.span();
                let told = crate::told::assert(at, &message, &goal);
                let read = quote! {
                    let #done = #carried(#given_fn(), #routed_sent)->Ok_0;
                    #(#equal)*
                };
                let body = if reads_then {
                    quote! { #then_part(); #told }
                } else if let Some(lemma) = proved_by {
                    // The lemma written by hand, which ensures the whole ending: each part is
                    // asserted from it at its line, and no walk is taken.
                    let mut lemma = lemma.clone();
                    lemma.set_span(at);
                    quote! { #lemma(); #read #told }
                } else if star.is_empty() {
                    quote! { #start #line #read #told }
                } else if !crate::names::walked_one_by_one(happened.len()) {
                    // One event: the line is short, so both shapes stand in the part's own
                    // lemma.
                    quote! { #start if #several { #star } else { #line } #read #told }
                } else {
                    // What the first event issues one at a time is walked in a lemma of its own,
                    // called where the policy of that event says so, so that Verus reads the walk
                    // of one shape in each lemma and never the other's.
                    let apart_def = crate::names::form_of_part(&part, crate::names::ONE_BY_ONE, at);
                    let apart_walk = crate::names::of_scenario_at(name, &apart_def.to_string(), at);
                    out.extend(quote_spanned! {key.span()=>
                        /// One part of the ending of the scenario, where the policy of its first
                        /// event issues things that are walked one at a time.
                        pub proof fn #apart_def()
                            requires
                                #star_fits,
                            ensures
                                #goal,
                        {
                            #hidden
                            #apart
                            #start
                            #star
                            #read
                            #told
                        }
                    });
                    // Where the chain is neither of the two shapes, it is walked depth first, in
                    // a lemma of its own too; or, past `DEPTH_FIRST_EVENTS`, told too long at the
                    // scenario's name, which leaves the part nothing to prove there.
                    let deeper = if happened.len() <= DEPTH_FIRST_EVENTS {
                        let deep_def =
                            crate::names::form_of_part(&part, crate::names::DEPTH_FIRST, at);
                        let deep_walk =
                            crate::names::of_scenario_at(name, &deep_def.to_string(), at);
                        out.extend(quote_spanned! {key.span()=>
                            /// One part of the ending of the scenario, where its chain is neither a
                            /// line nor the things its first event issues, none of which leads
                            /// on: walked depth first.
                            pub proof fn #deep_def()
                                requires
                                    #depth_first,
                                ensures
                                    #goal,
                            {
                                #hidden_walk
                                #apart
                                #the_walk
                                #walk_ends_fn();
                                #read
                                #told
                            }
                        });
                        quote! { #deep_walk(); }
                    } else {
                        quote! { #walk_ends_fn(); }
                    };
                    // The line, in a lemma of its own as well, so that the part reads which walk
                    // the chain takes and none of the walks.
                    let line_def = crate::names::form_of_part(&part, crate::names::IN_LINE, at);
                    let line_walk = crate::names::of_scenario_at(name, &line_def.to_string(), at);
                    out.extend(quote_spanned! {key.span()=>
                        /// One part of the ending of the scenario, where its chain is a line.
                        pub proof fn #line_def()
                            requires
                                #line_fits,
                            ensures
                                #goal,
                        {
                            #hidden
                            #apart
                            #start
                            #line
                            #read
                            #told
                        }
                    });
                    quote! {
                        if #star_fits {
                            #apart_walk();
                        } else if #line_fits {
                            #line_walk();
                        } else {
                            #deeper
                        }
                        #told
                    }
                };
                out.extend(quote_spanned! {key.span()=>
                    /// One part of the ending of the scenario.
                    pub proof fn #part()
                        ensures
                            #goal,
                    {
                        #hidden
                        #apart
                        #body
                    }
                });
                calls.push(quote! { #part_fn(); });
            }
            let done = crate::fields::own_at("done", name.span());
            let read_def = at_name(crate::names::THEN_IS_READ);
            let reads_def = at_name(crate::names::THEN_READS);
            let reads_fn = crate::names::of_scenario(name, crate::names::THEN_READS);
            // What Verus is told of a context, where another scenario starts: of each table the
            // ending names, which keys it holds; of what a context supposed names, the same; and
            // of everything else, what it was told of the scenario ending this one started after
            // (`given: after`, or `rest: after` of a context supposed), said of that context with
            // the fields named here put back, so that each fact stands on a field of that ending.
            let read_context = crate::fields::own_at("context", name.span());
            let mut read: Vec<TokenStream> = then
                .iter()
                .flat_map(|then| then.held(&quote! { #read_context }, &[]))
                .collect();
            let then_named: Vec<&Ident> = then
                .iter()
                .flat_map(|then| then.tables.iter().map(|(table, _)| table))
                .collect();
            let supposed = scenario.given.as_ref().and_then(Given::written);
            // The context's own name, for a context written out: `then`'s, or the one supposed.
            let context_name = then.as_ref().or(supposed).map(|value| value.name.clone());
            let put_back = |names: &[&Ident], before: &TokenStream, rest: &TokenStream| match (
                &context_name,
                names.is_empty(),
            ) {
                (Some(context_name), false) => {
                    quote! { #context_name { #(#names: (#before).#names,)* ..#rest } }
                }
                (Some(_) | None, _) => quote! { #rest },
            };
            let earlier = match &scenario.given {
                Some(Given::After(earlier)) => Some((earlier.clone(), then_named.clone())),
                Some(Given::Supposed(_, supposed)) => {
                    // What the context supposed names, read of `given` with what `then` names put
                    // back.
                    let given_back = put_back(&then_named, &given, &quote! { #read_context });
                    read.extend(supposed.held(&quote! { (#given_back) }, &[]));
                    match &supposed.rest {
                        Some(Rest::After(_, earlier)) => {
                            let mut named = then_named.clone();
                            for (table, _) in &supposed.tables {
                                if !named.contains(&table) {
                                    named.push(table);
                                }
                            }
                            Some((earlier.clone(), named))
                        }
                        Some(Rest::Empty(_)) | None => None,
                    }
                }
                Some(Given::Initial(_)) | None => None,
            };
            let mut earlier_read = quote! {};
            if let Some((earlier, named)) = &earlier {
                let reads = crate::names::of_scenario(earlier, crate::names::THEN_READS);
                let is_read = crate::names::of_scenario(earlier, crate::names::THEN_IS_READ);
                let earlier_then = crate::names::of_scenario(earlier, crate::names::THEN_FN);
                let before = put_back(
                    named,
                    &quote! { #earlier_then() },
                    &quote! { #read_context },
                );
                read.push(quote_spanned! {earlier.span()=> #reads(#before) });
                let ended = put_back(named, &quote! { #earlier_then() }, &quote! { #then_fn() });
                earlier_read = quote_spanned! {earlier.span()=>
                    #is_read();
                    assert(#ended == #earlier_then());
                };
            }
            let reads = if read.is_empty() {
                quote! { true }
            } else {
                quote! { #(#read)&&* }
            };
            out.extend(quote_spanned! {name.span()=>
                /// The context the scenario ends in.
                pub open spec fn #then_def() -> #context_type {
                    #then_value
                }

                /// What Verus is told to read the context the scenario ends in, where another
                /// scenario starts: which keys each table it names holds, and of the rest, what it
                /// was told of the scenario ending it started after.
                pub open spec fn #reads_def(#read_context: #context_type) -> bool {
                    #reads
                }

                /// What Verus is told to read the context the scenario ends in holds of it.
                pub proof fn #read_def()
                    ensures
                        #reads_fn(#then_fn()),
                {
                    #apart
                    #earlier_read
                }
            });
            quote_spanned! {name.span()=>
                #(#docs)*
                pub proof fn #name()
                    ensures
                        #actor_fn().may_send(#command_fn()),
                        #facts
                        #carried(#given_fn(), #routed_sent) matches Ok(#done)
                            && #done.context == #then_fn()
                            && #done.happened == ::vstd::prelude::seq![#(#happened_values),*]
                            && #done.outbox == ::vstd::prelude::seq![#(#outside_values),*]
                            && #done.later == ::vstd::prelude::seq![#(#later_values),*]
                            && ::trustbelt_domain::reply::reply_to(#done.context, #command_fn()) == #reply,
                {
                    #apart
                    #facts_call
                    #(#calls)*
                    #may_send
                }
            }
        }
    };
    // What the scenario writes beside its lemma stands in the scenario's file, which it reads as
    // the scenario's text does, and a module of the scenario's name gives each item its name;
    // one import of the scenario's name brings the lemma and the module both. The module is
    // written where Verus builds the crate alone: the plain build erases what it names.
    let traits = crate::names::spec_traits();
    let module_doc = format!(
        " What the scenario `{name}` writes beside its lemma: where it starts, what it sends, \
         where it ends, and a lemma for each part of it."
    );
    let (items, names) = beside(name, out);
    let reexported = names.iter().map(|(plain, beside)| {
        quote! { pub use super::#beside as #plain; }
    });
    let out = quote! {
        ::vstd::prelude::verus! {
            #traits
            #lemma

            #items

            #[doc = #module_doc]
            #[cfg(verus_only)]
            pub mod #name {
                #(#reexported)*
            }
        }
    };
    Ok((out, names))
}

/// The items a scenario writes beside its lemma, moved out of the scenario's module into the module
/// the scenario stands in, as its lemma is, each under its name and the scenario's
/// (`given_of_opening_case`); with each plain name and the name it now has, for the module, which
/// gives each item back its plain name (`pub use`), so that `opening_case::given()` names it as
/// before.
///
/// Verus proves each module of a crate apart, and sets up for each one state of its own that grows
/// with the whole crate: a module for each scenario made the scenarios most of the modules of a
/// large context, and of the memory Verus needed. Moved, the scenarios of a file are proved in the
/// module of their file. The items are the module's top-level items, each a function, so the
/// identifier after a top-level `fn` is an item's name; what an item's body names stays as
/// written, through the scenario's module.
fn beside(scenario: &Ident, items: TokenStream) -> (TokenStream, Vec<(Ident, Ident)>) {
    let mut out = TokenStream::new();
    let mut names = Vec::new();
    let mut naming = false;
    for tree in items {
        match &tree {
            proc_macro2::TokenTree::Ident(word) if word == "fn" => {
                naming = true;
                out.extend(std::iter::once(tree));
            }
            proc_macro2::TokenTree::Ident(plain) if naming => {
                naming = false;
                let joined = Ident::new(&format!("{plain}_of_{scenario}"), plain.span());
                names.push((plain.clone(), joined.clone()));
                out.extend(quote! { #joined });
            }
            _ => out.extend(std::iter::once(tree)),
        }
    }
    (out, names)
}
