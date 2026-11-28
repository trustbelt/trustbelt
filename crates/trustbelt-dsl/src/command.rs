//! `command!`: a command, its events, the decision, and an example of each event and
//! error.
//!
//! ```text
//! command! {
//!     /// The payment provider's answer to one attempt to pay.
//!     RecordPayment { payment: Payment } changes Order;
//!     events {
//!         /// The payment succeeded.
//!         Paid: Open => Paid,
//!         FailedWithAttemptsLeft: Open(order) => Open { attempts: order.attempts.one_fewer() },
//!         ClosedOnLastAttempt: Open => Closed,
//!     }
//!     errors: none,
//!     decide {
//!         Open(order) =>
//!             if command.payment == Payment::Succeeded { Paid }
//!             else if order.attempts.more_than_one() { FailedWithAttemptsLeft }
//!             else { ClosedOnLastAttempt },
//!         Paid | Closed => nothing,
//!     }
//!     examples {
//!         let open = Open { attempts: Attempts::THREE };
//!         Paid: given open, when RecordPayment { payment: Payment::Succeeded };
//!         FailedWithAttemptsLeft: given open, when RecordPayment { payment: Payment::Failed };
//!         ClosedOnLastAttempt: given Open { attempts: Attempts::ONE, ..open }, when ..;
//!     }
//! }
//! ```
//!
//! A field the application reads from the context, not the sender's, says so where it is
//! declared, `card_use: CardUse from facts`: the row of the command in `bounded_context!` holds it
//! true after `facts:`, and the block writes the frame's `NoFieldFromFacts` only for a command
//! without such a field, which a row of `facts: none`, an `internal` row and a row of `policies`
//! that issues the command each take; for one with such a field it writes `FieldsFromFacts`,
//! which says which fields are the sender's, and a reading of the facts gives back as they came.
//!
//! A command that carries nothing is written by its name alone (`Pack changes Parcel;`). One that
//! creates its aggregate says so, `PlaceOrder { .. } creates Order;`: the frame decides it only
//! where no aggregate stands under its key, on the aggregate's initial value, so `decide` has the
//! one row of the initial state, its arrows start there and its examples are given it; the block
//! writes the rest of the decision, nothing, which the frame never asks for. One that changes it
//! is decided only on an aggregate that stands under its key, so where no arrow leads back to the
//! initial state, `decide` leaves that state out and the block writes its arm, nothing, which is
//! never read; the rule `known` says which (`across::never_initial`). A state nothing is
//! read from is written by its name alone, `Open`, whether it holds something or not, and a name
//! a row binds is one it reads.
//!
//! An example is `given` the aggregate it starts from and sends the command `when`; `let` at the
//! top of `examples` names a value two rows or more use, and `{ .., ..open }` merges the fields
//! written with it (`crate::fields::named_values`).
//!
//! Each event of a command is one event of the aggregate, and its arrow is how it changes the
//! aggregate: from the state it starts at to the state it leads to, written as a value. The
//! decider is the command itself.
//!
//! An event may carry data. It declares its fields on its line, the decision gives each a
//! value, and the arrow reads them and the state it starts from, nothing else:
//!
//! ```text
//! events {
//!     Quoted { price: Money }: Requested(booking) => Quoted { member: booking.member, price, due: booking.due },
//! }
//! decide { Requested => Quoted { price: command.price }, .. }
//! ```
//!
//! An event may have arrows from several states. A line may start from several, joined by `|`,
//! and is one arrow from each, as one line for each would be: `Expired: Requested(booking) |
//! Quoted(booking) => Expired { member: booking.member },`. It binds one name in each of its
//! states, or none, as a row of `decide` does; several lines of one event may each start from
//! other states, and no state twice. Each arrow has an example that walks it, which the state it
//! is `given` names: `Expired: given Quoted { .. }, when Expire { today: Day(9) };`.
//!
//! An error may carry data as an event does: it declares its fields on its line, the decision
//! gives each a value, and its example states the exact error it expects, with each value. Its
//! kind is the error without what it carries, and each kind has one example:
//!
//! ```text
//! errors { MoreThanOwed { owed: Paise }, }
//! decide { Outstanding(loan) => if .. { reject MoreThanOwed { owed: loan.outstanding } } else { .. }, .. }
//! examples { reject MoreThanOwed { owed: Paise(5000000) }: given Outstanding { .. }, when Repay { .. }; }
//! ```
//!
//! A row of `decide` may name several states, `Paid | Closed => nothing`, and holds for each. It
//! binds one name in each of them, or none; a row that reads the name it binds is written once
//! for each state (`Requested(booking) | Quoted(booking) => ..`), so the compiler holds that each
//! state has every field the row reads, at that field, and one that reads none is one arm of
//! them all.

use proc_macro2::{Delimiter, Span, TokenStream};
use quote::{quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Expr, Ident, Token, Type};

use crate::fields::{
    Block, Ends, Field, Place, docs, documented, end_of_entry, end_of_group, is_word, joined, once,
    uses, word,
};
use crate::formula::{Mode, twin};
use crate::state::{
    StateExpr, StatePat, alternatives, read_or_unbound, shared_binding, shared_binding_of,
};
use crate::tree::Tree;

pub(crate) const FIELDS: &[Field] = &[
    Field {
        key: "events",
        decides: "what the command can do: each event with its arrow, from the state it starts at to the state it leads to",
        example: "events { ClosedOnLastAttempt: Open => Closed, }",
    },
    Field {
        key: "errors",
        decides: "the reasons to reject the command, or `none` when its decision never rejects it",
        example: "errors: none,    or    errors { NothingOrdered, MoreThanOwed { owed: Paise }, }",
    },
    Field {
        key: "decide",
        decides: "the decision in each state of the aggregate, or in its initial state alone for a command that `creates` it, and in every state but the initial one for a command that `changes` it where nothing leads back there: an event, `nothing` or `reject`",
        example: "decide { Open(order) => if order.attempts.more_than_one() { FailedWithAttemptsLeft } else { ClosedOnLastAttempt }, Paid | Closed => nothing, }",
    },
    Field {
        key: "examples",
        decides: "for each arrow and each error, the aggregate the example is `given` and the command sent `when`, which give it; `let` names a value several rows use",
        example: "examples { Packed: given NotPacked, when Pack; reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place }; }",
    },
];

/// A row of `decide` of several states, as an author writes one, for the messages.
const DECIDE_EXAMPLE: &str = "Requested(booking) | Quoted(booking) => if command.today > booking.due { Expired } else { nothing },";

/// A line of `events` from several states, as an author writes one, for the messages.
const EVENTS_EXAMPLE: &str =
    "Expired: Requested(booking) | Quoted(booking) => Expired { member: booking.member },";

pub(crate) struct Arrow {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) event: Ident,
    /// What the event carries: each field with its type.
    pub(crate) fields: Vec<(Ident, Type)>,
    pub(crate) from: StatePat,
    pub(crate) to: StateExpr,
    /// The lemma written by hand that gives Verus the argument it needs to see that what the
    /// arrow builds keeps the invariant of its state (`, proved by lemma_..`): the block calls it
    /// with the aggregate before the event and after it, then asserts the invariant as without it.
    pub(crate) proved: Option<Ident>,
}

/// A line of `events` with the lemma by hand its arrow's proof calls, for the messages.
pub(crate) const PROVED_ARROW: &str = "Shortened { length: Metres }: Laid(carpet) => Laid { width: carpet.width, length }, proved by lemma_a_shorter_carpet_fits,";

/// An event as declared: its doc comments, its name, and each field it carries with its type.
type Declared = (Vec<Attribute>, Ident, Vec<(Ident, Type)>);

pub(crate) struct Example {
    pub(crate) rejected: bool,
    pub(crate) name: Ident,
    /// The value of each field the error carries, for the example of an error: the exact error
    /// it expects.
    pub(crate) carries: Vec<(Ident, Expr)>,
    /// The aggregate the example starts from, after `given`: the arrow it walks starts there.
    pub(crate) aggregate: StateExpr,
    pub(crate) command: Expr,
}

pub(crate) struct Command {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// Whether the block writes a text with its content in its example data: then its proofs of
    /// example data use the frame's lemmas that tell two texts apart.
    pub(crate) writes_text: bool,
    /// Whether the block takes elements off a list or replaces them (`without`, `replacing`):
    /// then its proof that each event lands uses the frame's lemmas of those operations.
    pub(crate) changes_a_list: bool,
    pub(crate) fields: Vec<(Vec<Attribute>, Ident, Type)>,
    /// The fields declared `from facts`: a claim about the context that the application reads
    /// from it and the row of the command in `bounded_context!` holds true after `facts:`.
    pub(crate) from_facts: Vec<Ident>,
    pub(crate) aggregate: Ident,
    /// Whether the command creates its aggregate (`creates`) or changes one that stands under its
    /// key (`changes`), and the word, where it is reported.
    pub(crate) creates: bool,
    pub(crate) verb: Ident,
    pub(crate) arrows: Vec<Arrow>,
    /// Each error: its doc comments, its name, and each field it carries with its type.
    pub(crate) errors: Vec<Declared>,
    pub(crate) no_error: bool,
    pub(crate) decide: Vec<(Vec<StatePat>, Tree)>,
    pub(crate) examples: Vec<Example>,
}

/// How the head of a command is written, for the messages.
const HEAD_EXAMPLE: &str = "RecordPayment { payment: Payment } changes Order;";

impl Parse for Command {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let writes_text = crate::formula::writes_a_text(&input.fork().parse::<TokenStream>()?);
        let changes_a_list = crate::formula::changes_a_list(&input.fork().parse::<TokenStream>()?);
        let docs = docs(input)?;
        let head = Place::new("command", "in the head of the block", HEAD_EXAMPLE);
        let begin = input.cursor();
        let name = head.name(input, "the name of the command")?;
        let block = Block {
            macro_name: "command",
            name: name.to_string(),
            fields: FIELDS,
        };
        let head = head.at(
            format!("in the head of `{name}`"),
            format!("{name} {{ payment: Payment }} changes Order;"),
        );
        // A command that carries nothing is written by its name alone, as a state, an event and
        // an error that hold nothing are.
        let mut fields = Vec::new();
        let mut from_facts = Vec::new();
        if input.peek(syn::token::Brace) {
            let inside;
            let braces = syn::braced!(inside in input);
            if inside.is_empty() {
                let word = if is_word(input, "creates") {
                    "creates"
                } else {
                    "changes"
                };
                return Err(syn::Error::new(
                    braces.span.join(),
                    format!(
                        "`{name} {{}}` carries nothing, and a command that carries nothing is \
                         written by its name alone: write `{name} {word} <aggregate>;`"
                    ),
                ));
            }
            let place = head.at(format!("in the fields of `{name}`"), HEAD_EXAMPLE);
            while !inside.is_empty() {
                let docs = crate::fields::docs(&inside)?;
                let field = place.name(&inside, "the name of a field")?;
                let _colon: Token![:] = place.token(
                    &inside,
                    &format!("`:` and the type of `{field}` after its name"),
                )?;
                let ty = place.ty(&inside)?;
                crate::fields::named_field(&field, &ty, &format!("the command `{name}`"))?;
                // A field the application reads from the context, not the sender's: the row of
                // the command in `bounded_context!` holds it true after `facts:`.
                if is_word(&inside, "from") {
                    let _from: Ident = inside.parse()?;
                    let _facts = place.word(
                        &inside,
                        "facts",
                        &format!(
                            "`facts` after `from`: `{field}: {} from facts` says the value is read \
                             from the context and held true by the row of `{name}` after `facts:`",
                            quote! { #ty }
                        ),
                    )?;
                    from_facts.push(field.clone());
                }
                fields.push((docs, field, ty));
                if inside.peek(Token![,]) {
                    let _comma: Token![,] = inside.parse()?;
                }
            }
        }
        let creates = is_word(input, "creates");
        let verb = head.word(
            input,
            if creates { "creates" } else { "changes" },
            &format!(
                "`creates` and the aggregate `{name}` creates, or `changes` and the aggregate it \
                 changes, after its fields: `{name} {{ .. }} changes Order;`, `PlaceOrder {{ .. }} \
                 creates Order;`, or `{name} changes Order;` for a command that carries nothing"
            ),
        )?;
        let aggregate = head.name(
            input,
            &format!("the aggregate the command {verb} after `{verb}`"),
        )?;
        end_of_entry(input, begin, Ends::Semicolon)?;

        block.key(input, "events")?;
        let place = block.place("events");
        place.group(input, Delimiter::Brace, "the lines of `events` in braces")?;
        let inside;
        syn::braced!(inside in input);
        let place = place.at(
            format!("in a line of `events` of `{name}`"),
            "Paid: Open => Paid,",
        );
        let mut arrows = Vec::new();
        while !inside.is_empty() {
            let docs = crate::fields::docs(&inside)?;
            let begin = inside.cursor();
            let event = place.name(&inside, "the name of an event")?;
            let carried = carried_fields(&inside, &event, "event", "due: Day")?;
            if !inside.peek(Token![:]) {
                return Err(crate::fields::here(
                    &inside,
                    format!(
                        "write the arrow of `{event}` after a `:`, from the state it starts at to the \
                     state it leads to: `{event}: Open => Paid,`"
                    ),
                ));
            }
            let _colon: Token![:] = inside.parse()?;
            // A line may start from several states, joined by `|`: one arrow from each, each
            // with what the line says, under the rule of a row of several states for what it
            // binds. The doc comment is the event's, on its first arrow.
            let line = place.at(
                format!("in the line of `{event}` in `events` of `{name}`"),
                format!("{event}: Open => Paid,"),
            );
            let from = alternatives(&inside, &line)?;
            shared_binding_of(&from, EVENTS_EXAMPLE, "line")?;
            let _arrow: Token![=>] =
                line.token(&inside, "`=>` after the state the arrow starts at")?;
            let to = StateExpr::read_alone(&inside, &line, "a line of `events` of `command!`")?;
            read_or_unbound(&from, &to.tokens())?;
            let proved = crate::fields::proved_by(
                &inside,
                &line,
                &format!("the arrow of `{event}`"),
                PROVED_ARROW,
            )?;
            for (at, from) in from.into_iter().enumerate() {
                arrows.push(Arrow {
                    docs: if at == 0 { docs.clone() } else { Vec::new() },
                    event: event.clone(),
                    fields: carried.clone(),
                    from,
                    to: to.clone(),
                    proved: proved.clone(),
                });
            }
            end_of_entry(&inside, begin, Ends::Comma)?;
        }
        if arrows.is_empty() {
            return Err(syn::Error::new(
                name.span(),
                format!("`{name}` has no event: a command that never does anything is no command"),
            ));
        }

        let begin = input.cursor();
        block.key(input, "errors")?;
        let (errors, no_error) = if input.peek(Token![:]) {
            let _colon: Token![:] = input.parse()?;
            word(
                input,
                "none",
                "`errors:` is followed by `none`, or `errors` by a block",
            )?;
            end_of_entry(input, begin, Ends::Comma)?;
            (Vec::new(), true)
        } else {
            let place = block.place("errors");
            place.group(input, Delimiter::Brace, "the errors in braces, or `: none`")?;
            let inside;
            syn::braced!(inside in input);
            let mut errors = Vec::new();
            while !inside.is_empty() {
                let docs = crate::fields::docs(&inside)?;
                let begin = inside.cursor();
                let error = place.name(&inside, "the name of an error")?;
                let carried = carried_fields(&inside, &error, "error", "owed: Paise")?;
                errors.push((docs, error, carried));
                end_of_entry(&inside, begin, Ends::Comma)?;
            }
            if errors.is_empty() {
                return Err(syn::Error::new(
                    name.span(),
                    "`errors {}` is empty: write `errors: none,`",
                ));
            }
            (errors, false)
        };

        block.key(input, "decide")?;
        let place = block.place("decide");
        place.group(input, Delimiter::Brace, "the rows of `decide` in braces")?;
        let inside;
        syn::braced!(inside in input);
        let place = place.at(
            format!("in a row of `decide` of `{name}`"),
            "Open(order) => if command.payment == Payment::Succeeded { Paid } else { nothing },",
        );
        let mut decide = Vec::new();
        while !inside.is_empty() {
            let begin = inside.cursor();
            let states = alternatives(&inside, &place)?;
            let _arrow: Token![=>] = place.token(&inside, "`=>` after the states")?;
            let tree = Tree::parse(&inside, &place)?;
            // A row of several states binds one name in each, or none; and a name it binds, it
            // reads.
            shared_binding(&states, DECIDE_EXAMPLE)?;
            read_or_unbound(&states, &tree.tokens())?;
            decide.push((states, tree));
            end_of_entry(&inside, begin, Ends::Comma)?;
        }

        block.key(input, "examples")?;
        let place = block.place("examples");
        place.group(input, Delimiter::Brace, "the examples in braces")?;
        let group: proc_macro2::Group = input.parse()?;
        let place = place.at(format!("in an example of `{name}`"), EXAMPLE_FORMS);
        // The values `let` names are read in place of their names before anything else.
        let group = crate::fields::named_values(&group, &place, &["given", "when", "reject"])?;
        let examples = syn::parse::Parser::parse2(
            |input: ParseStream<'_>| -> syn::Result<Vec<Example>> {
                let inside;
                syn::braced!(inside in input);
                let mut examples = Vec::new();
                while !inside.is_empty() {
                    let begin = inside.cursor();
                    examples.push(example_row(&inside, &place)?);
                    end_of_entry(&inside, begin, Ends::Semicolon)?;
                }
                Ok(examples)
            },
            quote! { #group },
        )?;
        end_of_group(input)?;
        block.end(input)?;
        Ok(Command {
            writes_text,
            changes_a_list,
            docs,
            name,
            fields,
            from_facts,
            aggregate,
            creates,
            verb,
            arrows,
            errors,
            no_error,
            decide,
            examples,
        })
    }
}

/// The forms of a row of `examples`, for the messages.
const EXAMPLE_FORMS: &str = "Packed: given NotPacked, when Pack;    reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place };";

/// One row of `examples`: the event it gives, or `reject` and the error, with what it carries;
/// `given` and the aggregate it starts from; `when` and the command.
fn example_row(input: ParseStream<'_>, place: &Place) -> syn::Result<Example> {
    let rejected = is_word(input, "reject");
    if rejected {
        let _reject: Ident = input.parse()?;
    }
    let example = place.name(
        input,
        if rejected {
            "the error after `reject`"
        } else {
            "the event the example gives, or `reject` and an error"
        },
    )?;
    let carries = if rejected {
        crate::tree::given_values(input, "error", place)?
    } else {
        if input.peek(syn::token::Brace) {
            return Err(crate::fields::here(
                input,
                format!(
                    "an example of an event names the event, `{example}: given <state>, when \
                     <command>;`: what the event carries is what the decision gives, so it is not \
                     written here"
                ),
            ));
        }
        Vec::new()
    };
    if !rejected && is_word(input, "from") {
        let from: Ident = input.parse()?;
        return Err(syn::Error::new(
            from.span(),
            format!(
                "`{example} from ..`: the state after `given` says which arrow of `{example}` the \
                 example walks, so the row names the event alone: `{example}: given <state>, when \
                 <command>;`"
            ),
        ));
    }
    let _colon: Token![:] = place.token(
        input,
        &format!("`:` after `{example}`, then `given` and the aggregate, `when` and the command"),
    )?;
    place.word(
        input,
        "given",
        &format!(
            "`given` and the aggregate the example starts from, then `when` and the command: \
             `{example}: given <state>, when <command>;`"
        ),
    )?;
    let aggregate = StateExpr::read_alone(input, place, "an example of `command!`")?;
    let _comma: Token![,] = place.token(
        input,
        "`,` after the aggregate, then `when` and the command",
    )?;
    place.word(input, "when", "`when` and the command the example sends")?;
    let command = place.expr(input)?;
    no_empty_braces(&command)?;
    Ok(Example {
        rejected,
        name: example,
        carries,
        aggregate,
        command,
    })
}

/// Refuses a command written with braces that hold nothing, `Pack {}`: a command that carries
/// nothing is written by its name alone, `Pack`.
pub(crate) fn no_empty_braces(command: &Expr) -> syn::Result<()> {
    if let Expr::Struct(written) = command
        && written.fields.is_empty()
        && written.rest.is_none()
    {
        let name = written
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        return Err(syn::Error::new(
            written.brace_token.span.join(),
            format!(
                "`{name} {{}}` carries nothing: a command that carries nothing is written by its name alone, `{name}`"
            ),
        ));
    }
    Ok(())
}

/// The fields an event or an error carries, declared on its line in braces after its name, each
/// with its type: `{ due: Day }`; none when no brace follows the name.
fn carried_fields(
    input: ParseStream<'_>,
    name: &Ident,
    what: &str,
    example: &str,
) -> syn::Result<Vec<(Ident, Type)>> {
    let mut carried = Vec::new();
    if input.peek(syn::token::Brace) {
        let held;
        syn::braced!(held in input);
        let place = Place::new(
            "command",
            format!("in the fields of the {what} `{name}`"),
            format!("{name} {{ {example} }}"),
        );
        while !held.is_empty() {
            let field = place.name(&held, "the name of a field")?;
            let _colon: Token![:] = held.parse().map_err(|e| {
                syn::Error::new(
                    e.span(),
                    format!("an {what} declares the type of each field it carries: `{example}`"),
                )
            })?;
            let ty = place.ty(&held)?;
            crate::fields::named_field(&field, &ty, &format!("the {what} `{name}`"))?;
            carried.push((field, ty));
            if held.peek(Token![,]) {
                let _comma: Token![,] = held.parse()?;
            }
        }
    }
    Ok(carried)
}

/// The names a value reads as values: each name that is not a field or a method (after `.`), a
/// path (`Money::ZERO`), a constructor (`Money(5)`), a keyword of a condition (`if`, `else`,
/// `match`), or `true` and `false`. A name a closure binds (`held` in `rack.tools.without(|held:
/// Tool| held.id == tool)`) is not read from outside it: the closure stands as an argument, first
/// in its parentheses or after a `,`, and its names are not read in those parentheses.
pub(crate) fn names_read(tokens: &TokenStream) -> Vec<Ident> {
    let trees: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    let mut names = Vec::new();
    let mut bound: Vec<Ident> = Vec::new();
    let mut in_closure = false;
    for (at, tree) in trees.iter().enumerate() {
        if let proc_macro2::TokenTree::Punct(bar) = tree
            && bar.as_char() == '|'
            && (in_closure
                || (bar.spacing() == proc_macro2::Spacing::Alone
                    && (at == 0
                        || matches!(&trees[at - 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == ','))))
        {
            in_closure = !in_closure;
            continue;
        }
        if in_closure {
            // A parameter of the closure, or its type: `held`, `: Tool`.
            if let proc_macro2::TokenTree::Ident(name) = tree
                && !matches!(trees.get(at.wrapping_sub(1)), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ':')
            {
                bound.push(name.clone());
            }
            continue;
        }
        match tree {
            proc_macro2::TokenTree::Ident(name) => {
                let punct_before = |c: char| {
                    at > 0
                        && matches!(&trees[at - 1], proc_macro2::TokenTree::Punct(p) if p.as_char() == c)
                };
                let after_dot = punct_before('.');
                let after_path = punct_before(':');
                let before_path = matches!(trees.get(at + 1), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ':');
                let called = matches!(trees.get(at + 1), Some(proc_macro2::TokenTree::Group(g)) if g.delimiter() == proc_macro2::Delimiter::Parenthesis);
                let word = name.to_string();
                let a_value = word.starts_with(|c: char| c.is_lowercase() || c == '_');
                if !after_dot
                    && !after_path
                    && !before_path
                    && !called
                    && a_value
                    && !matches!(word.as_str(), "true" | "false" | "if" | "else" | "match")
                {
                    names.push(name.clone());
                }
            }
            proc_macro2::TokenTree::Group(group) => names.extend(names_read(&group.stream())),
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
    names.retain(|name| !bound.contains(name));
    names
}

/// What the command names: the aggregate it changes and each arrow, from the state it starts at to
/// the state it leads to.
pub fn shape(command: &Command) -> crate::CommandShape {
    crate::CommandShape {
        name: command.name.clone(),
        aggregate: command.aggregate.clone(),
        arrows: command
            .arrows
            .iter()
            .map(|a| (a.from.name.clone(), a.to.name.clone()))
            .collect(),
    }
}

impl Command {
    /// Refuses a command, an event or an error without a doc comment: the document names
    /// each. An event with arrows from several states carries its doc comment on its first
    /// line, and only there, so that no doc comment is lost.
    pub fn documented(&self) -> syn::Result<()> {
        documented(
            &self.docs,
            &self.name,
            "command",
            "the command",
            "/// The payment provider's answer to one attempt to pay.\n    RecordPayment { payment: Payment } changes Order;",
        )?;
        for (at, arrow) in self.arrows.iter().enumerate() {
            let first = !self.arrows[..at].iter().any(|a| a.event == arrow.event);
            if first {
                documented(
                    &arrow.docs,
                    &arrow.event,
                    "command",
                    "the event",
                    "/// The payment succeeded.\n    Paid: Open => Paid,",
                )?;
            } else if !arrow.docs.is_empty() {
                return Err(syn::Error::new(
                    arrow.event.span(),
                    format!(
                        "`command!`: the event `{}` has its doc comment on its first line; a \
                         doc comment on a later line of it would be lost: delete this one, or \
                         move what it says into the first",
                        arrow.event
                    ),
                ));
            }
        }
        for (docs, error, _) in &self.errors {
            documented(
                docs,
                error,
                "command",
                "the error",
                "/// An order holds at least one line, and each line at least one of its item.\n    NothingOrdered,",
            )?;
        }
        Ok(())
    }
}

pub fn expand(command: Command) -> syn::Result<TokenStream> {
    command.documented()?;
    let name = &command.name;
    // Each name once: the fields of the command, the errors, the fields each event
    // carries. An event is named again on each of its arrows, each from another state.
    once(
        command.fields.iter().map(|(_, f, _)| f),
        &format!("the fields of `{name}`"),
    )?;
    once(
        command.errors.iter().map(|(_, o, _)| o),
        &format!("`errors` of `{name}`"),
    )?;
    for (_, error, fields) in &command.errors {
        once(
            fields.iter().map(|(f, _)| f),
            &format!("the fields of `{error}`"),
        )?;
    }
    for arrow in &command.arrows {
        once(
            arrow.fields.iter().map(|(f, _)| f),
            &format!("the fields of `{}`", arrow.event),
        )?;
    }
    let aggregate = &command.aggregate;
    let event_type = crate::names::event_of(name);
    let kind_type = crate::names::kind_of(name);
    let aggregate_event = crate::names::event_of(aggregate);
    // The names the block writes beside the author's text, which the author's text does not
    // read: its own, so that a field, a state or a binding of the author's of the same name is
    // neither taken for one nor hides one. `command`, which `decide` reads, is the author's.
    let the_aggregate = crate::fields::own("aggregate");
    let the_arrow = crate::fields::own("arrow");
    let the_error = crate::fields::own("error");
    let the_kind = crate::fields::own("kind");

    // Each event once, with what it carries: every line of an event declares the same fields.
    let mut events: Vec<Declared> = Vec::new();
    for arrow in &command.arrows {
        match events.iter().find(|(_, o, _)| *o == arrow.event) {
            Some((_, _, fields)) => {
                let declared: Vec<String> = fields
                    .iter()
                    .map(|(f, t)| quote! { #f: #t }.to_string())
                    .collect();
                let here: Vec<String> = arrow
                    .fields
                    .iter()
                    .map(|(f, t)| quote! { #f: #t }.to_string())
                    .collect();
                if declared != here {
                    return Err(syn::Error::new(
                        arrow.event.span(),
                        format!(
                            "each arrow of `{}` declares what the event carries, the same on every \
                             line: {{ {} }}",
                            arrow.event,
                            declared.join(", ")
                        ),
                    ));
                }
            }
            None => events.push((
                arrow.docs.clone(),
                arrow.event.clone(),
                arrow.fields.clone(),
            )),
        }
    }
    // One arrow of an event from each state, whether its lines name the state once each or one
    // line names it twice: refused at the second, before what the decision says of the state.
    for (at, arrow) in command.arrows.iter().enumerate() {
        if command.arrows[..at]
            .iter()
            .any(|a| a.event == arrow.event && a.from.name == arrow.from.name)
        {
            return Err(syn::Error::new(
                arrow.from.name.span(),
                two_arrows(&arrow.event, &arrow.from.name),
            ));
        }
    }
    let event_names: Vec<Ident> = events.iter().map(|(_, o, _)| o.clone()).collect();
    let carried: Vec<(Ident, Vec<Ident>)> = events
        .iter()
        .map(|(_, o, fields)| (o.clone(), fields.iter().map(|(f, _)| f.clone()).collect()))
        .collect();
    // The pattern of an event, binding each field `body` uses and ignoring the others.
    let event_pattern = |event: &Ident, body: &TokenStream| -> TokenStream {
        let fields = &events
            .iter()
            .find(|(_, o, _)| o == event)
            .map(|(_, _, f)| f.clone())
            .unwrap_or_default();
        if fields.is_empty() {
            quote_spanned! {event.span()=> #event_type::#event }
        } else {
            let bound = fields.iter().map(|(field, _)| {
                if uses(body, field) {
                    quote! { #field }
                } else {
                    quote! { #field: _ }
                }
            });
            quote_spanned! {event.span()=> #event_type::#event { #(#bound),* } }
        }
    };
    let error_names: Vec<Ident> = command.errors.iter().map(|(_, o, _)| o.clone()).collect();
    let error_carried: Vec<(Ident, Vec<Ident>)> = command
        .errors
        .iter()
        .map(|(_, o, fields)| (o.clone(), fields.iter().map(|(f, _)| f.clone()).collect()))
        .collect();
    let error_type = crate::names::error_of(name);
    let error_kind_type = crate::names::error_kind_of(name);
    let error: TokenStream = if command.no_error {
        quote! { ::trustbelt_domain::decider::NoError }
    } else {
        quote! { #error_type }
    };
    let error_kind: TokenStream = if command.no_error {
        quote! { ::trustbelt_domain::decider::NoError }
    } else {
        quote! { #error_kind_type }
    };
    // The pattern of an error, ignoring what it carries.
    let error_pattern = |error: &Ident| -> TokenStream {
        let carries = command
            .errors
            .iter()
            .find(|(_, o, _)| o == error)
            .is_some_and(|(_, _, fields)| !fields.is_empty());
        if carries {
            quote_spanned! {error.span()=> #error_type::#error { .. } }
        } else {
            quote_spanned! {error.span()=> #error_type::#error }
        }
    };

    // A command that creates its aggregate is decided in one state, the one the aggregate stands
    // in before anything happened to it: where an aggregate stands under the key, the frame
    // rejects the command before any decision (`created_in`). So `decide` has the one row of that
    // state, its events start there and its examples are given it; the block writes the rest.
    if command.creates {
        creating(&command)?;
    }
    // The states of the aggregate, as the decision names them: each once.
    let mut states: Vec<StatePat> = Vec::new();
    for (alternatives, tree) in &command.decide {
        tree.check(&carried, &error_carried, name)?;
        for state in alternatives {
            if states.iter().any(|p| p.name == state.name) {
                return Err(syn::Error::new(
                    state.name.span(),
                    format!(
                        "`decide` names the state `{}` twice: each state is decided in one row; \
                         delete it from this one, or merge the two rows",
                        state.name
                    ),
                ));
            }
            states.push(state.clone());
        }
    }
    for arrow in &command.arrows {
        if !states.iter().any(|p| p.name == arrow.from.name) {
            return Err(syn::Error::new(
                arrow.from.name.span(),
                format!(
                    "`decide` names no state `{}`: the decision names every state of `{aggregate}`",
                    arrow.from.name
                ),
            ));
        }
    }

    // An event decided in a state starts its arrow there.
    for (alternatives, tree) in &command.decide {
        for event in tree.events() {
            for state in alternatives {
                let drawn = command
                    .arrows
                    .iter()
                    .any(|a| a.event == *event && a.from.name == state.name);
                if !drawn {
                    return Err(syn::Error::new(
                        event.span(),
                        format!(
                            "`{event}` is decided in the state `{}`, and has no arrow from it: \
                             an event changes the aggregate along its arrow from the state it is \
                             decided in; write the arrow in `events` (`{event}: {} => \
                             <the state it leads to>,`), or decide something else here",
                            state.name, state.name
                        ),
                    ));
                }
            }
        }
    }
    // Each arrow's name: the event's, when it has one arrow, and the event's with the state it
    // starts from, when it has several (`ExpiredFromScoring`).
    let arrow_type = crate::names::arrow_of(name);
    let arrow_name = |arrow: &Arrow| -> Ident {
        let several = command
            .arrows
            .iter()
            .filter(|a| a.event == arrow.event)
            .count()
            > 1;
        if several {
            joined(
                arrow.event.span(),
                &[&arrow.event, &"From", &arrow.from.name],
            )
        } else {
            arrow.event.clone()
        }
    };

    // An arrow binds the fields of its event and the state it starts from, each to a name of
    // its own.
    for arrow in &command.arrows {
        let fields: Vec<Ident> = arrow.fields.iter().map(|(f, _)| f.clone()).collect();
        if let Some(bound) = arrow.from.bound() {
            crate::fields::not_hiding(&fields, &bound)?;
        }
    }
    // A decision binds `command` and the state it decides in, and each `match` in it what its
    // arms bind: none of them hides another.
    for (alternatives, tree) in &command.decide {
        // A row of several states binds one name in each, or none.
        let shared = shared_binding(alternatives, DECIDE_EXAMPLE)?;
        // `command` is the block's name for the command decided: the author binds it nowhere.
        let mut bound = Vec::new();
        bound.extend(shared.clone());
        for pattern in tree.patterns() {
            crate::fields::bound_in(pattern, &mut bound);
        }
        if let Some(written) = bound.iter().find(|bound| *bound == "command") {
            return Err(syn::Error::new(
                written.span(),
                "`command` is the name `decide` gives the command it decides \
                 (`command.payment`), so a name bound here as `command` would hide it: whatever \
                 reads `command` in this row would read what you bound instead. Give it a name \
                 of its own, as in `Open(order) => if command.payment == Payment::Succeeded { \
                 Paid } else { Failed },`",
            ));
        }
        let mut seen = vec![Ident::new("command", name.span())];
        if let Some(bound) = shared {
            crate::fields::not_hiding(&seen, &bound)?;
            seen.push(bound);
        }
        tree.bindings(&seen)?;
    }
    // An arrow reads what its event carries and the state it starts from, and nothing else:
    // `evolved` takes the event and the old aggregate alone.
    for arrow in &command.arrows {
        let mut readable: Vec<Ident> = arrow.fields.iter().map(|(f, _)| f.clone()).collect();
        readable.extend(arrow.from.bound());
        if let Some(name) = names_read(&arrow.to.tokens())
            .into_iter()
            .find(|n| !readable.contains(n))
        {
            let fields: Vec<Ident> = arrow.fields.iter().map(|(f, _)| f.clone()).collect();
            let carries = if fields.is_empty() {
                "carries nothing".to_string()
            } else {
                format!("carries {}", crate::tree::listed(&fields))
            };
            let state = match arrow.from.bound() {
                Some(bound) => format!("`{bound}`, the state it starts from"),
                None => format!(
                    "the state it starts from, unnamed here: write `{}(name)` to read it",
                    arrow.from.name
                ),
            };
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "the arrow of `{}` reads `{name}`, which is neither a field of the event nor \
                     the state it starts from: the event {carries}, and the arrow may read \
                     {state}. The arrow is how the event changes the aggregate, so it reads \
                     nothing else; give the event a field for what the decision knows",
                    arrow.event
                ),
            ));
        }
    }

    // An aggregate of one state: its one row names it, and it is always in it.
    let one_state = command
        .decide
        .iter()
        .any(|(states, _)| states.iter().any(|p| p.is_the_aggregate(aggregate)));
    // Each event: its arrows, how it changes the aggregate, as formula and as code.
    let mut applied = Vec::new();
    let mut applies = Vec::new();
    let mut along_arms = Vec::new();
    let mut arrow_kinds = Vec::new();
    // The proof that each event lands, written as one assertion for each arrow at the arrow's
    // own line, so that an arrow which breaks the invariant of a state is reported there.
    let mut lands = Vec::new();
    for (_, event, _) in &events {
        let arrows: Vec<&Arrow> = command
            .arrows
            .iter()
            .filter(|a| a.event == *event)
            .collect();
        let mut formula_arms = Vec::new();
        let mut code_arms = Vec::new();
        for state in &states {
            let from: Vec<&&Arrow> = arrows
                .iter()
                .filter(|a| a.from.name == state.name)
                .collect();
            match from.as_slice() {
                [] => {
                    let pattern = state.ignoring(aggregate);
                    formula_arms.push(quote! { #pattern => #the_aggregate });
                    code_arms.push(quote! { #pattern => #the_aggregate });
                }
                [arrow] => {
                    let formula = arrow.to.value(aggregate, Mode::Formula);
                    let code = arrow.to.value(aggregate, Mode::Code);
                    let pattern = arrow.from.pattern_for(aggregate, &arrow.to.tokens());
                    formula_arms.push(quote! { #pattern => #formula });
                    code_arms.push(quote! { #pattern => #code });
                }
                [_, second, ..] => {
                    return Err(syn::Error::new(
                        second.from.name.span(),
                        two_arrows(event, &state.name),
                    ));
                }
            }
        }
        // The fields the arrows read: a field of a state written with the same name is not read.
        let targets: TokenStream = arrows.iter().map(|a| a.to.tokens()).collect();
        let read: TokenStream = names_read(&targets)
            .into_iter()
            .map(|name| quote! { #name })
            .collect();
        let binding = event_pattern(event, &read);
        let at_event = crate::fields::own_at("aggregate", event.span());
        if !one_state {
            // An event changes the aggregate along each of its arrows, from the state it starts
            // at; in any other state, where the frame never decides it, or a state `decide` leaves
            // out, the block keeps the aggregate as it is.
            let chain = |mode: Mode| {
                arrows
                    .iter()
                    .rev()
                    .fold(quote! { #at_event }, |otherwise, arrow| {
                        let value = arrow.to.value(aggregate, mode);
                        let pattern = arrow.from.pattern_for(aggregate, &arrow.to.tokens());
                        quote! { if let #pattern = #at_event { #value } else { #otherwise } }
                    })
            };
            let (formula, code) = (chain(Mode::Formula), chain(Mode::Code));
            applied.push(quote_spanned! {event.span()=> #binding => #formula });
            applies.push(quote_spanned! {event.span()=> #binding => #code });
        } else {
            applied.push(quote_spanned! {event.span()=>
                #binding => match #at_event { #(#formula_arms,)* }
            });
            applies.push(quote_spanned! {event.span()=>
                #binding => match #at_event { #(#code_arms,)* }
            });
        }
        let ignoring = event_pattern(event, &TokenStream::new());
        for arrow in &arrows {
            let variant = arrow_name(arrow);
            let from = &arrow.from.name;
            let to = &arrow.to.name;
            // An aggregate of one state is always in that state.
            let walks = if *from == *aggregate {
                quote! { true }
            } else {
                quote_spanned! {to.span()=> (before is #from) && (after is #to) }
            };
            along_arms.push(quote_spanned! {to.span()=>
                #arrow_type::#variant => #walks
            });
            arrow_kinds.push(
                quote_spanned! {variant.span()=> #arrow_type::#variant => #kind_type::#event },
            );
        }
        let checks = arrows.iter().map(|arrow| {
            let variant = arrow_name(arrow);
            let from = &arrow.from.name;
            let to = &arrow.to.name;
            let starts = if *from == *aggregate {
                quote! { true }
            } else {
                quote! { #the_aggregate is #from }
            };
            let the_aggregate = crate::fields::own_at("aggregate", to.span());
            let at = to.span();
            let suggested = format!("lemma_{}_keeps_the_invariant", crate::fields::snake_case(event));
            let consistent = crate::told::assert(
                at,
                &format!(
                    "the arrow of `{event}` from `{from}` builds a value of `{to}` that breaks the \
                     invariant of `{to}`: write the arrow so that what it builds keeps that \
                     invariant, or reject in `decide` the commands that would break it. Where \
                     every command `decide` lets through keeps it, Verus needs an argument it \
                     does not find alone (a product of two numbers, a helper that calls itself): \
                     write a lemma by hand that gives it, `proof fn {suggested}(before: \
                     {aggregate}, after: {aggregate})`, and name it after the arrow: `{event}: .. \
                     => .., proved by {suggested},`"
                ),
                &quote_spanned! {at=>
                    <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::consistent(
                        &<#aggregate as ::trustbelt_domain::aggregate::Aggregate>::evolved(#the_aggregate, Self::aggregate_event(event)),
                    )
                },
            );
            let along = crate::told::assert(
                at,
                &format!(
                    "the event `{event}` from `{from}` does not lead to `{to}`, as its arrow says; \
                     the block writes what the event does from the arrow, so the fault is the \
                     block's, not the text's: report it at {}/issues",
                    env!("CARGO_PKG_REPOSITORY")
                ),
                &quote_spanned! {at=>
                    Self::along(
                        #arrow_type::#variant,
                        &#the_aggregate,
                        &<#aggregate as ::trustbelt_domain::aggregate::Aggregate>::evolved(#the_aggregate, Self::aggregate_event(event)),
                    )
                },
            );
            // The lemma by hand, where the arrow names one: called with the aggregate before the
            // event and after it, at the lemma's name, before the assertion it helps.
            let argued = arrow.proved.as_ref().map(|lemma| {
                quote_spanned! {lemma.span()=>
                    #lemma(
                        #the_aggregate,
                        <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::evolved(#the_aggregate, Self::aggregate_event(event)),
                    );
                }
            });
            quote_spanned! {at=>
                if #starts {
                    #argued
                    #consistent
                    #along
                }
            }
        });
        lands.push(quote_spanned! {event.span()=>
            #ignoring => { #(#checks)* }
        });
    }

    // The decision, written once, as formula and as code.
    let used: TokenStream = command
        .decide
        .iter()
        .map(|(_, tree)| tree.tokens())
        .collect();
    let command_parameter = if uses(&used, &Ident::new("command", name.span())) {
        quote! { command }
    } else {
        quote! { _command }
    };
    // A row of several states that reads the name it binds in each is written once for each
    // state, each with its own binding; one that reads none is one arm of them all.
    let decision = |mode: Mode| {
        // A command that creates: its one row where the aggregate stands in that state, and
        // nothing elsewhere, where the frame never asks.
        if command.creates
            && let [(alternatives, tree)] = command.decide.as_slice()
            && let [state] = alternatives.as_slice()
        {
            let body = tree.tokens();
            let written = tree.written(mode, &event_type, &error);
            let pattern = state.pattern_for(aggregate, &body);
            // An aggregate of one state stands in it always.
            if state.is_the_aggregate(aggregate) {
                return quote! { match *#the_aggregate { #pattern => { #written } } };
            }
            let never = quote_spanned! {command.verb.span()=> Ok(None) };
            return quote! { if let #pattern = *#the_aggregate { #written } else { #never } };
        }
        // Each row as the arms it becomes: a row of several states that reads the name it binds,
        // one for each state; one that reads none, one arm of them all.
        let arms: Vec<(TokenStream, TokenStream)> = command
            .decide
            .iter()
            .flat_map(|(alternatives, tree)| {
                let body = tree.tokens();
                let written = tree.written(mode, &event_type, &error);
                let reads = alternatives
                    .iter()
                    .any(|p| p.bound().is_some_and(|bound| uses(&body, &bound)));
                if alternatives.len() > 1 && reads {
                    return alternatives
                        .iter()
                        .map(|p| (p.pattern_for(aggregate, &body), written.clone()))
                        .collect::<Vec<_>>();
                }
                let patterns = alternatives.iter().map(|p| {
                    if alternatives.len() > 1 {
                        p.ignoring(aggregate)
                    } else {
                        p.pattern_for(aggregate, &body)
                    }
                });
                vec![(quote! { #(#patterns)|* }, written)]
            })
            .collect();
        // An aggregate of one state is always in it, and its one row is the whole decision.
        if one_state {
            let arms = arms
                .iter()
                .map(|(pattern, written)| quote! { #pattern => { #written } });
            return quote! { match *#the_aggregate { #(#arms)* } };
        }
        // A command that changes is decided only on an aggregate that stands under its key, so
        // its initial state is met only where an arrow leads back to it or the context holds the
        // aggregate alone, and the rule `known` says which: where it is not, `decide` leaves it
        // out, and the block writes what a state left out gives, nothing, which the frame never
        // reads where the rows are right. The rows are tried in order, as the arms of a `match`.
        let never = quote_spanned! {command.verb.span()=> Ok(None) };
        arms.iter()
            .rev()
            .fold(never, |otherwise, (pattern, written)| {
                quote! { if let #pattern = *#the_aggregate { #written } else { #otherwise } }
            })
    };
    let decided = decision(Mode::Formula);
    let decide = decision(Mode::Code);

    // An example of each arrow, and of each error.
    let mut event_examples: Vec<(Ident, TokenStream)> = Vec::new();
    // The proof that each example walks its arrow, at the example's own line.
    let mut gives = Vec::new();
    let mut error_examples = Vec::new();
    // The proof that each error's example gives it, at the example's own line.
    let mut rejections = Vec::new();
    for example in &command.examples {
        let known = if example.rejected {
            &error_names
        } else {
            &event_names
        };
        if !known.contains(&example.name) {
            return Err(syn::Error::new(
                example.name.span(),
                if example.rejected {
                    format!("`{}` is not an error of `{name}`", example.name)
                } else {
                    format!(
                        "`{}` is not an event of `{name}`; write `reject {}` for an error",
                        example.name, example.name
                    )
                },
            ));
        }
        let value = example.aggregate.value(aggregate, Mode::Formula);
        let given = twin(
            &{
                let c = &example.command;
                quote! { #c }
            },
            Mode::Formula,
        );
        let example_name = &example.name;
        let the_arrow = crate::fields::own_at("arrow", example_name.span());
        if example.rejected {
            let carried = error_carried
                .iter()
                .find(|(o, _)| o == example_name)
                .map(|(_, fields)| fields.clone())
                .unwrap_or_default();
            // An example states the exact error it expects, with each value it carries.
            crate::tree::fields_given(
                "error",
                "example",
                example_name,
                &carried,
                &example.carries,
                name,
            )?;
            // The exact error the example expects, with what it carries.
            let expected = if example.carries.is_empty() {
                quote_spanned! {example_name.span()=> #error_type::#example_name }
            } else {
                let fields = example.carries.iter().map(|(field, value)| {
                    let value = twin(&quote! { #value }, Mode::Formula);
                    quote_spanned! {field.span()=> #field: #value }
                });
                quote_spanned! {example_name.span()=> #error_type::#example_name { #(#fields),* } }
            };
            error_examples.push(quote_spanned! {example_name.span()=>
                #error_kind_type::#example_name => Some((#value, #given, #expected))
            });
            let at = example_name.span();
            let state = &example.aggregate.name;
            let carrying = if example.carries.is_empty() {
                String::new()
            } else {
                " and what the example says it carries".to_string()
            };
            let consistent = crate::told::assert(
                at,
                &format!(
                    "the example of `reject {example_name}` starts from a value of `{state}` that \
                     breaks the invariant of `{state}`: write an aggregate that keeps it"
                ),
                &quote_spanned! {at=> <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::consistent(&#value) },
            );
            let rejected = crate::told::assert(
                at,
                &format!(
                    "the example of `reject {example_name}` is not rejected with `{example_name}`\
                     {carrying}: `decide`, given the aggregate and the command the example writes, \
                     decides otherwise; write an example that `decide` rejects so, or change \
                     `decide`"
                ),
                &quote_spanned! {at=> Self::decided(&#value, &#given) == Err::<Option<#event_type>, #error>(#expected) },
            );
            rejections.push(quote_spanned! {at=>
                #error_kind_type::#example_name => {
                    #consistent
                    #rejected
                }
            });
        } else {
            let arrows: Vec<&Arrow> = command
                .arrows
                .iter()
                .filter(|a| a.event == *example_name)
                .collect();
            // The state the example starts from says which arrow it walks.
            let start = &example.aggregate.name;
            let Some(arrow) = arrows.iter().find(|a| a.from.name == *start) else {
                let starts: Vec<String> = arrows
                    .iter()
                    .map(|a| format!("`{}`", a.from.name))
                    .collect();
                let one = if arrows.len() == 1 {
                    "its arrow starts"
                } else {
                    "its arrows start"
                };
                return Err(syn::Error::new(
                    start.span(),
                    format!(
                        "the example of `{example_name}` starts from `{start}`, and `{example_name}` \
                         has no arrow from `{start}`: {one} from {}, and the example of an arrow \
                         starts from the state it starts from; write `{example_name}: given <a \
                         value of {}>, when ..;`",
                        crate::document::text::listed(&starts, "and"),
                        arrows
                            .first()
                            .map(|a| a.from.name.to_string())
                            .unwrap_or_default()
                    ),
                ));
            };
            let variant = arrow_name(arrow);
            if event_examples.iter().any(|(v, _)| *v == variant) {
                return Err(syn::Error::new(
                    example_name.span(),
                    format!(
                        "the arrow of `{example_name}` from `{start}` has two examples: one is \
                         enough; delete this one, or start it from another state of an arrow of \
                         `{example_name}`"
                    ),
                ));
            }
            event_examples.push((
                variant.clone(),
                quote_spanned! {example_name.span()=>
                    #arrow_type::#variant => (#value, #given)
                },
            ));
            let at = example_name.span();
            let state = &example.aggregate.name;
            let written = if arrows.len() > 1 {
                format!("{example_name} from {}", arrow.from.name)
            } else {
                format!("{example_name}")
            };
            let (from, to) = (&arrow.from.name, &arrow.to.name);
            let consistent = crate::told::assert(
                at,
                &format!(
                    "the example of `{written}` starts from a value of `{state}` that breaks the \
                     invariant of `{state}`: write an aggregate that keeps it"
                ),
                &quote_spanned! {at=> <#aggregate as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Self::example(#the_arrow).0) },
            );
            let walks = crate::told::assert(
                at,
                &format!(
                    "the example of `{written}` does not walk its arrow: `decide`, given the \
                     aggregate and the command the example writes, does not give `{example_name}` \
                     from `{from}` to `{to}`; write an example that does, or change `decide`"
                ),
                &quote_spanned! {at=>
                    Self::decided(&Self::example(#the_arrow).0, &Self::example(#the_arrow).1) matches Ok(Some(event))
                        && Self::kind(event) == Self::arrow_kind(#the_arrow)
                        && Self::along(
                            #the_arrow,
                            &Self::example(#the_arrow).0,
                            &<#aggregate as ::trustbelt_domain::aggregate::Aggregate>::evolved(Self::example(#the_arrow).0, Self::aggregate_event(event)),
                        )
                },
            );
            gives.push(quote_spanned! {at=>
                #arrow_type::#variant => {
                    #consistent
                    #walks
                }
            });
        }
    }
    // The command as an example writes it.
    let sent = if command.fields.is_empty() {
        name.to_string()
    } else {
        format!("{name} {{ .. }}")
    };
    for arrow in &command.arrows {
        let variant = arrow_name(arrow);
        if !event_examples.iter().any(|(v, _)| *v == variant) {
            let (event, from) = (&arrow.event, &arrow.from.name);
            let written = if variant == *event {
                format!("`{event}`")
            } else {
                format!("`{event}` from `{from}`")
            };
            return Err(syn::Error::new(
                arrow.event.span(),
                format!(
                    "the arrow of {written} has no example: write an aggregate and a command that \
                     walk it in `examples`, as in `{event}: given <a value of {from}>, when \
                     {sent};`; an arrow nothing walks is deleted"
                ),
            ));
        }
    }
    let event_examples: Vec<TokenStream> = event_examples.into_iter().map(|(_, e)| e).collect();
    for (wanted, given, kind) in [(
        &error_names,
        &command
            .examples
            .iter()
            .filter(|e| e.rejected)
            .collect::<Vec<_>>(),
        "error",
    )] {
        for one in wanted.iter() {
            let count = given.iter().filter(|e| e.name == *one).count();
            if count == 0 {
                let reject = if kind == "error" { "reject " } else { "" };
                // An error that carries data is written with the value of each field.
                let carried: Vec<String> = error_carried
                    .iter()
                    .find(|(o, _)| o == one)
                    .map(|(_, fields)| fields.iter().map(|f| format!("{f}: <value>")).collect())
                    .unwrap_or_default();
                let written = if carried.is_empty() {
                    format!("{one}")
                } else {
                    format!("{one} {{ {} }}", carried.join(", "))
                };
                return Err(syn::Error::new(
                    one.span(),
                    format!(
                        "the {kind} `{one}` has no example: write an aggregate and a command that \
                         give it in `examples`, as in `{reject}{written}: given <state>, when \
                         {sent};`; an {kind} no input gives is deleted"
                    ),
                ));
            }
            if count > 1 {
                return Err(syn::Error::new(
                    one.span(),
                    format!("the {kind} `{one}` has two examples"),
                ));
            }
        }
    }
    let apart = crate::formula::texts_told_apart(command.writes_text);
    let lists = crate::formula::lists_changed(command.changes_a_list);
    let gives_errors = if command.no_error {
        quote! {}
    } else {
        quote! { match #the_kind { #(#rejections)* } }
    };
    let error_example = if command.no_error {
        quote! { None }
    } else {
        quote! { match #the_kind { #(#error_examples,)* } }
    };

    let docs = &command.docs;
    // A command that carries nothing is a unit struct, written by its name alone.
    let fields = if command.fields.is_empty() {
        quote! { ; }
    } else {
        let fields = command
            .fields
            .iter()
            .map(|(docs, field, ty)| quote! { #(#docs)* pub #field: #ty });
        quote! { { #(#fields),* } }
    };
    let event_variants = events.iter().map(|(docs, event, fields)| {
        if fields.is_empty() {
            quote! { #(#docs)* #event }
        } else {
            let fields = fields.iter().map(|(field, ty)| quote! { #field: #ty });
            quote! { #(#docs)* #event { #(#fields),* } }
        }
    });
    let kind_variants = events.iter().map(|(_, event, _)| event);
    let kind_arms = events.iter().map(|(_, event, _)| {
        let ignoring = event_pattern(event, &TokenStream::new());
        quote_spanned! {event.span()=> #ignoring => #kind_type::#event }
    });
    let error_enum = if command.no_error {
        quote! {}
    } else {
        let variants = command.errors.iter().map(|(docs, o, fields)| {
            if fields.is_empty() {
                quote! { #(#docs)* #o }
            } else {
                let fields = fields.iter().map(|(field, ty)| quote! { #field: #ty });
                quote! { #(#docs)* #o { #(#fields),* } }
            }
        });
        let kinds = command.errors.iter().map(|(_, o, _)| o);
        let doc = format!(" Why `{name}` is rejected, with what each reason carries.");
        let kind_doc =
            format!(" The kinds of error of `{name}`: each error without what it carries.");
        quote! {
            #[doc = #doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #error_type { #(#variants),* }

            #[doc = #kind_doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #error_kind_type { #(#kinds),* }
        }
    };
    let error_kind_body = if command.no_error {
        quote! { #the_error }
    } else {
        let arms = command.errors.iter().map(|(_, o, _)| {
            let pattern = error_pattern(o);
            quote_spanned! {o.span()=> #pattern => #error_kind_type::#o }
        });
        quote! { match #the_error { #(#arms,)* } }
    };
    let event_doc = format!(
        " What `{name}` can do: each of its events is an event of `{aggregate}`, with what it \
         carries."
    );
    let arrow_variants = command.arrows.iter().map(|arrow| {
        let variant = arrow_name(arrow);
        let doc = format!(" `{}` from `{}`.", arrow.event, arrow.from.name);
        quote! { #[doc = #doc] #variant }
    });
    let arrow_doc = format!(" The arrows of `{name}`: one for each state an event starts from.");
    let kind_doc = format!(" The kinds of event of `{name}`: each event without what it carries.");

    // Whether the frame creates the aggregate with the command or changes one with it: a command
    // is created in a table, or changed in one, only as its own word says.
    let marker = if command.creates {
        quote_spanned! {command.verb.span()=> impl ::trustbelt_domain::decider::Creates for #name {} }
    } else {
        quote_spanned! {command.verb.span()=> impl ::trustbelt_domain::decider::Changes for #name {} }
    };
    // A command every field of which is the sender's: what a row of `facts: none`, an `internal`
    // row and a row of `policies` that issues it take.
    // Or one with a field `from facts`: what the unit of work reads from the context, and every
    // other field the sender's, which a reading gives back as it came.
    let senders = if command.from_facts.is_empty() {
        quote_spanned! {name.span()=> impl ::trustbelt_domain::decider::NoFieldFromFacts for #name {} }
    } else {
        let other = Ident::new("other", Span::mixed_site());
        let sent: Vec<TokenStream> = command
            .fields
            .iter()
            .filter(|(_, field, _)| !command.from_facts.contains(field))
            .map(|(_, field, _)| quote! { self.#field == #other.#field })
            .collect();
        let alike = if sent.is_empty() {
            quote! { true }
        } else {
            quote! { #(#sent)&&* }
        };
        quote_spanned! {name.span()=>
            impl ::trustbelt_domain::decider::FieldsFromFacts for #name {
                open spec fn sent_alike(self, #other: Self) -> bool {
                    #alike
                }
            }
        }
    };
    let traits = crate::names::spec_traits();
    let written = quote! {
            #(#docs)*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub struct #name #fields

            #[doc = #event_doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #event_type { #(#event_variants),* }

            #[doc = #kind_doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #kind_type { #(#kind_variants),* }

            #error_enum

            #[doc = #arrow_doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #arrow_type { #(#arrow_variants),* }

            impl #event_type {
                /// How the event changes the aggregate.
                pub open spec fn applied(self, #the_aggregate: #aggregate) -> #aggregate {
                    match self { #(#applied,)* }
                }

                /// How the event changes the aggregate, as code.
                pub fn apply(self, #the_aggregate: #aggregate) -> (after: #aggregate)
                    ensures
                        after == self.applied(#the_aggregate),
                {
                    match self { #(#applies,)* }
                }

            }

            #marker

            #senders

            impl ::trustbelt_domain::decider::Decider for #name {
                type Aggregate = #aggregate;

                type Error = #error;

                type ErrorKind = #error_kind;

                open spec fn error_kind(#the_error: #error) -> #error_kind {
                    #error_kind_body
                }

                type Event = #event_type;

                type Kind = #kind_type;

                open spec fn kind(event: #event_type) -> #kind_type {
                    match event { #(#kind_arms,)* }
                }

                open spec fn decided(#the_aggregate: &#aggregate, #command_parameter: &#name) -> Result<Option<#event_type>, #error> {
                    #decided
                }

                open spec fn aggregate_event(event: #event_type) -> #aggregate_event {
                    #aggregate_event::#name(event)
                }

                type Arrow = #arrow_type;

                open spec fn arrow_kind(arrow: #arrow_type) -> #kind_type {
                    match arrow { #(#arrow_kinds,)* }
                }

                open spec fn along(arrow: #arrow_type, before: &#aggregate, after: &#aggregate) -> bool {
                    match arrow { #(#along_arms,)* }
                }

                open spec fn example(#the_arrow: #arrow_type) -> (#aggregate, #name) {
                    match #the_arrow { #(#event_examples,)* }
                }

                open spec fn error_example(#the_kind: #error_kind) -> Option<(#aggregate, #name, #error)> {
                    #error_example
                }

                fn decide(#the_aggregate: &#aggregate, #command_parameter: &#name) -> (decision: Result<Option<#event_type>, #error>) {
                    #decide
                }

                fn occurred(event: &#event_type) -> (aggregate_event: #aggregate_event) {
                    #aggregate_event::#name(*event)
                }

                proof fn event_lands(#the_aggregate: #aggregate, command: #name, event: #event_type) {
                    #lists
                    match event { #(#lands)* }
                }

                proof fn example_walks_its_arrow(#the_arrow: #arrow_type) {
                    #apart
                    match #the_arrow { #(#gives)* }
                }

                proof fn example_gives_its_error(#the_kind: #error_kind) {
                    #apart
                    #gives_errors
                }
            }
    };
    // The types stand where the block does; the event's functions and the frame's traits, with
    // what Verus proves of the decision, in a module of the block's own, so that a proof by hand
    // beside the block is proved apart from them.
    // Everything in a module of the block's own, each name given back where the block stands:
    // so that a proof by hand beside the block is proved apart from what Verus proves of it, and
    // from the functions the compiler derives for its types (`crate::apart`).
    let apart = crate::apart::whole(
        &crate::apart::named(name, "command"),
        &format!(
            "What `command!` writes for `{name}`: the command, its event, kinds, errors and arrows, how its event is applied, and the frame's `Decider`."
        ),
        written,
    );
    Ok(quote! {
        ::vstd::prelude::verus! {
            #traits
            #apart
        }
    })
}

/// Refuses, in a command that creates its aggregate, a second row of `decide` or a row of several
/// states, an arrow from another state than the one row's, and an example given another state:
/// the frame decides such a command only where no aggregate stands under its key yet, on the
/// aggregate's initial value. Which state that is, `aggregate!` says; the rule `known` holds that
/// the row names it.
fn creating(command: &Command) -> syn::Result<()> {
    let (name, aggregate) = (&command.name, &command.aggregate);
    let why = format!(
        "`{name}` creates `{aggregate}`, so the frame decides it only where no `{aggregate}` \
         stands under its key yet, in the state `initial` of `{aggregate}` gives; where one \
         stands, it rejects the command before any decision"
    );
    let first = command
        .decide
        .first()
        .and_then(|(states, _)| states.first())
        .map(|state| state.name.clone());
    let Some(initial) = first else {
        return Ok(());
    };
    for (row, (states, _)) in command.decide.iter().enumerate() {
        for (at, state) in states.iter().enumerate() {
            if row == 0 && at == 0 {
                continue;
            }
            return Err(syn::Error::new(
                state.name.span(),
                format!(
                    "{why}: `decide` has the one row of `{initial}`, and the block writes what the \
                     frame never asks; delete `{}` from `decide`",
                    state.name
                ),
            ));
        }
    }
    for arrow in &command.arrows {
        if arrow.from.name != initial {
            return Err(syn::Error::new(
                arrow.from.name.span(),
                format!(
                    "{why}: each of its events starts from `{initial}`, the state `decide` names; \
                     start `{}` from `{initial}`, or let a command that `changes` `{aggregate}` \
                     give it",
                    arrow.event
                ),
            ));
        }
    }
    for example in &command.examples {
        let given = &example.aggregate.name;
        if *given != initial {
            return Err(syn::Error::new(
                given.span(),
                format!(
                    "{why}: its examples are given `{initial}`, where it is decided; write `given \
                     {initial}`"
                ),
            ));
        }
    }
    Ok(())
}

/// The refusal of a state named twice on the lines of one event: what to delete.
fn two_arrows(event: &Ident, state: &Ident) -> String {
    format!(
        "`{event}` has two arrows from `{state}`: an event has one arrow from each state it \
         starts from, and `{state}` is named before on a line of `{event}`; delete `{state}` from \
         this line, or from the line that names it first"
    )
}
