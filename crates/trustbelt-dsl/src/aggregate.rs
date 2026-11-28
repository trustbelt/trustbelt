//! `aggregate!`: an aggregate, as a container of its states.
//!
//! ```text
//! aggregate! {
//!     /// An order.
//!     Order {
//!         /// Waiting for a payment.
//!         Open { attempts: Attempts }
//!             invariant attempts.at_least_one()
//!             refuses { attempts: Attempts::NONE },
//!         Paid,
//!         Closed,
//!     }
//!     handles: RecordPayment,
//!     initial: Open { attempts: Attempts::THREE },
//!     terminal: Paid | Closed,
//!     steps left {
//!         Open(order) => order.attempts.count() + 1,
//!     }
//!     may become {
//!         Open(before) => itself(after): after.attempts <= before.attempts,
//!         Open => Paid | Closed,
//!     }
//! }
//! ```
//!
//! The head holds the aggregate's name and its states, and the fields follow it, as the tables
//! stand in the head of a bounded context. A state with an invariant gives a value of it that the
//! invariant refuses (`refuses`), which Verus proves it refuses; a state without one gives none.
//!
//! The end of a process is said once, in `terminal`. `steps left` names only the states that are
//! not terminal, and the block writes 0 for each terminal state; `may become` gives no row to a
//! terminal state, which may become only itself with every field kept, and the block writes that
//! row. An aggregate with `terminal: none` is no process and writes no `steps left`.
//!
//! A row of `steps left` or `may become` may name several states on its left, joined by `|`: it
//! holds for each of them, and becomes what one row for each would. Such a row binds one name in
//! each of its states, or none, and reads through it only fields that each of them holds, with one
//! type. Staying is `itself` on the right, in a row of one state as of several: `itself` is each
//! state of the left, and no other of them, so `Requested | Quoted => itself` lets a request stay
//! requested and never become quoted. The block knows what each state holds, so a state nothing
//! is read from is written by its name alone, `Open`, and `Open(_)` is refused.
//!
//! The events of an aggregate are the events of the commands that change it (`handles`), one
//! variant for each command. An aggregate with `terminal` states is a process, and each command
//! that changes it is a step of it; `terminal: none` says it is not one.

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use quote::{quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Expr, Ident, Token, Type};

use crate::fields::{
    Block, Ends, Field, Place, docs, documented, end_of_entry, is_key, is_word, once, uses, word,
};
use crate::formula::{Mode, formula};
use crate::state::{
    StateExpr, StatePat, alternatives, read_or_unbound, shared_binding, state_struct,
};

pub(crate) const FIELDS: &[Field] = &[
    Field {
        key: "handles",
        decides: "the commands that change the aggregate, after its states; its events are theirs",
        example: "handles: PlaceOrder, RecordPayment,",
    },
    Field {
        key: "initial",
        decides: "the state a new aggregate starts in, with what it holds",
        example: "initial: NotPlaced,",
    },
    Field {
        key: "terminal",
        decides: "the terminal states of the aggregate, a process: where it ends, each staying as it is; `none` when it is not a process",
        example: "terminal: Paid | Closed,",
    },
    Field {
        key: "steps left",
        decides: "the most events still to come in each state that is not terminal, above 0 (the block writes 0 for a terminal state); written only for a process, not after `terminal: none`",
        example: "steps left { NotPlaced => 5, Open(order) => order.attempts.count() + 1, }",
    },
    Field {
        key: "may become",
        decides: "what no event changes: each state that is not terminal, with each state it may ever become (`itself` for staying) and what it keeps on the way; a terminal state may become only itself, as it is, and the block writes that row",
        example: "may become { NotPlaced => itself | Open | Paid | Closed, Open(before) => itself(after): after.attempts <= before.attempts, Open => Paid | Closed, }",
    },
];

/// How a state with an invariant is written, with the value it refuses, for the messages.
const STATE_EXAMPLE: &str = "Quoted { member: MemberId, price: Money, due: Day } invariant price <= Money::LIMIT refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },";

/// A command of `handles` with the lemma by hand the proof of its transitions calls, for the
/// messages.
const PROVED_HANDLES: &str =
    "handles: Lay, Halve, proved by lemma_a_halved_carpet_covers_less, Cut,";

/// A row of `steps left` with the lemma by hand the proof that each event lowers it calls, for
/// the messages.
const PROVED_STEPS: &str = "Laid(carpet) => carpet.width.area(carpet.length) + 1, proved by lemma_a_shorter_carpet_has_fewer_steps_left,";

/// The same, for an aggregate of one state.
const ONE_STATE_EXAMPLE: &str = "Till of one state { takings: Money } invariant takings <= Money::LIMIT refuses { takings: Money(2000000) },";

pub(crate) struct State {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) fields: Option<Vec<(Ident, Type)>>,
    pub(crate) invariant: Option<StateInvariant>,
}

/// The invariant of a state, and the value of that state it refuses.
pub(crate) struct StateInvariant {
    pub(crate) formula: Expr,
    /// The value, after the word `refuses`: the state's name at the place of that word, with the
    /// fields written.
    pub(crate) refused: StateExpr,
}

/// A row of `may become`: the states it comes from, each state it may become, and what the
/// aggregate keeps on the way, said of one state it becomes.
pub(crate) struct Transition {
    pub(crate) from: Vec<StatePat>,
    pub(crate) to: Vec<Target>,
    pub(crate) keeps: Option<Expr>,
}

/// A state a row of `may become` may go to: one it names, or `itself`, each state on the left of
/// the row, with the name its value is bound to after (`itself(after)`).
#[derive(Clone)]
pub(crate) enum Target {
    State(StatePat),
    Itself { word: Ident, binding: Option<Ident> },
}

/// A row of `may become` of several states, as an author writes one, for the messages.
const SEVERAL_EXAMPLE: &str = "AwaitingKyc(before) | Scoring(before) => Declined(after): after.applicant == before.applicant && after.asked == before.asked,";

pub(crate) struct Aggregate {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    /// Whether the block writes a text with its content in its example data: then its proofs of
    /// example data use the frame's lemmas that tell two texts apart.
    pub(crate) writes_text: bool,
    pub(crate) commands: Vec<Ident>,
    /// For each command of `handles`, the lemma written by hand after it (`, proved by lemma_..`)
    /// that gives Verus the argument it needs to see that each of its events goes along a way of
    /// `may become`.
    pub(crate) handles_proofs: Vec<Option<Ident>>,
    /// An aggregate of one state: a struct, whose state is written with the aggregate's name.
    pub(crate) one_state: bool,
    pub(crate) states: Vec<State>,
    pub(crate) initial: StateExpr,
    pub(crate) terminal: Option<Vec<StatePat>>,
    /// Each row of `steps left`: the states it names, and their measure. `None` with `terminal:
    /// none`, where it is not written.
    pub(crate) steps_left: Option<Vec<(Vec<StatePat>, Expr)>>,
    /// For each row of `steps left`, the lemma written by hand after it (`, proved by lemma_..`)
    /// that gives Verus the argument it needs to see that each event from its states lowers them.
    pub(crate) steps_proofs: Vec<Option<Ident>>,
    /// The first word of `steps left` and of `may become` as written, where a state either leaves
    /// out is reported.
    pub(crate) steps_word: Ident,
    pub(crate) may_become_word: Ident,
    pub(crate) transitions: Vec<Transition>,
}

/// The head of an aggregate as the shop writes it, its states left out, for the messages.
const HEAD_EXAMPLE: &str = "Order { .. } handles: PlaceOrder, RecordPayment,";

impl Parse for Aggregate {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let writes_text = crate::formula::writes_a_text(&input.fork().parse::<TokenStream>()?);
        let docs = docs(input)?;
        let head = Place::new("aggregate", "in the head of the block", HEAD_EXAMPLE);
        let begin = input.cursor();
        let name = head.name(input, "the name of the aggregate")?;
        let block = Block {
            macro_name: "aggregate",
            name: name.to_string(),
            fields: FIELDS,
        };
        let head = head.at(
            format!("in the head of `{name}`"),
            format!("{name} {{ .. }} handles: PlaceOrder, RecordPayment,"),
        );
        if input.peek(Token![,]) && !input.peek2(Token![:]) {
            // The head as it was written before: the commands in it.
            return Err(crate::fields::here(
                input,
                format!(
                    "the head of an aggregate holds its name and its states, `{name} {{ .. }}`, \
                     and `handles` is a field after them, as in\n    {name} {{ .. }}\n    \
                     handles: PlaceOrder, RecordPayment,\nand for an aggregate of one state\n    \
                     {ONE_STATE_EXAMPLE}\n    handles: Open, Settle,"
                ),
            ));
        }
        let one_state = is_word(input, "of");
        let mut states = Vec::new();
        if one_state {
            let _of: Ident = input.parse()?;
            let message = format!("an aggregate of one state is written `{ONE_STATE_EXAMPLE}`");
            word(input, "one", &message)?;
            word(input, "state", &message)?;
            // The one state: what the aggregate holds, and its invariant.
            let (fields, invariant) = held(input, &name, true)?;
            end_of_entry(input, begin, Ends::Comma)?;
            states.push(State {
                docs: Vec::new(),
                name: name.clone(),
                fields,
                invariant,
            });
        } else {
            head.group(
                input,
                Delimiter::Brace,
                &format!(
                    "the states of `{name}` in braces after its name, or `of one state` and what \
                     it holds"
                ),
            )?;
            let inside;
            syn::braced!(inside in input);
            let place = head.at(format!("in the states of `{name}`"), STATE_EXAMPLE);
            while !inside.is_empty() {
                let docs = crate::fields::docs(&inside)?;
                let begin = inside.cursor();
                let state = place.name(&inside, "the name of a state")?;
                let (fields, invariant) = held(&inside, &state, false)?;
                states.push(State {
                    docs,
                    name: state,
                    fields,
                    invariant,
                });
                end_of_entry(&inside, begin, Ends::Comma)?;
            }
        }

        let begin = input.cursor();
        block.key_colon(input, "handles")?;
        let handles = block.place("handles");
        let mut commands = vec![handles.name(input, "a command that changes the aggregate")?];
        let handled = |command: &Ident| format!("the command `{command}` in `handles`");
        let mut handles_proofs = vec![crate::fields::proved_by(
            input,
            &handles,
            &handled(&commands[0]),
            PROVED_HANDLES,
        )?];
        while input.peek(Token![,]) {
            let ahead = input.fork();
            let _comma: Token![,] = ahead.parse()?;
            if ahead.is_empty() || FIELDS.iter().any(|f| is_key(&ahead, f.key)) {
                break;
            }
            let _comma: Token![,] = input.parse()?;
            let command = handles.name(input, "a command after `,`")?;
            handles_proofs.push(crate::fields::proved_by(
                input,
                &handles,
                &handled(&command),
                PROVED_HANDLES,
            )?);
            commands.push(command);
        }
        end_of_entry(input, begin, Ends::Comma)?;

        let begin = input.cursor();
        block.key_colon(input, "initial")?;
        let initial =
            StateExpr::read_alone(input, &block.place("initial"), "`initial` of `aggregate!`")?;
        end_of_entry(input, begin, Ends::Comma)?;

        let begin = input.cursor();
        block.key_colon(input, "terminal")?;
        let terminal = if is_word(input, "none") {
            let _none: Ident = input.parse()?;
            None
        } else {
            let states = alternatives(input, &block.place("terminal"))?;
            // States joined by `,` where `|` joins them: refused at the first, with the line
            // written so.
            let ahead = input.fork();
            let mut more: Vec<Ident> = Vec::new();
            while ahead.peek(Token![,]) && ahead.peek2(Ident) && !ahead.peek2(Token![|]) {
                let _comma: Token![,] = ahead.parse()?;
                if FIELDS.iter().any(|f| is_key(&ahead, f.key)) {
                    break;
                }
                let next: Ident = ahead.parse()?;
                // A word followed by `{` or `:` is a field, an old or misspelt one, which is
                // refused where a field is read.
                if ahead.peek(syn::token::Brace) || ahead.peek(Token![:]) {
                    break;
                }
                more.push(next);
            }
            if let Some(first) = more.first() {
                let mut all: Vec<String> = states.iter().map(|s| s.name.to_string()).collect();
                all.extend(more.iter().map(ToString::to_string));
                return Err(syn::Error::new(
                    first.span(),
                    format!(
                        "`aggregate!` for `{name}`, in `terminal`: the states of `terminal` are \
                         joined by `|`, not `,`, which ends the field; write `terminal: {},`",
                        all.join(" | ")
                    ),
                ));
            }
            Some(states)
        };
        end_of_entry(input, begin, Ends::Comma)?;

        old_field(input, &name, terminal.is_some())?;
        let (steps_word, steps_left, steps_proofs) = if terminal.is_some() {
            let steps_word = block.key(input, "steps left")?;
            let place = block.place("steps left");
            place.group(
                input,
                Delimiter::Brace,
                "the rows of `steps left` in braces",
            )?;
            let arms;
            syn::braced!(arms in input);
            let place = place.at(
                format!("in a row of `steps left` of `{name}`"),
                "Open(order) => order.attempts.count() + 1,",
            );
            let mut rows = Vec::new();
            let mut proofs = Vec::new();
            while !arms.is_empty() {
                let begin = arms.cursor();
                let states = alternatives(&arms, &place)?;
                let _arrow: Token![=>] = place.token(&arms, "`=>` after the states")?;
                let value = place.expr(&arms)?;
                proofs.push(crate::fields::proved_by(
                    &arms,
                    &place,
                    "the steps left of the row",
                    PROVED_STEPS,
                )?);
                rows.push((states, value));
                end_of_entry(&arms, begin, Ends::Comma)?;
            }
            (steps_word, Some(rows), proofs)
        } else {
            if is_key(input, "steps left") {
                return Err(crate::fields::here(
                    input,
                    format!(
                        "`{name}` has `terminal: none`: it is no process, which never ends, and has \
                         no `steps left`; delete it, or name the states where `{name}` ends in \
                         `terminal`"
                    ),
                ));
            }
            (name.clone(), None, Vec::new())
        };

        old_field(input, &name, terminal.is_some())?;
        let may_become_word = block.key(input, "may become")?;
        let place = block.place("may become");
        place.group(
            input,
            Delimiter::Brace,
            "the rows of `may become` in braces",
        )?;
        let arms;
        syn::braced!(arms in input);
        let place = place.at(
            format!("in a row of `may become` of `{name}`"),
            "Open(before) => itself(after): after.attempts <= before.attempts,",
        );
        let mut transitions = Vec::new();
        while !arms.is_empty() {
            let begin = arms.cursor();
            let from = alternatives(&arms, &place)?;
            let _arrow: Token![=>] =
                place.token(&arms, "`=>` after the states the row comes from")?;
            let to = alternatives(&arms, &place)?
                .into_iter()
                .map(|state| {
                    if state.name == "itself" {
                        Target::Itself {
                            word: state.name,
                            binding: state.binding,
                        }
                    } else {
                        Target::State(state)
                    }
                })
                .collect();
            let keeps = if arms.peek(Token![:]) {
                let _colon: Token![:] = arms.parse()?;
                Some(place.expr(&arms)?)
            } else {
                None
            };
            transitions.push(Transition { from, to, keeps });
            end_of_entry(&arms, begin, Ends::Comma)?;
        }

        if is_word(input, "refuses") || is_word(input, "broken") {
            let example = if one_state {
                ONE_STATE_EXAMPLE
            } else {
                STATE_EXAMPLE
            };
            return Err(crate::fields::here(
                input,
                format!(
                    "`aggregate!` has no field for the value an invariant refuses: it is written \
                     beside the invariant of its state, after the word `refuses`, as in\n    \
                     {example}\na state without an invariant writes none"
                ),
            ));
        }
        block.end(input)?;

        Ok(Aggregate {
            writes_text,
            docs,
            name,
            commands,
            handles_proofs,
            one_state,
            states,
            initial,
            terminal,
            steps_left,
            steps_proofs,
            steps_word,
            may_become_word,
            transitions,
        })
    }
}

/// Refuses the fields `rank` and `transitions` by their new names, `steps left` and `may become`.
fn old_field(input: ParseStream<'_>, name: &Ident, process: bool) -> syn::Result<()> {
    if is_word(input, "rank") {
        let said = if process {
            format!(
                "`rank` is now written `steps left`, with the same rows, as in\n    {}",
                FIELDS[3].example
            )
        } else {
            format!(
                "`aggregate!` has no field `rank`: what was `rank` is now `steps left`, and \
                 `{name}` has `terminal: none`, so it has none; delete it"
            )
        };
        return Err(crate::fields::here(input, said));
    }
    if is_word(input, "transitions") {
        return Err(crate::fields::here(
            input,
            format!(
                "`transitions` is now written `may become`, as in\n    {}",
                FIELDS[4].example
            ),
        ));
    }
    Ok(())
}

/// What a state holds, each field with its type, and its invariant with the value it refuses.
type Held = (Option<Vec<(Ident, Type)>>, Option<StateInvariant>);

/// What the state `state` holds, `{ attempts: Attempts }` when it holds anything, its invariant,
/// `invariant ..` when it has one, and then the value of it the invariant refuses,
/// `refuses { attempts: Attempts::NONE }`.
fn held(input: ParseStream<'_>, state: &Ident, one_state: bool) -> syn::Result<Held> {
    let example = if one_state {
        ONE_STATE_EXAMPLE
    } else {
        STATE_EXAMPLE
    };
    let fields = if input.peek(syn::token::Brace) {
        let held;
        syn::braced!(held in input);
        let place = Place::new("aggregate", format!("in the fields of `{state}`"), example);
        let mut fields = Vec::new();
        while !held.is_empty() {
            let field = place.name(&held, "the name of a field")?;
            let _colon: Token![:] = place.token(
                &held,
                &format!("`:` and the type of `{field}` after its name"),
            )?;
            let ty = place.ty(&held)?;
            crate::fields::named_field(&field, &ty, &format!("the state `{state}`"))?;
            fields.push((field, ty));
            if held.peek(Token![,]) {
                let _comma: Token![,] = held.parse()?;
            }
        }
        Some(fields)
    } else {
        None
    };
    let invariant = if is_word(input, "invariant") {
        let _invariant: Ident = input.parse()?;
        let place = Place::new(
            "aggregate",
            format!("in the invariant of `{state}`"),
            example,
        );
        Some(place.expr(input)?)
    } else {
        None
    };
    if is_word(input, "broken") {
        return Err(crate::fields::here(
            input,
            format!(
                "the value of `{state}` its invariant refuses is written after the word \
                 `refuses`, as in\n    {example}"
            ),
        ));
    }
    let refused = if is_word(input, "refuses") {
        let word: Ident = input.parse()?;
        if invariant.is_none() {
            return Err(syn::Error::new(
                word.span(),
                format!(
                    "`refuses` gives a value that the invariant of its state refuses, and \
                     `{state}` states no invariant: write the invariant before it, as in\n    \
                     {example}\nor delete `refuses ..`: a state without an invariant gives no \
                     value"
                ),
            ));
        }
        // The value is of this state, so only its fields are written; its name stands at the
        // word `refuses`, where a failure to refuse it is reported.
        let name = Ident::new(&state.to_string(), word.span());
        let value = match (&fields, input.peek(syn::token::Brace)) {
            (Some(_), true) => {
                let written: proc_macro2::Group = input.parse()?;
                let place = Place::new(
                    "aggregate",
                    format!("in the value of `{state}` after `refuses`"),
                    example,
                );
                let read = syn::parse::Parser::parse2(
                    |input: ParseStream<'_>| StateExpr::read_as(input, &place, false),
                    quote! { #name #written },
                )?;
                read.keeps_nothing()?;
                read
            }
            (None, false) => StateExpr {
                aggregate: None,
                name,
                fields: None,
                before: None,
            },
            (Some(_), false) => {
                return Err(syn::Error::new(
                    word.span(),
                    format!(
                        "write the fields of the value of `{state}` the invariant refuses after \
                         `refuses`, as in\n    {example}"
                    ),
                ));
            }
            (None, true) => {
                return Err(crate::fields::here(
                    input,
                    format!(
                        "`{state}` holds nothing, so the value after `refuses` is the state \
                         alone: write `refuses` and no fields"
                    ),
                ));
            }
        };
        Some(value)
    } else {
        None
    };
    let Some(formula) = invariant else {
        return Ok((fields, None));
    };
    let Some(refused) = refused else {
        return Err(syn::Error::new(
            state.span(),
            format!(
                "the state `{state}` states an invariant and gives no value it refuses: write a \
                 value of `{state}` that breaks it after the invariant, `refuses` and the value's \
                 fields, as in\n    {example}\nVerus proves that the invariant refuses it, so an \
                 invariant that refuses nothing of its state does not verify"
            ),
        ));
    };
    Ok((fields, Some(StateInvariant { formula, refused })))
}

impl State {
    /// The pattern of this state that binds its fields by name, where `body` uses them.
    fn binding(&self, aggregate: &Ident, body: &TokenStream) -> TokenStream {
        let name = &self.name;
        if name == aggregate {
            let bound = self.fields.iter().flatten().map(|(field, _)| {
                if uses(body, field) {
                    quote! { #field }
                } else {
                    quote! { #field: _ }
                }
            });
            return quote_spanned! {name.span()=> #aggregate { #(#bound),* } };
        }
        match &self.fields {
            Some(fields) => {
                let holds = state_struct(name, aggregate);
                let bound = fields.iter().map(|(field, _)| {
                    if uses(body, field) {
                        quote! { #field }
                    } else {
                        quote! { #field: _ }
                    }
                });
                quote_spanned! {name.span()=> #aggregate::#name(#holds { #(#bound),* }) }
            }
            None => quote_spanned! {name.span()=> #aggregate::#name },
        }
    }

    fn ignoring(&self, aggregate: &Ident) -> TokenStream {
        let name = &self.name;
        if name == aggregate {
            return quote_spanned! {name.span()=> #aggregate { .. } };
        }
        match &self.fields {
            Some(_) => quote_spanned! {name.span()=> #aggregate::#name(_) },
            None => quote_spanned! {name.span()=> #aggregate::#name },
        }
    }
}

fn unknown_state(state: &Ident, aggregate: &Ident) -> syn::Error {
    syn::Error::new(
        state.span(),
        format!("`{state}` is not a state of `{aggregate}`"),
    )
}

/// A row of `steps left` of several states, as an author writes one, for the messages.
const RANK_EXAMPLE: &str = "Open(order) | Held(order) => order.attempts.count() + 1,";

/// One way of `may become`: a state a row comes from, one it may become, and what the aggregate
/// keeps on the way, each state as the block reads it (`Aggregate::resolved`). The way the block
/// writes for a terminal state, to itself with every field kept, has no row.
struct Way<'a> {
    from: StatePat,
    to: StatePat,
    keeps: Option<&'a Expr>,
    written: bool,
}

/// The name a state a row goes to is bound to, if any.
fn target_bound(target: &Target) -> Option<Ident> {
    match target {
        Target::State(state) => state.bound(),
        Target::Itself { binding, .. } => binding.clone(),
    }
}

/// Each read of `name` in `tokens`: the field read (`order.attempts` reads `attempts`), or where
/// `name` is read whole. A closure whose parameters bind `name` again (`|order: Line|
/// order.quantity`), and an arm of a `match` whose pattern binds it again (`Some(order) =>
/// order.quantity`), read another value under it: the body, up to the `,` or `;` that ends it, is
/// passed over, and so is what follows a `let` that binds it again.
pub(crate) fn field_reads(tokens: &TokenStream, name: &Ident, out: &mut Vec<Result<Ident, Span>>) {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let is_bar = |tree: &TokenTree| matches!(tree, TokenTree::Punct(p) if p.as_char() == '|');
    let ends = |tree: &TokenTree| matches!(tree, TokenTree::Punct(p) if p.as_char() == ',' || p.as_char() == ';');
    let mut at = 0;
    while at < trees.len() {
        let tree = &trees[at];
        // Where an expression starts, `|` opens the parameters of a closure.
        let opens_closure = is_bar(tree)
            && (at == 0
                || matches!(&trees[at - 1], TokenTree::Punct(p) if matches!(p.as_char(), ',' | '=' | ';'))
                || matches!(&trees[at - 1], TokenTree::Ident(word) if word == "move"));
        if opens_closure {
            let Some(close) = (at + 1..trees.len()).find(|index| is_bar(&trees[*index])) else {
                at += 1;
                continue;
            };
            let binds_again = trees[at + 1..close]
                .iter()
                .any(|tree| matches!(tree, TokenTree::Ident(found) if found == name));
            if binds_again {
                at = (close + 1..trees.len())
                    .find(|index| ends(&trees[*index]))
                    .unwrap_or(trees.len());
            } else {
                at = close + 1;
            }
            continue;
        }
        // An arm of a `match`, `pattern => body`, whose pattern (before a guard) binds `name`.
        let arm_start =
            at == 0 || matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == ',');
        if arm_start {
            let arrow = (at..trees.len().saturating_sub(1))
                .take_while(|index| !ends(&trees[*index]))
                .find(|index| {
                    matches!((&trees[*index], &trees[*index + 1]),
                        (TokenTree::Punct(eq), TokenTree::Punct(gt))
                            if eq.as_char() == '=' && gt.as_char() == '>'
                                && eq.spacing() == proc_macro2::Spacing::Joint)
                });
            if let Some(arrow) = arrow {
                let pattern_end = (at..arrow)
                    .find(|index| matches!(&trees[*index], TokenTree::Ident(word) if word == "if"))
                    .unwrap_or(arrow);
                if binds(&trees[at..pattern_end], name) {
                    at = (arrow + 2..trees.len())
                        .find(|index| ends(&trees[*index]))
                        .unwrap_or(trees.len());
                    continue;
                }
            }
        }
        // `let pattern = ..`, which binds `name` again for what follows.
        if matches!(tree, TokenTree::Ident(word) if word == "let") {
            let equals = (at + 1..trees.len())
                .find(|index| matches!(&trees[*index], TokenTree::Punct(p) if p.as_char() == '='));
            if let Some(equals) = equals
                && binds(&trees[at + 1..equals], name)
            {
                // What it is bound to is read under the name before.
                let rest: TokenStream = trees[equals + 1..]
                    .iter()
                    .take_while(|tree| !ends(tree))
                    .cloned()
                    .collect();
                field_reads(&rest, name, out);
                break;
            }
        }
        let here = at;
        at += 1;
        match tree {
            TokenTree::Ident(found) if found == name => {
                // A field spelled as the name (`before.order`) is not the name.
                let after_dot = here > 0
                    && matches!(&trees[here - 1], TokenTree::Punct(p) if p.as_char() == '.');
                if after_dot {
                    continue;
                }
                match (trees.get(here + 1), trees.get(here + 2)) {
                    (Some(TokenTree::Punct(dot)), Some(TokenTree::Ident(field)))
                        if dot.as_char() == '.' =>
                    {
                        out.push(Ok(field.clone()));
                    }
                    _ => out.push(Err(found.span())),
                }
            }
            TokenTree::Group(group) => field_reads(&group.stream(), name, out),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// Whether a pattern binds `name`: it stands there, not as a field (`.name`) or a path's part.
fn binds(pattern: &[TokenTree], name: &Ident) -> bool {
    pattern.iter().enumerate().any(|(index, tree)| match tree {
        TokenTree::Ident(found) if found == name => {
            let after_dot = index > 0
                && matches!(&pattern[index - 1], TokenTree::Punct(p) if p.as_char() == '.' || p.as_char() == ':');
            let before_path = matches!(pattern.get(index + 1), Some(TokenTree::Punct(p)) if p.as_char() == '.' || p.as_char() == ':' || p.as_char() == '(');
            !after_dot && !before_path
        }
        TokenTree::Group(group) => {
            let inner: Vec<TokenTree> = group.stream().into_iter().collect();
            binds(&inner, name)
        }
        TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => false,
    })
}

impl Aggregate {
    /// Whether `state` is one of the terminal states.
    pub(crate) fn is_terminal(&self, state: &Ident) -> bool {
        self.terminal.iter().flatten().any(|t| t.name == *state)
    }

    /// The state as `terminal` names it, where a row the block writes for it is reported.
    fn terminal_named(&self, state: &Ident) -> Span {
        self.terminal
            .iter()
            .flatten()
            .find(|t| t.name == *state)
            .map_or(state.span(), |t| t.name.span())
    }

    /// A state as a row of `terminal`, `steps left` or `may become` names it, as the block reads it:
    /// a state the aggregate has, and a name bound only to a state that holds something.
    fn resolved(&self, written: &StatePat) -> syn::Result<StatePat> {
        let Some(state) = self.states.iter().find(|p| p.name == written.name) else {
            return Err(unknown_state(&written.name, &self.name));
        };
        let name = &written.name;
        match &written.binding {
            Some(bound) if state.fields.is_none() && !written.is_the_aggregate(&self.name) => {
                Err(syn::Error::new(
                    bound.span(),
                    format!("`{name}` holds nothing, so a row binds nothing of it: write `{name}`"),
                ))
            }
            Some(_) | None => Ok(written.clone()),
        }
    }

    /// Refuses a row that reads, through the name `bound` it binds, a field its state does not
    /// hold; and a row of several states that reads, through that name, what not each of them
    /// holds with one type, or reads the name whole: the row is written once for each state, and
    /// each state holds a value of a type of its own. A state the aggregate does not have, or one
    /// that holds nothing, is left to `resolved`.
    fn read_in_each(
        &self,
        states: &[StatePat],
        bound: &Ident,
        body: &TokenStream,
    ) -> syn::Result<()> {
        let mut reads = Vec::new();
        field_reads(body, bound, &mut reads);
        if let [one] = states {
            let Some(fields) = self
                .states
                .iter()
                .find(|p| p.name == one.name)
                .and_then(|p| p.fields.as_ref())
            else {
                return Ok(());
            };
            for field in reads.into_iter().flatten() {
                if !fields.iter().any(|(f, _)| *f == field) {
                    let held: Vec<String> = fields.iter().map(|(f, _)| format!("`{f}`")).collect();
                    return Err(syn::Error::new(
                        field.span(),
                        format!(
                            "this row reads `{bound}.{field}`, and `{}` of `{}` holds no `{field}`: \
                             it holds {}",
                            one.name,
                            self.name,
                            held.join(", ")
                        ),
                    ));
                }
            }
            return Ok(());
        }
        for read in reads {
            let field = match read {
                Ok(field) => field,
                Err(at) => {
                    return Err(syn::Error::new(
                        at,
                        format!(
                            "a row of several states reads `{bound}` by its fields, as \
                             `{bound}.applicant`: each state holds a value of a type of its own, \
                             so the row reads only fields that each of them holds, as in\n    \
                             {SEVERAL_EXAMPLE}"
                        ),
                    ));
                }
            };
            let mut first: Option<(&Ident, String)> = None;
            for written in states {
                let held = self
                    .states
                    .iter()
                    .find(|p| p.name == written.name)
                    .and_then(|p| p.fields.as_ref())
                    .and_then(|fields| fields.iter().find(|(f, _)| *f == field))
                    .map(|(_, ty)| quote! { #ty }.to_string());
                let Some(ty) = held else {
                    return Err(syn::Error::new(
                        field.span(),
                        format!(
                            "this row reads `{bound}.{field}`, and `{}` holds no `{field}`: a row \
                             of several states reads only fields that each of them holds; give \
                             `{}` a row of its own",
                            written.name, written.name
                        ),
                    ));
                };
                match &first {
                    Some((state, held)) if *held != ty => {
                        return Err(syn::Error::new(
                            field.span(),
                            format!(
                                "this row reads `{bound}.{field}`, which `{state}` holds as \
                                 `{held}` and `{}` as `{ty}`: a row of several states reads only \
                                 fields that each of them holds with one type; give `{}` a row \
                                 of its own",
                                written.name, written.name
                            ),
                        ));
                    }
                    Some(_) => {}
                    None => first = Some((&written.name, ty)),
                }
            }
        }
        Ok(())
    }
}

/// Each state's arm, in the order of the states, from arms written in any order; every state that
/// is not terminal has exactly one.
fn each_state<'a, T>(
    aggregate: &Aggregate,
    arms: &'a [(StatePat, T)],
    what: &str,
) -> syn::Result<Vec<&'a (StatePat, T)>> {
    for (state, _) in arms {
        if !aggregate.states.iter().any(|p| p.name == state.name) {
            return Err(unknown_state(&state.name, &aggregate.name));
        }
    }
    aggregate
        .states
        .iter()
        .filter(|state| !aggregate.is_terminal(&state.name))
        .map(|state| {
            let found: Vec<&(StatePat, T)> =
                arms.iter().filter(|(p, _)| p.name == state.name).collect();
            match found.as_slice() {
                [one] => Ok(*one),
                [] => Err(syn::Error::new(
                    aggregate.steps_word.span(),
                    format!(
                        "`{what}` of `{}` says nothing of the state `{}`: every state that is not \
                         terminal is named, as in `{} => ..`",
                        aggregate.name, state.name, state.name
                    ),
                )),
                [_, second, ..] => Err(syn::Error::new(
                    second.0.name.span(),
                    format!(
                        "`{what}` names the state `{}` twice: each state stands in one row; \
                         delete it from this one",
                        state.name
                    ),
                )),
            }
        })
        .collect()
}

/// What the aggregate names: its states, the state `initial` builds, and its terminal states.
pub fn shape(aggregate: &Aggregate) -> crate::AggregateShape {
    crate::AggregateShape {
        name: aggregate.name.clone(),
        states: aggregate.states.iter().map(|p| p.name.clone()).collect(),
        initial: aggregate.initial.name.clone(),
        terminal: aggregate
            .terminal
            .iter()
            .flatten()
            .map(|p| p.name.clone())
            .collect(),
    }
}

impl Aggregate {
    /// Refuses an aggregate or a state without a doc comment: the document names each.
    pub fn documented(&self) -> syn::Result<()> {
        documented(
            &self.docs,
            &self.name,
            "aggregate",
            "the aggregate",
            "/// An order. It is paid within three attempts, or closed.\n    Order { .. }",
        )?;
        if self.one_state {
            return Ok(());
        }
        for state in &self.states {
            documented(
                &state.docs,
                &state.name,
                "aggregate",
                "the state",
                "/// Waits for the member to accept the price until its due day.\n    Quoted { member: MemberId, price: Money, due: Day } invariant price <= Money::LIMIT refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },",
            )?;
        }
        Ok(())
    }
}

/// What the invariants of the states become: the enum that names them, the type of an invariant,
/// and the bodies of the functions and proofs of the frame's `Aggregate` that speak of them.
struct InvariantsOf {
    declared: TokenStream,
    of_type: TokenStream,
    of_state: TokenStream,
    keeps: TokenStream,
    refused: TokenStream,
    consistent_proof: TokenStream,
    refused_proof: TokenStream,
}

/// Whether a state of the aggregate states an invariant, so that the block writes the enum of
/// them (`OrderInvariant`) rather than naming the frame's `NoInvariant`.
pub(crate) fn states_with_invariants(aggregate: &Aggregate) -> bool {
    aggregate
        .states
        .iter()
        .any(|state| state.invariant.is_some())
}

pub fn expand(aggregate: Aggregate) -> syn::Result<TokenStream> {
    aggregate.documented()?;
    let name = &aggregate.name;
    // The state `initial` builds is one of the aggregate's, written with each field it holds.
    if let Some((at, message)) =
        crate::across::value_refused(&aggregate, &aggregate.initial, "`initial`")
    {
        return Err(syn::Error::new(at, message));
    }
    // Each name once: the commands of `handles`, the states, the fields of each state, and
    // the states of `terminal`.
    once(&aggregate.commands, &format!("`handles` of `{name}`"))?;
    once(
        aggregate.states.iter().map(|p| &p.name),
        &format!("the states of `{name}`"),
    )?;
    for state in &aggregate.states {
        once(
            state.fields.iter().flatten().map(|(f, _)| f),
            &format!("the fields of `{}`", state.name),
        )?;
    }
    once(
        aggregate.terminal.iter().flatten().map(|p| &p.name),
        &format!("`terminal` of `{name}`"),
    )?;
    let event = crate::names::event_of(name);

    let structs = aggregate
        .states
        .iter()
        .filter(|_| !aggregate.one_state)
        .filter_map(|state| {
            let fields = state.fields.as_ref()?;
            let holds = state_struct(&state.name, name);
            let docs = &state.docs;
            let fields = fields.iter().map(|(field, ty)| quote! { pub #field: #ty });
            Some(quote_spanned! {state.name.span()=>
                #(#docs)*
                #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
                pub struct #holds { #(#fields),* }
            })
        });
    let variants = aggregate.states.iter().map(|state| {
        let docs = &state.docs;
        let variant = &state.name;
        match &state.fields {
            Some(_) => {
                let holds = state_struct(variant, name);
                quote! { #(#docs)* #variant(#holds) }
            }
            None => quote! { #(#docs)* #variant },
        }
    });
    let docs = &aggregate.docs;
    let container = if aggregate.one_state {
        let fields = aggregate.states[0]
            .fields
            .iter()
            .flatten()
            .map(|(field, ty)| quote! { pub #field: #ty });
        quote! {
            #(#docs)*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub struct #name { #(#fields),* }
        }
    } else {
        quote! {
            #(#docs)*
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #name { #(#variants),* }
        }
    };
    let commands = &aggregate.commands;
    let events: Vec<Ident> = commands.iter().map(crate::names::event_of).collect();

    let consistent = aggregate.states.iter().map(|state| {
        let invariant = match &state.invariant {
            Some(invariant) => {
                let invariant = &invariant.formula;
                formula(&quote! { #invariant })
            }
            None => quote! { true },
        };
        let pattern = state.binding(name, &invariant);
        quote! { #pattern => #invariant }
    });

    // What no event changes: from each state, the states an aggregate may become. Each row holds
    // for each state on its left and each state it may become, and is written out as one way for
    // each pair, as if the author had written one row for each.
    let mut ways: Vec<Way> = Vec::new();
    for arm in &aggregate.transitions {
        // A terminal state has no row: the block writes its own.
        if let Some(ended) = arm.from.iter().find(|p| aggregate.is_terminal(&p.name)) {
            return Err(syn::Error::new(
                ended.name.span(),
                format!(
                    "`{}` is `terminal`, so it may become only itself, with every field kept, and \
                     the block writes that row: delete `{}` from this row",
                    ended.name, ended.name
                ),
            ));
        }
        let before = shared_binding(&arm.from, SEVERAL_EXAMPLE)?;
        // A name is bound only to be read, in what the row says the aggregate keeps.
        let kept = arm
            .keeps
            .as_ref()
            .map(|keeps| quote! { #keeps })
            .unwrap_or_default();
        read_or_unbound(&arm.from, &kept)?;
        for to in &arm.to {
            match to {
                Target::State(state) => read_or_unbound(std::slice::from_ref(state), &kept)?,
                Target::Itself { word, binding } => read_or_unbound(
                    &[StatePat {
                        name: word.clone(),
                        binding: binding.clone(),
                    }],
                    &kept,
                )?,
            }
        }
        for to in &arm.to {
            // Staying is `itself`: a state of the left named on the right is refused.
            if let Target::State(state) = to
                && arm.from.iter().any(|p| p.name == state.name)
            {
                let stays = match &state.binding {
                    Some(bound) => format!("itself({bound})"),
                    None => "itself".to_string(),
                };
                let others: Vec<String> = arm
                    .from
                    .iter()
                    .filter(|p| p.name != state.name)
                    .map(|p| p.name.to_string())
                    .collect();
                let split = if others.is_empty() {
                    String::new()
                } else {
                    format!(
                        "; and where `{}` may become `{}`, write that in a row of its own, `{} => \
                         {},`",
                        others.join(" | "),
                        state.name,
                        others.join(" | "),
                        state.name
                    )
                };
                return Err(syn::Error::new(
                    state.name.span(),
                    format!(
                        "`{}` stands on the left of this row, and staying as it is is written \
                         `itself` on the right: write `{stays}`, as in `{} => {stays}`, \
                         `Till(before) => itself(after): ..`{split}",
                        state.name, state.name
                    ),
                ));
            }
        }
        if arm.keeps.is_some() && arm.to.len() > 1 {
            let at = match &arm.to[1] {
                Target::State(state) => state.name.span(),
                Target::Itself { word, .. } => word.span(),
            };
            return Err(syn::Error::new(
                at,
                "what an aggregate keeps is said of one state it goes to: write one arm for each",
            ));
        }
        // A row binds the state it comes from and the one it goes to: two names.
        let seen: Vec<Ident> = before.iter().cloned().collect();
        for to in &arm.to {
            if let Some(bound) = target_bound(to) {
                crate::fields::not_hiding(&seen, &bound)?;
            }
        }
        if let Some(keeps) = &arm.keeps {
            let keeps = quote! { #keeps };
            if let Some(before) = &before {
                aggregate.read_in_each(&arm.from, before, &keeps)?;
            }
            if let Some(after @ Target::Itself { .. }) = arm.to.first()
                && let Some(after) = target_bound(after)
            {
                aggregate.read_in_each(&arm.from, &after, &keeps)?;
            }
            if let Some(Target::State(to)) = arm.to.first()
                && let Some(after) = to.bound()
            {
                aggregate.read_in_each(std::slice::from_ref(to), &after, &keeps)?;
            }
        }
        for from in &arm.from {
            let resolved = aggregate.resolved(from)?;
            for to in &arm.to {
                let to = match to {
                    Target::State(state) => aggregate.resolved(state)?,
                    Target::Itself { word, binding } => aggregate.resolved(&StatePat {
                        name: Ident::new(&from.name.to_string(), word.span()),
                        binding: binding.clone(),
                    })?,
                };
                ways.push(Way {
                    from: resolved.clone(),
                    to,
                    keeps: arm.keeps.as_ref(),
                    written: true,
                });
            }
        }
    }
    // Each terminal state may become only itself, with every field kept: the row the block
    // writes, at the state as `terminal` names it.
    for state in aggregate
        .states
        .iter()
        .filter(|p| aggregate.is_terminal(&p.name))
    {
        let named = Ident::new(
            &state.name.to_string(),
            aggregate.terminal_named(&state.name),
        );
        let pattern = aggregate.resolved(&StatePat {
            name: named,
            binding: None,
        })?;
        ways.push(Way {
            from: pattern.clone(),
            to: pattern,
            keeps: None,
            written: false,
        });
    }
    let mut transition_arms = Vec::new();
    let mut transitive_arms = Vec::new();
    let mut reflexive_arms = Vec::new();
    // The state an aggregate goes to is the block's own name, which a row's text does not read:
    // a row reads the names it binds (`Open(before) => itself(after)`), and a binding of the
    // author's spelled the same does not take its place.
    let after_aggregate = crate::fields::own("after_aggregate");
    for from in &aggregate.states {
        let arms: Vec<&Way> = ways.iter().filter(|w| w.from.name == from.name).collect();
        if arms.is_empty() {
            return Err(syn::Error::new(
                aggregate.may_become_word.span(),
                format!(
                    "`may become` of `{name}` says nothing of the state `{}`: write what an \
                     aggregate in it may become, as in `{} => itself,`, or name `{}` in \
                     `terminal`, where it may become only itself",
                    from.name, from.name, from.name
                ),
            ));
        }
        let bound: Vec<Ident> = arms.iter().filter_map(|w| w.from.bound()).collect();
        if let Some(other) = bound.iter().find(|b| **b != bound[0]) {
            return Err(syn::Error::new(
                other.span(),
                format!(
                    "the state `{}` is bound to one name in `may become`",
                    from.name
                ),
            ));
        }
        let ignoring = from.ignoring(name);
        if arms.iter().all(|w| !w.written) {
            // A terminal state: it may become only itself, with every field kept.
            transition_arms.push(quote! {
                #ignoring => *#after_aggregate == *self
            });
        }
        let mut inner = Vec::new();
        for to in &aggregate.states {
            let going: Vec<&&Way> = arms.iter().filter(|w| w.to.name == to.name).collect();
            match going.as_slice() {
                [] => {
                    let pattern = to.ignoring(name);
                    inner.push(quote! { #pattern => false });
                }
                [way] => {
                    let keeps = match way.keeps {
                        Some(keeps) => formula(&quote! { #keeps }),
                        None => quote! { true },
                    };
                    let pattern = way.to.pattern_for(name, &keeps);
                    inner.push(quote! { #pattern => #keeps });
                }
                [_, second, ..] => {
                    return Err(syn::Error::new(
                        second.to.name.span(),
                        format!(
                            "`may become` names the way from `{}` to `{}` twice: each way stands \
                             in one row; delete it from this one",
                            from.name, to.name
                        ),
                    ));
                }
            }
        }
        let body: TokenStream = inner.iter().cloned().collect();
        let written = arms.iter().any(|w| w.written);
        let from_pattern = match bound.first() {
            // The state bound to the one name its arms use: `Order::Open(order)`, or
            // `till @ Till { .. }` for an aggregate of one state.
            Some(bound) if uses(&body, bound) => StatePat {
                name: from.name.clone(),
                binding: Some(bound.clone()),
            }
            .pattern(name),
            Some(_) | None => from.ignoring(name),
        };
        if written {
            transition_arms.push(quote! {
                #from_pattern => match *#after_aggregate { #(#inner,)* }
            });
        }
        // That `may become` is transitive from this state, asserted at its first row, at the
        // state as that row names it (a terminal state as `terminal` names it), so that a row that
        // breaks it is reported there. A way on from a state this one leads to that this one does
        // not lead to is read here: where neither way has a condition, nothing can hold it and the
        // block refuses it; otherwise the message names it.
        let row = arms[0].from.name.span();
        let state = &from.name;
        let leads_to =
            |at: &Ident, to: &Ident| ways.iter().any(|w| w.from.name == *at && w.to.name == *to);
        let mut missed: Vec<(&Ident, &Ident, bool)> = Vec::new();
        for first in &arms {
            for second in ways.iter().filter(|w| w.from.name == first.to.name) {
                let to = &second.to.name;
                if !leads_to(state, to) && !missed.iter().any(|(_, t, _)| *t == to) {
                    let unconditioned = first.keeps.is_none() && second.keeps.is_none();
                    missed.push((&first.to.name, to, unconditioned));
                }
            }
        }
        let add = |middle: &Ident, to: &Ident| format!("`{state} => {middle} | {to},`");
        if let Some((middle, to, _)) = missed.iter().find(|(_, _, unconditioned)| *unconditioned) {
            return Err(syn::Error::new(
                row,
                format!(
                    "`may become` is not transitive from `{state}`: `{state}` leads to \
                     `{middle}`, and `{middle}` on to `{to}`, but `{state}` does not lead to \
                     `{to}`, so the rule could be stepped around in two moves; add `{to}` to a \
                     row of `{state}`, as in {}",
                    add(middle, to)
                ),
            ));
        }
        let naming = match missed.as_slice() {
            [] => String::new(),
            [(middle, to, _), ..] => format!(
                " (here, perhaps: `{state}` leads to `{middle}`, and `{middle}` on to `{to}`, \
                 which no row of `{state}` names: {})",
                add(middle, to)
            ),
        };
        let transitive = crate::told::assert(
            row,
            &format!(
                "`may become` is not transitive from `{state}`: a way from `{state}` followed by a \
                 way on from the state it leads to must itself be a way from `{state}`; name that \
                 state in a row of `{state}`, with a condition that holds of the two ways together \
                 (`Open(before) => itself(after): after.attempts <= before.attempts`){naming}"
            ),
            &quote_spanned! {row=> <#name as ::trustbelt_domain::aggregate::Aggregate>::transition(&self, &last) },
        );
        transitive_arms.push(quote_spanned! {row=>
            #ignoring => {
                #transitive
            }
        });
        // That this state leads to itself, asserted at the way that leads there, or at the
        // state's first row where none does, so that a way whose condition a value and the same
        // value do not meet is reported there.
        let stays = arms
            .iter()
            .find(|w| w.to.name == from.name)
            .map_or(row, |w| w.to.name.span());
        let reflexive = crate::told::assert(
            stays,
            &format!(
                "`may become` does not let `{state}` stay as it is: a command that decides nothing \
                 leaves the aggregate as it was, so every state may become itself; write the way \
                 from `{state}` to itself with a condition that holds of a value and the same value \
                 (`Open(before) => itself(after): after.attempts <= before.attempts`), or \
                 `{state} => itself`"
            ),
            &quote_spanned! {stays=> <#name as ::trustbelt_domain::aggregate::Aggregate>::transition(&self, &self) },
        );
        reflexive_arms.push(quote_spanned! {stays=>
            #ignoring => {
                #reflexive
            }
        });
    }

    let initial = aggregate.initial.value(name, Mode::Formula);
    let new = aggregate.initial.value(name, Mode::Code);
    // That the value `initial` writes keeps the invariant of its state, asserted at that state as
    // `initial` names it.
    let initial_state = &aggregate.initial.name;
    let initial_proof = crate::told::assert(
        initial_state.span(),
        &format!(
            "the value `initial` writes breaks the invariant of `{initial_state}`: the aggregate \
             before its first event is a value of its state like any other, and keeps that state's \
             invariant; write a value of `{initial_state}` that keeps it"
        ),
        &quote_spanned! {initial_state.span()=>
            <#name as ::trustbelt_domain::aggregate::Aggregate>::consistent(
                &<#name as ::trustbelt_domain::aggregate::Aggregate>::initial()
            )
        },
    );
    // The invariants of the states, each with the value it refuses: an enum with a variant for
    // each state that states one, or the frame's `NoInvariant` where none does.
    let guarded: Vec<(&State, &StateInvariant)> = aggregate
        .states
        .iter()
        .filter_map(|state| Some((state, state.invariant.as_ref()?)))
        .collect();
    let invariant_type = crate::names::invariant_of(name);
    let the_invariant = crate::fields::own("invariant");
    let invariants = if !states_with_invariants(&aggregate) {
        let no_invariant = quote! { ::trustbelt_domain::aggregate::NoInvariant };
        InvariantsOf {
            declared: quote! {},
            of_type: no_invariant,
            of_state: quote! { false },
            keeps: quote! { true },
            refused: quote! { None },
            consistent_proof: quote! {},
            refused_proof: quote! {},
        }
    } else {
        let doc = format!(
            " The invariants of the states of `{name}`: one for each state that states one, of \
             the state's name."
        );
        let variants = guarded.iter().map(|(state, _)| {
            let variant = &state.name;
            let doc = format!(" The invariant of `{variant}`.");
            quote_spanned! {variant.span()=> #[doc = #doc] #variant }
        });
        let of_state = guarded.iter().map(|(state, _)| {
            let variant = &state.name;
            let is = if aggregate.one_state {
                quote! { true }
            } else {
                quote! { (*self is #variant) }
            };
            quote_spanned! {variant.span()=> #invariant_type::#variant => #is }
        });
        let keeps = guarded.iter().map(|(state, invariant)| {
            let variant = &state.name;
            let arms = aggregate.states.iter().map(|other| {
                if other.name == state.name {
                    let invariant = &invariant.formula;
                    let invariant = formula(&quote! { #invariant });
                    let pattern = other.binding(name, &invariant);
                    quote! { #pattern => #invariant }
                } else {
                    let pattern = other.ignoring(name);
                    quote! { #pattern => true }
                }
            });
            quote_spanned! {variant.span()=> #invariant_type::#variant => match *self { #(#arms,)* } }
        });
        let refused = guarded.iter().map(|(state, invariant)| {
            let variant = &state.name;
            let value = invariant.refused.value(name, Mode::Formula);
            quote_spanned! {variant.span()=> #invariant_type::#variant => Some(#value) }
        });
        let instances = guarded.iter().map(|(state, _)| {
            let variant = &state.name;
            quote! { assert(<#name as ::trustbelt_domain::aggregate::Aggregate>::keeps(&self, #invariant_type::#variant)); }
        });
        // That each value refused breaks its invariant, asserted at the word `refuses` of its
        // state, so that a value its invariant keeps is reported there.
        let refusals = guarded.iter().map(|(state, invariant)| {
            let variant = &state.name;
            let at = invariant.refused.name.span();
            let refused = crate::told::assert(
                at,
                &format!(
                    "the value `refuses` writes for `{variant}` keeps the invariant of `{variant}`: \
                     write a value of `{variant}` that the invariant refuses; an invariant no value \
                     breaks says nothing, and is deleted with its `refuses`"
                ),
                &quote_spanned! {at=>
                    !<#name as ::trustbelt_domain::aggregate::Aggregate>::keeps(
                        &<#name as ::trustbelt_domain::aggregate::Aggregate>::refused_example(#the_invariant)->Some_0,
                        #the_invariant,
                    )
                },
            );
            quote_spanned! {at=>
                #invariant_type::#variant => {
                    #refused
                }
            }
        });
        InvariantsOf {
            declared: quote! {
                #[doc = #doc]
                pub enum #invariant_type { #(#variants),* }
            },
            of_type: quote! { #invariant_type },
            of_state: quote! { match #the_invariant { #(#of_state,)* } },
            keeps: quote! { match #the_invariant { #(#keeps,)* } },
            refused: quote! { match #the_invariant { #(#refused,)* } },
            consistent_proof: quote! {
                if forall|#the_invariant: #invariant_type| #[trigger] <#name as ::trustbelt_domain::aggregate::Aggregate>::keeps(&self, #the_invariant) {
                    #(#instances)*
                }
            },
            refused_proof: quote! { match #the_invariant { #(#refusals)* } },
        }
    };
    let InvariantsOf {
        declared,
        of_type,
        of_state,
        keeps,
        refused,
        consistent_proof,
        refused_proof,
    } = invariants;
    let apart = crate::formula::texts_told_apart(aggregate.writes_text);
    let evolved = commands.iter().map(|command| {
        quote_spanned! {command.span()=> #event::#command(event) => event.applied(self) }
    });
    let evolve = commands.iter().map(|command| {
        quote_spanned! {command.span()=> #event::#command(event) => event.apply(self) }
    });
    // That each event of a command goes along a way of `may become`, asserted at the command as
    // `handles` names it: the arrows are the command's, and this block does not see them.
    let along_a_way = commands.iter().zip(&aggregate.handles_proofs).map(|(command, proved)| {
        let span = command.span();
        let suggested = format!(
            "lemma_{}_goes_along_a_way",
            crate::fields::snake_case(command)
        );
        let goes = crate::told::assert(
            span,
            &format!(
                "an event of `{command}` takes `{name}` along no way of `may become`: each arrow \
                 of the events of `{command}`, from every value of the state it starts from and \
                 not only from one that keeps the state's invariant, is a way of `may become` \
                 whose condition holds, and an event leaves a state it has no arrow from as it \
                 was, which is the way from that state to itself; widen the condition of that \
                 way, or write the arrow so that it meets it. Where every arrow meets it, Verus \
                 needs an argument it does not find alone (a product of two numbers, a helper \
                 that calls itself): write a lemma by hand that gives it, `proof fn \
                 {suggested}(before: {name}, after: {name})`, and name it after the command in \
                 `handles`: `{command}, proved by {suggested},`"
            ),
            &quote_spanned! {span=>
                <#name as ::trustbelt_domain::aggregate::Aggregate>::transition(
                    &self,
                    &<#name as ::trustbelt_domain::aggregate::Aggregate>::evolved(self, event),
                )
            },
        );
        // The lemma by hand, where the command names one: called with the aggregate before the
        // event and after it, before the assertion it helps.
        let argued = proved.as_ref().map(|lemma| {
            quote_spanned! {lemma.span()=>
                #lemma(self, <#name as ::trustbelt_domain::aggregate::Aggregate>::evolved(self, event));
            }
        });
        quote_spanned! {span=> #event::#command(_) => { #argued #goes } }
    });
    let event_variants = commands.iter().zip(events.iter()).map(|(command, event)| {
        let doc = format!(" An event of `{command}`.");
        quote_spanned! {command.span()=> #[doc = #doc] #command(#event) }
    });
    let event_doc =
        format!(" What can happen to `{name}`: the event of each command that changes it.");

    let process = match (&aggregate.terminal, &aggregate.steps_left) {
        (Some(terminal), Some(steps_left)) => {
            for state in terminal {
                aggregate.resolved(state)?;
            }
            // Each row of `steps left` once for each state it names; a terminal state has no row.
            let mut rows: Vec<(StatePat, Expr)> = Vec::new();
            for (states, value) in steps_left {
                if let Some(ended) = states.iter().find(|p| aggregate.is_terminal(&p.name)) {
                    return Err(syn::Error::new(
                        ended.name.span(),
                        format!(
                            "`{}` is `terminal`, where no step is left, and the block writes 0 \
                             for it: delete `{}` from `steps left`, which names the states that \
                             are not terminal",
                            ended.name, ended.name
                        ),
                    ));
                }
                let shared = shared_binding(states, RANK_EXAMPLE)?;
                read_or_unbound(states, &quote! { #value })?;
                if let Some(bound) = shared {
                    aggregate.read_in_each(states, &bound, &quote! { #value })?;
                }
                for state in states {
                    rows.push((aggregate.resolved(state)?, value.clone()));
                }
            }
            // The lemma by hand of the row that names each state, where the row names one.
            let mut argued_at: Vec<(Ident, Ident)> = Vec::new();
            for ((states, _), proved) in steps_left.iter().zip(&aggregate.steps_proofs) {
                if let Some(lemma) = proved {
                    for state in states {
                        argued_at.push((state.name.clone(), lemma.clone()));
                    }
                }
            }
            let written = each_state(&aggregate, &rows, "steps left")?;
            // Each state, in their order: its pattern, where its obligations are reported (its row
            // of `steps left`, at the state as the row names it, or a terminal state as `terminal`
            // names it), its name, and its steps left as a formula.
            let mut each: Vec<(TokenStream, Span, Ident, TokenStream, bool)> = Vec::new();
            for state in &aggregate.states {
                if aggregate.is_terminal(&state.name) {
                    let at = aggregate.terminal_named(&state.name);
                    each.push((
                        state.ignoring(name),
                        at,
                        state.name.clone(),
                        quote_spanned! {at=> 0 },
                        true,
                    ));
                } else if let Some((row, value)) =
                    written.iter().find(|(p, _)| p.name == state.name)
                {
                    let value = formula(&quote! { #value });
                    each.push((
                        row.pattern_for(name, &value),
                        row.name.span(),
                        state.name.clone(),
                        value,
                        false,
                    ));
                }
            }
            let rank_arms = each
                .iter()
                .map(|(pattern, _, _, value, _)| quote! { #pattern => #value });
            let terminal_arms = aggregate.states.iter().map(|state| {
                let pattern = state.ignoring(name);
                let is_terminal = aggregate.is_terminal(&state.name);
                quote! { #pattern => #is_terminal }
            });
            // That no step is left exactly at the terminal states, asserted at each state's row of
            // `steps left`, at the state as that row names it.
            let ends = each.iter().map(|(_, row, state, _, ended)| {
                let pattern = aggregate
                    .states
                    .iter()
                    .find(|p| p.name == *state)
                    .map(|p| p.ignoring(name));
                let message = if *ended {
                    format!(
                        "`{state}` is `terminal`, where the block writes 0 steps left: a process \
                         is in a terminal state exactly where no step is left"
                    )
                } else {
                    format!(
                        "the steps left in `{state}` here can be 0, and `{state}` is not \
                         `terminal`: a process is in a terminal state exactly where no step is \
                         left, so a state it goes on from has more than 0, for every value that \
                         keeps the state's invariant; write a number above 0 for `{state}` here, \
                         or name it in `terminal`"
                    )
                };
                let ends = crate::told::assert(
                    *row,
                    &message,
                    &quote_spanned! {*row=>
                        (<#name as ::trustbelt_domain::process::Process>::rank(&self) == 0)
                            == <#name as ::trustbelt_domain::process::Process>::terminal(&self)
                    },
                );
                quote_spanned! {*row=>
                    #pattern => {
                        #ends
                    }
                }
            });
            let steps = commands
                .iter()
                .zip(events.iter())
                .map(|(command, event)| {
                    let falling = each.iter().map(|(_, row, state, _, ended)| {
                        let pattern = aggregate
                            .states
                            .iter()
                            .find(|p| p.name == *state)
                            .map(|p| p.ignoring(name));
                        let message = if *ended {
                            format!(
                                "`{command}` decides an event in `{state}`, which is `terminal`: a \
                                 process ends in a terminal state, and no command decides an \
                                 event there; decide `nothing` in `{state}`, or leave it out of \
                                 `terminal`"
                            )
                        } else {
                            let suggested = format!(
                                "lemma_{}_has_fewer_steps_left",
                                crate::fields::snake_case(state)
                            );
                            format!(
                                "an event of `{command}` from `{state}` does not lower `steps \
                                 left`: each event leaves `{name}` with fewer steps left, so that \
                                 the process ends; lower the steps left of the state the event \
                                 leads to, or raise those of `{state}` here. Where every event \
                                 `decide` gives lowers them, Verus needs an argument it does not \
                                 find alone (a product of two numbers, a helper that calls \
                                 itself): write a lemma by hand that gives it, `proof fn \
                                 {suggested}(before: {name}, after: {name})`, and name it after \
                                 the row of `{state}`: `{state} => .., proved by {suggested},`"
                            )
                        };
                        let argued = argued_at.iter().find(|(s, _)| s == state).map(|(_, lemma)| {
                            quote_spanned! {lemma.span()=>
                                #lemma(
                                    aggregate,
                                    <#name as ::trustbelt_domain::aggregate::Aggregate>::evolved(
                                        aggregate,
                                        <#command as ::trustbelt_domain::decider::Decider>::aggregate_event(event),
                                    ),
                                );
                            }
                        });
                        let falls = crate::told::assert(
                            *row,
                            &message,
                            &quote_spanned! {*row=>
                                <#name as ::trustbelt_domain::process::Process>::rank(
                                    &<#name as ::trustbelt_domain::aggregate::Aggregate>::evolved(
                                        aggregate,
                                        <#command as ::trustbelt_domain::decider::Decider>::aggregate_event(event),
                                    ),
                                ) < <#name as ::trustbelt_domain::process::Process>::rank(&aggregate)
                            },
                        );
                        quote_spanned! {*row=>
                            #pattern => {
                                #argued
                                #falls
                            }
                        }
                    });
                    quote_spanned! {command.span()=>
                        impl ::trustbelt_domain::process::Step for #command {
                            proof fn advances(aggregate: #name, command: #command, event: #event) {
                                match aggregate { #(#falling)* }
                            }
                        }
                    }
                });
            quote! {
                impl ::trustbelt_domain::process::Process for #name {
                    open spec fn rank(&self) -> ::vstd::prelude::nat {
                        match *self { #(#rank_arms,)* }
                    }

                    open spec fn terminal(&self) -> bool {
                        match *self { #(#terminal_arms,)* }
                    }

                    proof fn terminal_exactly_at_rank_zero(self) {
                        match self { #(#ends)* }
                    }
                }

                #(#steps)*
            }
        }
        // No process: `terminal: none`, which the parser reads without `steps left`.
        (None, _) | (Some(_), None) => quote! {},
    };

    let traits = crate::names::spec_traits();
    let written = quote! {
            #(#structs)*

            #container

            #[doc = #event_doc]
            #[derive(Clone, Copy, Debug, PartialEq, Eq, ::vstd::prelude::StructuralEq)]
            pub enum #event { #(#event_variants),* }

            #declared

            impl ::trustbelt_domain::aggregate::Aggregate for #name {
                type Event = #event;

                type Invariant = #of_type;

                open spec fn initial() -> Self {
                    #initial
                }

                open spec fn consistent(&self) -> bool {
                    match *self { #(#consistent,)* }
                }

                open spec fn of_state(&self, #the_invariant: #of_type) -> bool {
                    #of_state
                }

                open spec fn keeps(&self, #the_invariant: #of_type) -> bool {
                    #keeps
                }

                open spec fn transition(&self, #after_aggregate: &Self) -> bool {
                    match *self { #(#transition_arms,)* }
                }

                open spec fn evolved(self, event: #event) -> Self {
                    match event { #(#evolved,)* }
                }

                open spec fn refused_example(#the_invariant: #of_type) -> Option<Self> {
                    #refused
                }

                fn new() -> (aggregate: Self) {
                    #new
                }

                fn evolve(self, event: &#event) -> (after: Self) {
                    match *event { #(#evolve,)* }
                }

                proof fn initial_is_consistent() {
                    #initial_proof
                }

                proof fn evolved_is_a_transition(self, event: #event) {
                    match event { #(#along_a_way)* }
                }

                proof fn transition_is_reflexive(self) {
                    match self { #(#reflexive_arms)* }
                }

                proof fn transition_is_transitive(self, middle: Self, last: Self) {
                    match self { #(#transitive_arms)* }
                }

                proof fn consistent_is_every_invariant_kept(self) {
                    #consistent_proof
                }

                proof fn refused_example_is_refused(#the_invariant: #of_type) {
                    #apart
                    #refused_proof
                }
            }

            #process
    };
    // The types stand where the block does; the frame's traits, with what Verus proves of the
    // aggregate, in a module of the block's own, so that a proof by hand beside the block is
    // proved apart from them.
    // Everything in a module of the block's own, each name given back where the block stands:
    // so that a proof by hand beside the block is proved apart from what Verus proves of it, and
    // from the functions the compiler derives for its types (`crate::apart`).
    let apart = crate::apart::whole(
        &crate::apart::named(name, "aggregate"),
        &format!(
            "What `aggregate!` writes for `{name}`: its states, its event and invariants, the frame's `Aggregate`, and `Process` and `Step` where it is a process."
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
