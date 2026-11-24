//! States, as the author writes them: a pattern (`Open(order)`, `Paid`) and a value
//! (`Open { attempts: Attempts::THREE }`, `Paid`).
//!
//! An aggregate is an enum of its states. A state that holds something is a variant holding one
//! struct, named for the state and the aggregate (`Open` of `Order` holds an `OpenOrder`); a state
//! that holds nothing is a unit variant. The author writes neither the enum's name nor the struct:
//! a block that names its aggregate writes them.
//!
//! An aggregate of one state (`aggregate! { Till of one state { .. } handles: Open, Settle, .. }`) is a
//! struct, and its one state is written with the aggregate's own name: `Till(till)` binds the whole
//! aggregate (`till @ Till { .. }` in what the block becomes), `Till { takings: Money::ZERO }` is a
//! value of it.

use proc_macro2::TokenStream;
use quote::{quote, quote_spanned};
use syn::parse::ParseStream;
use syn::{Expr, Ident, Token};

use crate::fields::{Place, joined, uses};
use crate::formula::{Mode, twin};

/// The struct a state holds.
pub fn state_struct(state: &Ident, aggregate: &Ident) -> Ident {
    joined(state.span(), &[state, aggregate])
}

/// A state in a pattern: `Open(order)`, where what it holds is read through the name it binds, or
/// `Open`, `Paid`, where nothing of it is read. A block writes `Order::Open { .. }` for a state
/// written by its name alone, which fits a state that holds something and one that holds nothing,
/// so that one spelling serves both, whatever the block knows of the state.
#[derive(Clone)]
pub struct StatePat {
    pub name: Ident,
    /// The name the state's value is bound to, where what it holds is read.
    pub binding: Option<Ident>,
}

impl StatePat {
    /// Reads a state in a pattern at `place`.
    pub fn read(input: ParseStream<'_>, place: &Place) -> syn::Result<Self> {
        let name = place.name(input, "a state, such as `Open(order)` or `Paid`")?;
        let binding = if input.peek(syn::token::Paren) {
            let inside;
            syn::parenthesized!(inside in input);
            if inside.peek(Token![_]) {
                let underscore: Token![_] = inside.parse()?;
                return Err(syn::Error::new(
                    underscore.span,
                    format!(
                        "a state nothing is read from is written by its name alone, whether it \
                         holds something or not: write `{name}`, not `{name}(_)`; `{name}(held)` \
                         binds what it holds, to read `held.<field>`"
                    ),
                ));
            }
            let wanted = format!("the one name `{name}` binds what it holds to");
            let bound = place.name(&inside, &wanted)?;
            place.ended(&inside, &format!("nothing after the name `{name}` binds"))?;
            Some(bound)
        } else {
            None
        };
        Ok(StatePat { name, binding })
    }

    /// Whether this is the one state of an aggregate of one state, written with the aggregate's
    /// name.
    pub fn is_the_aggregate(&self, aggregate: &Ident) -> bool {
        self.name == *aggregate
    }

    /// The pattern, with the aggregate's name: `Order::Open(order)`, or `till @ Till { .. }` for an
    /// aggregate of one state: the struct's own pattern, never a bare name, which would match every
    /// case and which the rule `wildcards` refuses in what a block becomes.
    pub fn pattern(&self, aggregate: &Ident) -> TokenStream {
        let name = &self.name;
        if self.is_the_aggregate(aggregate) {
            return match &self.binding {
                Some(bound) => quote_spanned! {name.span()=> #bound @ #aggregate { .. } },
                None => quote_spanned! {name.span()=> #aggregate { .. } },
            };
        }
        let aggregate = self.at_the_state(aggregate);
        match &self.binding {
            Some(bound) => quote_spanned! {name.span()=> #aggregate::#name(#bound) },
            None => quote_spanned! {name.span()=> #aggregate::#name { .. } },
        }
    }

    /// The aggregate's name where the state is written, so that rustc, which reports a path from
    /// its first segment to its last, reports a pattern that does not fit the state (`Open` for
    /// `Open(_)`) at the state the author wrote, not from wherever the aggregate was named.
    fn at_the_state(&self, aggregate: &Ident) -> Ident {
        let mut aggregate = aggregate.clone();
        aggregate.set_span(self.name.span());
        aggregate
    }

    /// The pattern, binding nothing: `Order::Open { .. }`, which fits the state whether it holds
    /// something or not, or `Till { .. }`.
    pub fn ignoring(&self, aggregate: &Ident) -> TokenStream {
        let name = &self.name;
        if self.is_the_aggregate(aggregate) {
            return quote_spanned! {name.span()=> #aggregate { .. } };
        }
        let aggregate = self.at_the_state(aggregate);
        quote_spanned! {name.span()=> #aggregate::#name { .. } }
    }

    /// The pattern, binding the value only where `body` uses it.
    pub fn pattern_for(&self, aggregate: &Ident, body: &TokenStream) -> TokenStream {
        match &self.binding {
            Some(bound) if uses(body, bound) => self.pattern(aggregate),
            Some(_) | None => self.ignoring(aggregate),
        }
    }

    /// The name the value is bound to, if any.
    pub fn bound(&self) -> Option<Ident> {
        self.binding.clone()
    }
}

/// Refuses a name a state of a row binds that the row does not read, `body` being all the row
/// says: a state nothing is read from is written by its name alone, so that a binding always says
/// that something of the state is read.
pub fn read_or_unbound(states: &[StatePat], body: &TokenStream) -> syn::Result<()> {
    for state in states {
        if let Some(bound) = &state.binding
            && !uses(body, bound)
        {
            let name = &state.name;
            return Err(syn::Error::new(
                bound.span(),
                format!(
                    "`{name}({bound})` binds `{bound}`, and nothing here reads it: a state nothing \
                     is read from is written by its name alone, `{name}`; bind a name only to \
                     read what the state holds, `{bound}.<field>`"
                ),
            ));
        }
    }
    Ok(())
}

/// One field of a value: `card` where its value is the name `card`, as Rust writes it, and
/// `attempts: <value>` otherwise.
fn field(field: &Ident, value: &Expr, mode: Mode) -> TokenStream {
    match value {
        Expr::Path(path) if path.path.is_ident(field) => quote_spanned! {field.span()=> #field },
        _ => {
            let value = twin(&quote! { #value }, mode);
            quote_spanned! {field.span()=> #field: #value }
        }
    }
}

/// States in a pattern, joined by `|`.
pub fn alternatives(input: ParseStream<'_>, place: &Place) -> syn::Result<Vec<StatePat>> {
    let mut states = vec![StatePat::read(input, place)?];
    while input.peek(Token![|]) && !input.peek(Token![||]) {
        let _bar: Token![|] = input.parse()?;
        states.push(StatePat::read(input, place)?);
    }
    Ok(states)
}

/// The one name a row binds its state to, when the row names several states and holds for each:
/// the same name in each of them, or none in any (each state written by its name alone). A row
/// whose states bind different names, or some a name and others none, is refused at the first
/// state that differs: the row is written once for each of its states, and reads in each what it
/// binds. `example` is a row of several states of the block, as its author writes one.
pub fn shared_binding(states: &[StatePat], example: &str) -> syn::Result<Option<Ident>> {
    shared_binding_of(states, example, "row")
}

/// [`shared_binding`], for a table whose entries the author calls `entry` (a `line` of
/// `events`), so that the message names it in the block's words.
pub fn shared_binding_of(
    states: &[StatePat],
    example: &str,
    entry: &str,
) -> syn::Result<Option<Ident>> {
    let Some((first, rest)) = states.split_first() else {
        return Ok(None);
    };
    let bound = first.bound();
    for state in rest {
        let here = state.bound();
        if here == bound {
            continue;
        }
        let said = |name: &Option<Ident>, state: &StatePat| match name {
            Some(name) => format!("`{}` binds `{name}`", state.name),
            None => format!("`{}` binds nothing", state.name),
        };
        let at = here.as_ref().map_or(state.name.span(), Ident::span);
        return Err(syn::Error::new(
            at,
            format!(
                "a {entry} of several states holds for each of them, and binds one name in each, \
                 or none: {} and {}. Write the same name in each, as in\n    {example}\nor give \
                 `{}` a {entry} of its own",
                said(&bound, first),
                said(&here, state),
                state.name
            ),
        ));
    }
    Ok(bound)
}

/// A state as a value: `Open { attempts: Attempts::THREE }` or `Paid`, written with the
/// aggregate's name in front where the block does not know the aggregate (`Order::Paid`).
#[derive(Clone)]
pub struct StateExpr {
    pub aggregate: Option<Ident>,
    pub name: Ident,
    pub fields: Option<Vec<(Ident, Expr)>>,
    /// The word `before` of `..before`, written last among the fields: every field not written
    /// is what the aggregate held in the context a scenario starts from. Only `then` of a
    /// scenario takes it.
    pub before: Option<Ident>,
}

impl StateExpr {
    /// Reads a state as a value at `place`, in a context a scenario writes, where `..before`
    /// stands in `then`.
    pub fn read(input: ParseStream<'_>, place: &Place) -> syn::Result<Self> {
        StateExpr::read_as(input, place, true)
    }

    /// Reads a state as a value at `place`; `scenario` says whether it stands in a context a
    /// scenario writes, the one place `..before` may stand. Elsewhere a state writes every field.
    pub(crate) fn read_as(
        input: ParseStream<'_>,
        place: &Place,
        scenario: bool,
    ) -> syn::Result<Self> {
        let first = place.name(input, "a state, such as `Paid`")?;
        let (aggregate, name) = if input.peek(Token![::]) {
            let _path: Token![::] = input.parse()?;
            let name = place.name(input, &format!("the state after `{first}::`"))?;
            (Some(first), name)
        } else {
            (None, first)
        };
        let mut before = None;
        let fields = if input.peek(syn::token::Brace) {
            let inside;
            syn::braced!(inside in input);
            let mut fields = Vec::new();
            while !inside.is_empty() {
                if inside.peek(Token![..]) {
                    let _dots: Token![..] = inside.parse()?;
                    let word = place.name(
                        &inside,
                        "`before` after `..`: `..before` keeps every field not written as it was",
                    )?;
                    if !scenario {
                        return Err(syn::Error::new(
                            word.span(),
                            format!(
                                "`..{word}`: a state is written here with every field it holds, \
                                 `field: value` for each field of `{name}`; `..` keeps fields only \
                                 where there is a value to keep them from, after a `let` in \
                                 `examples` (`..open`) and in `then` of a scenario (`..before`)"
                            ),
                        ));
                    }
                    if word != "before" {
                        return Err(syn::Error::new(
                            word.span(),
                            format!(
                                "`..{word}`: a state written in a scenario keeps the fields it does \
                                 not write with `..before`, what the aggregate held in `given`, as \
                                 in `Order::Open {{ attempts: Attempts::TWO, ..before }}`"
                            ),
                        ));
                    }
                    if inside.peek(Token![,]) {
                        let _comma: Token![,] = inside.parse()?;
                    }
                    if !inside.is_empty() {
                        return Err(crate::fields::here(
                            &inside,
                            "`..before` is written last, after the fields that changed",
                        ));
                    }
                    before = Some(word);
                    break;
                }
                let field = place.name(&inside, &format!("the name of a field of `{name}`"))?;
                // `{ card }` is `{ card: card }`, as in Rust.
                let value: Expr = if inside.peek(Token![:]) {
                    let _colon: Token![:] = inside.parse()?;
                    place.expr(&inside)?
                } else {
                    syn::parse_quote_spanned! {field.span()=> #field }
                };
                fields.push((field, value));
                if inside.peek(Token![,]) {
                    let _comma: Token![,] = inside.parse()?;
                }
            }
            Some(fields)
        } else {
            None
        };
        Ok(StateExpr {
            aggregate,
            name,
            fields,
            before,
        })
    }

    /// Refuses `..before` where no scenario starts: it stands only in `then`.
    pub fn keeps_nothing(&self) -> syn::Result<()> {
        match &self.before {
            Some(before) => Err(syn::Error::new(
                before.span(),
                format!(
                    "`..before` stands only in `then` of a scenario, where it keeps what the \
                     aggregate held in `given`; write every field of `{}` here",
                    self.name
                ),
            )),
            None => Ok(()),
        }
    }

    /// Reads a state of the one aggregate a block is about, which is written without the
    /// aggregate (`Open { .. }`, never `Order::Open { .. }`): one way to write it. `what` says
    /// where, in the block's words.
    pub fn read_alone(input: ParseStream<'_>, place: &Place, what: &str) -> syn::Result<Self> {
        let read = StateExpr::read_as(input, place, false)?;
        read.keeps_nothing()?;
        if let Some(aggregate) = &read.aggregate {
            let name = &read.name;
            let fields = if read.fields.is_some() { " { .. }" } else { "" };
            return Err(syn::Error::new(
                aggregate.span(),
                format!(
                    "{what} writes a state of its own aggregate by the state's name alone, since \
                     the block is about one aggregate: write `{name}{fields}`, not \
                     `{aggregate}::{name}{fields}`; a scenario, whose context holds several, \
                     writes `{aggregate}::{name}`"
                ),
            ));
        }
        Ok(read)
    }

    /// The value, as a formula or as code: `Order::Open(OpenOrder { attempts: .. })`, or
    /// `Till { takings: .. }` for an aggregate of one state.
    pub fn value(&self, aggregate: &Ident, mode: Mode) -> TokenStream {
        let name = &self.name;
        if *name == *aggregate {
            let written = self.fields.iter().flatten().map(|(f, v)| field(f, v, mode));
            return quote_spanned! {name.span()=> #aggregate { #(#written),* } };
        }
        match &self.fields {
            Some(fields) => {
                let holds = state_struct(name, aggregate);
                let written = fields.iter().map(|(f, v)| field(f, v, mode));
                quote_spanned! {name.span()=> #aggregate::#name(#holds { #(#written),* }) }
            }
            None => quote_spanned! {name.span()=> #aggregate::#name },
        }
    }

    /// The value of a state written with `..before`, each field not written read from `base`,
    /// what the aggregate held before (`Order::Open(OpenOrder { attempts: .., ..(base)->Open_0 })`,
    /// or `Till { takings: .., ..base }` for an aggregate of one state); the value as written
    /// where it does not keep anything.
    pub fn kept_value(&self, mode: Mode, base: &TokenStream) -> syn::Result<TokenStream> {
        let Some(before) = &self.before else {
            return self.named_value(mode);
        };
        let name = &self.name;
        let written = self.fields.iter().flatten().map(|(f, v)| field(f, v, mode));
        match &self.aggregate {
            Some(aggregate) if aggregate != name => {
                let holds = state_struct(name, aggregate);
                let held = Ident::new(&format!("{name}_0"), before.span());
                Ok(quote_spanned! {name.span()=>
                    #aggregate::#name(#holds { #(#written,)* ..((#base)->#held) })
                })
            }
            Some(_) | None => Ok(quote_spanned! {name.span()=> #name { #(#written,)* ..(#base) } }),
        }
    }

    /// Whether the state is the one state of an aggregate of one state, a struct (`Till { .. }`).
    pub fn is_alone(&self) -> bool {
        match &self.aggregate {
            Some(aggregate) => *aggregate == self.name,
            None => true,
        }
    }

    /// The value, where the state names its aggregate (`Order::Paid`), which it must, or an
    /// aggregate of one state, written with its own name and its fields
    /// (`Till { takings: Money::ZERO }`).
    pub fn named_value(&self, mode: Mode) -> syn::Result<TokenStream> {
        match &self.aggregate {
            Some(aggregate) => Ok(self.value(aggregate, mode)),
            None if self.fields.is_some() => Ok(self.value(&self.name, mode)),
            None => Err(syn::Error::new(
                self.name.span(),
                format!(
                    "write the aggregate in front of the state here, as in `Order::{}`: this block \
                     does not know which aggregate `{}` is a state of",
                    self.name, self.name
                ),
            )),
        }
    }

    /// The tokens of every field's value.
    pub fn tokens(&self) -> TokenStream {
        match &self.fields {
            Some(fields) => fields.iter().map(|(_, value)| quote! { #value }).collect(),
            None => TokenStream::new(),
        }
    }
}
