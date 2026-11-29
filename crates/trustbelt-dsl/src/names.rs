//! The names a block takes: every item it writes at the top of the author's module, and among
//! the functions of a number of `value_objects!`, each under a name of the author's (`Order`,
//! `paid_orders_are_packed`), a name made of the author's names and fixed words (`OrderEvent`,
//! `OpenLoan`), or a fixed name every bounded context writes (`Request`). A scenario takes its
//! own name alone, for its lemma and for the module beside it that holds the rest of what it
//! writes (`<scenario>::then`).
//!
//! The expansions write each such name through the functions here, and [`taken`] lists them from
//! the same functions, under the same conditions, so that the tool refuses a name of the author's
//! that a block takes before rustc reports a type defined twice. A test of the tool expands every
//! block of the three examples and holds what [`taken`] gives to the items the expansion declares.

use proc_macro2::{Span, TokenStream};
use syn::Ident;

use crate::aggregate::Aggregate;
use crate::bounded_context::{BoundedContext, Declaring, Entries, Part, Written};
use crate::command::Command;
use crate::fields::joined;
use crate::scenario::Scenario;
use crate::state::state_struct;
use crate::value_objects::{Value, ValueObjects};

/// One name a block takes.
pub struct Taken {
    /// The name as the block writes it, at the place of the author's name it is, or is made of.
    pub name: Ident,
    /// Where it stands: `None` at the top of the module, or the number of `value_objects!` among
    /// whose functions it is (an operation, a constant, the formula of an operation).
    pub within: Option<Ident>,
    /// Whether it is a name of the author's, written as it is (`Order`, a constant, an
    /// invariant of the context), rather than one the block makes or fixes (`OrderEvent`,
    /// `Request`).
    pub own: bool,
    /// What the block writes under the name: "the enum of the events of `Order`".
    pub what: String,
    /// What the author renames so that a made name is another: "the state `Open` or the
    /// aggregate `Loan`". `None` for a name of the author's, and for a fixed name every bounded
    /// context writes.
    pub from: Option<String>,
    /// One true sentence from the examples that shows the name taken.
    pub example: &'static str,
}

/// The traits of `vstd` whose methods Verus writes for the operators of a specification (`a + b`
/// is `a.spec_add(b)`, `a < b` is `a.spec_lt(b)`, `x->Some_0` is `x.arrow_Some_0()`, `s@` is
/// `s.view()`), which must be in scope where it stands. Each block brings them into scope in what
/// it writes, bound to no name (`as _`), so that a file of blocks imports nothing for them; and
/// only when Verus builds the crate, since the plain build erases what calls them and has some of
/// them not at all.
pub(crate) fn spec_traits() -> TokenStream {
    quote::quote! {
        #[cfg(verus_only)]
        use ::vstd::prelude::{
            SpecOrd as _, SpecNeg as _, SpecAdd as _, SpecSub as _, SpecMul as _,
            SpecEuclideanOrRealDiv as _, SpecEuclideanMod as _, SpecBitAnd as _, SpecBitOr as _,
            SpecBitXor as _, SpecShl as _, SpecShr as _, OptionAdditionalFns as _,
            ResultAdditionalSpecFns as _, View as _,
        };
    }
}

/// The fixed names every bounded context writes, each with what it is.
pub const CONTEXT_TYPES: [(&str, &str); 8] = [
    (ACTOR, "the enum of the actors"),
    (EXTERNAL, "the enum of the external commands"),
    (EXTERNAL_KIND, "the enum of the kinds of external commands"),
    (INTERNAL, "the enum of the internal commands"),
    (DOMAIN_EVENT, "the enum of everything that can happen"),
    (REQUEST, "the enum of the requests"),
    (REJECTION, "the enum of why a command did not happen"),
    (AWAITED, "what an actor may still wait for"),
];

pub(crate) const ACTOR: &str = "Actor";
pub(crate) const EXTERNAL: &str = "External";
pub(crate) const EXTERNAL_KIND: &str = "ExternalKind";
pub(crate) const INTERNAL: &str = "Internal";
pub(crate) const DOMAIN_EVENT: &str = "DomainEvent";
pub(crate) const REQUEST: &str = "Request";
pub(crate) const REJECTION: &str = "Rejection";
pub(crate) const AWAITED: &str = "Awaited";

/// The group of the lemmas that give each arm of a formula of the context where its command or
/// its event is the one, which every bounded context writes, one in a crate.
pub(crate) const GROUP_CONTEXT: &str = "group_context";

/// A fixed name of a bounded context, as the block writes it where it declares the type.
pub(crate) fn fixed(name: &str) -> Ident {
    Ident::new(name, Span::call_site())
}

/// The enum of the events of an aggregate or of a command: `OrderEvent`, `RepayEvent`.
pub(crate) fn event_of(of: &Ident) -> Ident {
    joined(of.span(), &[of, &"Event"])
}

/// The kinds of event of a command: `RepayKind`.
pub(crate) fn kind_of(command: &Ident) -> Ident {
    joined(command.span(), &[command, &"Kind"])
}

/// The errors of a command: `RepayError`.
pub(crate) fn error_of(command: &Ident) -> Ident {
    joined(command.span(), &[command, &"Error"])
}

/// The kinds of error of a command: `RepayErrorKind`.
pub(crate) fn error_kind_of(command: &Ident) -> Ident {
    joined(command.span(), &[command, &"ErrorKind"])
}

/// The arrows of a command: `RepayArrow`.
pub(crate) fn arrow_of(command: &Ident) -> Ident {
    joined(command.span(), &[command, &"Arrow"])
}

/// The enum of the invariants of an aggregate's states, or of a bounded context:
/// `OrderInvariant`, `ShopInvariant`.
pub(crate) fn invariant_of(of: &Ident) -> Ident {
    joined(of.span(), &[of, &"Invariant"])
}

/// The context as a unit of work sees it, over the context's port: `ShopWorking`.
pub(crate) fn working_of(context: &Ident) -> Ident {
    joined(context.span(), &[context, &"Working"])
}

/// The port of the context, the named methods through which a unit of work reads and writes a
/// store: `ShopPort`.
pub(crate) fn port_of(context: &Ident) -> Ident {
    joined(context.span(), &[context, &"Port"])
}

/// The port that holds the whole context in memory, the reference store's: `ShopInMemory`.
pub(crate) fn in_memory_of(context: &Ident) -> Ident {
    joined(context.span(), &[context, &"InMemory"])
}

/// The formula of an operation of a number: `spec_plus`.
pub(crate) fn formula_of(operation: &Ident) -> Ident {
    Ident::new(&format!("spec_{operation}"), operation.span())
}

/// What a scenario writes beside its lemma, each a function of these names in the module of the
/// scenario's name (`a_paid_order::actor`), so that one import of the scenario's name brings the
/// lemma and the module both.
pub(crate) const ACTOR_FN: &str = "actor";
pub(crate) const COMMAND_FN: &str = "command";
pub(crate) const GIVEN_FN: &str = "given";
pub(crate) const THEN_FN: &str = "then";
pub(crate) const THEN_IS_READ: &str = "then_is_read";
pub(crate) const THEN_READS: &str = "then_reads";
pub(crate) const HISTORY: &str = "history";
pub(crate) const IS_REACHED: &str = "is_reached";
pub(crate) const FACTS_HOLD: &str = "facts_hold";
pub(crate) const WRITES_EACH_KEY_ONCE: &str = "writes_each_key_once";
pub(crate) const GIVEN_IS_STEADY: &str = "given_is_steady";
pub(crate) const ERROR_HOLDS: &str = "error_holds";
pub(crate) const REJECTED_ELSEWHERE: &str = "rejected_elsewhere";
pub(crate) const THEN_NAMES_WHAT_CHANGED: &str = "then_names_what_changed";
pub(crate) const ONE_BY_ONE: &str = "_one_by_one";
pub(crate) const DEPTH_FIRST: &str = "_depth_first";
pub(crate) const IN_LINE: &str = "_in_line";
pub(crate) const WALK_ENDS: &str = "walk_ends";
pub(crate) const ENDED: &str = "ended";

/// The method of a bounded context's own type that compares two contexts field by field, which a
/// scenario that ends in `then` asserts of what it does not name: a method, so that it takes no
/// name at the top of the module.
pub(crate) const SAME_FIELDS: &str = "same_fields";

/// A function of a scenario as its module declares it, at the place of the author's text it
/// proves: `then`.
pub(crate) fn in_scenario(function: &str, at: Span) -> Ident {
    Ident::new(function, at)
}

/// A function of a scenario as another item names it, through the scenario's module, at the
/// place of the scenario's name: `paying_everything_closes_the_loan::then`.
pub(crate) fn of_scenario(scenario: &Ident, function: &str) -> TokenStream {
    of_scenario_at(scenario, function, scenario.span())
}

/// A function of a scenario as another item names it, at the place of the author's text it
/// proves.
pub(crate) fn of_scenario_at(scenario: &Ident, function: &str, at: Span) -> TokenStream {
    let mut module = scenario.clone();
    module.set_span(at);
    let function = in_scenario(function, at);
    quote::quote_spanned! {at=> #module::#function }
}

/// The lemma of one part of a scenario's ending, as the scenario's module declares it, at the
/// place of its key: `then_holds`.
pub(crate) fn part_of_ending(key: &Ident) -> Ident {
    joined(key.span(), &[key, &"_holds"])
}

/// The lemma of a part of an ending where the policy of its first event issues things a
/// scenario walks one at a time: `<part>_one_by_one`.
pub(crate) fn form_of_part(part: &Ident, form: &str, at: Span) -> Ident {
    joined(at, &[part, &form])
}

/// Whether a scenario that ends in `then` writes for each part of its ending but `reply` a lemma
/// of its own for a chain whose first event issues things one at a time: where more than one
/// event happened.
pub(crate) fn walked_one_by_one(happened: usize) -> bool {
    happened > 1
}

/// The names a block's text takes, from the same functions that write them; or why the block
/// does not parse. `block` is the name of its macro.
pub fn taken(block: &str, input: TokenStream) -> syn::Result<Vec<Taken>> {
    match block {
        "value_objects" => Ok(of_values(&syn::parse2(input)?)),
        "aggregate" => Ok(of_aggregate(&syn::parse2(input)?)),
        "command" => Ok(of_command(&syn::parse2(input)?)),
        "bounded_context" => of_written(input),
        "scenario" => {
            let scenario: Scenario = syn::parse2(input.clone())?;
            let mut taken = of_scenario_block(&scenario);
            // What it writes beside its lemma, where it is written; a scenario that does not
            // expand is told so by the compiler, at its text.
            if let Ok(beside) = crate::scenario::written_beside(syn::parse2(input)?) {
                taken.extend(beside.into_iter().map(|(plain, written)| {
                    own(
                        &written,
                        None,
                        format!(
                            "what the scenario `{}` writes beside its lemma, which `{}::{plain}` names",
                            scenario.name, scenario.name
                        ),
                        SCENARIO_EXAMPLE,
                    )
                }));
            }
            Ok(taken)
        }
        other => Err(syn::Error::new(
            Span::call_site(),
            format!("`{other}!` is not one of the frame's blocks"),
        )),
    }
}

fn own(name: &Ident, within: Option<&Ident>, what: String, example: &'static str) -> Taken {
    Taken {
        name: name.clone(),
        within: within.cloned(),
        own: true,
        what,
        from: None,
        example,
    }
}

fn made(name: Ident, what: String, from: Option<String>, example: &'static str) -> Taken {
    Taken {
        name,
        within: None,
        own: false,
        what,
        from,
        example,
    }
}

const VALUE_EXAMPLE: &str = "the shop's `value_objects!` declares `Quantity`, and no other block \
                             of the shop declares or makes that name";
const OPERATION_EXAMPLE: &str = "the shop's `Quantity` has the operation `plus`, whose formula \
                                 is `spec_plus`, so no other operation of `Quantity` is called \
                                 `spec_plus`";
const STATE_EXAMPLE: &str = "the lender's open loan is the state `Outstanding` of `Loan`: as \
                             `Open` it would take `OpenLoan`, the name of the lender's command \
                             that opens a loan";
const AGGREGATE_EXAMPLE: &str = "the shop's `aggregate!` `Order` writes `OrderEvent` and \
                                 `OrderInvariant`, and nothing else of the shop is called so";
const COMMAND_EXAMPLE: &str = "the lender's `command!` `Repay` writes `RepayEvent`, `RepayKind`, \
                               `RepayError`, `RepayErrorKind` and `RepayArrow`, and nothing \
                               else of the lender is called so";
const CONTEXT_EXAMPLE: &str = "the grammar example's command to ask for a tool is `Ask`, since \
                               every `bounded_context!` writes `Request`";
const CONTEXT_MADE_EXAMPLE: &str = "the shop's `bounded_context!` `Shop` writes `ShopWorking`, \
                                    `ShopPort`, `ShopInMemory` and `ShopInvariant`, and nothing \
                                    else of the shop is called so";
const INVARIANT_EXAMPLE: &str = "the shop's invariant `paid_orders_are_packed` is a formula of \
                                 that name, and no helper, proof or scenario of the shop is \
                                 called so";
const SCENARIO_EXAMPLE: &str = "the shop's scenario `the_last_failed_payment_closes_the_order` \
                                writes its lemma under that name, and beside it the module of \
                                the same name that holds the rest \
                                (`the_last_failed_payment_closes_the_order::then`, ..), and no \
                                helper or proof of the shop is called so";
const PART_EXAMPLE: &str = "the lender's part `loans` of `Lender` becomes the macro \
                            `__part_loans_of_lender`";

fn of_values(values: &ValueObjects) -> Vec<Taken> {
    let mut out = Vec::new();
    for item in &values.items {
        let (name, what) = match item {
            Value::Number(number) => (&number.name, "the number"),
            Value::Choice { name, .. } => (name, "the choice"),
            Value::Record { name, .. } => (name, "the record"),
            Value::Text { name, .. } => (name, "the text"),
            Value::List { name, .. } => (name, "the list"),
        };
        out.push(own(
            name,
            None,
            format!("{what} `{name}` of `value_objects!`"),
            VALUE_EXAMPLE,
        ));
        let Value::Number(number) = item else {
            continue;
        };
        // The formulas of `<`, `<=`, `>` and `>=` between two values of the number.
        for (formula, operator) in [
            ("spec_lt", "<"),
            ("spec_le", "<="),
            ("spec_gt", ">"),
            ("spec_ge", ">="),
        ] {
            out.push(Taken {
                within: Some(name.clone()),
                ..made(
                    Ident::new(formula, name.span()),
                    format!("the formula of `{operator}` between two values of `{name}`"),
                    None,
                    OPERATION_EXAMPLE,
                )
            });
        }
        for (_, constant, _) in &number.constants {
            out.push(own(
                constant,
                Some(name),
                format!("the constant `{constant}` of `{name}`"),
                OPERATION_EXAMPLE,
            ));
        }
        for operation in &number.operations {
            let op = &operation.name;
            if crate::value_objects::has_code(operation) {
                out.push(own(
                    op,
                    Some(name),
                    format!("the operation `{op}` of `{name}`"),
                    OPERATION_EXAMPLE,
                ));
            }
            out.push(Taken {
                within: Some(name.clone()),
                ..made(
                    formula_of(op),
                    format!("the formula of the operation `{op}` of `{name}`"),
                    Some(format!("the operation `{op}`")),
                    OPERATION_EXAMPLE,
                )
            });
        }
    }
    out
}

fn of_aggregate(aggregate: &Aggregate) -> Vec<Taken> {
    let name = &aggregate.name;
    let mut out = vec![own(
        name,
        None,
        format!("the aggregate `{name}`"),
        AGGREGATE_EXAMPLE,
    )];
    if !aggregate.one_state {
        for state in aggregate.states.iter().filter(|s| s.fields.is_some()) {
            let s = &state.name;
            out.push(made(
                state_struct(s, name),
                format!("the struct of what the state `{s}` of `{name}` holds"),
                Some(format!("the state `{s}` or the aggregate `{name}`")),
                STATE_EXAMPLE,
            ));
        }
    }
    out.push(made(
        event_of(name),
        format!("the enum of the events of `{name}`"),
        Some(format!("the aggregate `{name}`")),
        AGGREGATE_EXAMPLE,
    ));
    if crate::aggregate::states_with_invariants(aggregate) {
        out.push(made(
            invariant_of(name),
            format!("the enum of the invariants of the states of `{name}`"),
            Some(format!("the aggregate `{name}`")),
            AGGREGATE_EXAMPLE,
        ));
    }
    out
}

fn of_command(command: &Command) -> Vec<Taken> {
    let name = &command.name;
    let from = || Some(format!("the command `{name}`"));
    let mut out = vec![
        own(
            name,
            None,
            format!("the struct of the command `{name}`"),
            COMMAND_EXAMPLE,
        ),
        made(
            event_of(name),
            format!("the enum of the events of `{name}`"),
            from(),
            COMMAND_EXAMPLE,
        ),
        made(
            kind_of(name),
            format!("the enum of the kinds of event of `{name}`"),
            from(),
            COMMAND_EXAMPLE,
        ),
    ];
    if !command.no_error {
        out.push(made(
            error_of(name),
            format!("the enum of the errors of `{name}`"),
            from(),
            COMMAND_EXAMPLE,
        ));
        out.push(made(
            error_kind_of(name),
            format!("the enum of the kinds of error of `{name}`"),
            from(),
            COMMAND_EXAMPLE,
        ));
    }
    out.push(made(
        arrow_of(name),
        format!("the enum of the arrows of `{name}`"),
        from(),
        COMMAND_EXAMPLE,
    ));
    out
}

fn of_written(input: TokenStream) -> syn::Result<Vec<Taken>> {
    Ok(match syn::parse2::<Written>(input.clone())? {
        Written::Declaring(declaring) if declaring.parts.is_empty() => {
            of_context(&syn::parse2::<BoundedContext>(input)?)
        }
        Written::Declaring(declaring) => of_declaring(&declaring),
        Written::Part(part) => of_part(&part),
        Written::Gathered { left, .. } if left.is_empty() => {
            of_context(&syn::parse2::<BoundedContext>(input)?)
        }
        Written::Gathered { .. } => Vec::new(),
        Written::Tie(tie) => of_tie(&tie),
        Written::Joins(joins) => of_joins(&joins),
        Written::Shown(_) => Vec::new(),
    })
}

/// What every bounded context writes, whatever its parts hold: the fixed types, the context and
/// the context as a unit of work holds it.
fn of_head(name: &Ident) -> Vec<Taken> {
    let mut out: Vec<Taken> = CONTEXT_TYPES
        .iter()
        .map(|(fixed_name, what)| {
            made(
                Ident::new(fixed_name, name.span()),
                format!("{what} of `{name}`, which every bounded context writes"),
                None,
                CONTEXT_EXAMPLE,
            )
        })
        .collect();
    out.push(own(
        name,
        None,
        format!("the struct of the bounded context `{name}`"),
        CONTEXT_MADE_EXAMPLE,
    ));
    out.push(made(
        working_of(name),
        format!("the struct of `{name}` as a unit of work sees it, over the context's port"),
        Some(format!("the bounded context `{name}`")),
        CONTEXT_MADE_EXAMPLE,
    ));
    out.push(made(
        port_of(name),
        format!("the trait of the port of `{name}`, the named methods a store implements"),
        Some(format!("the bounded context `{name}`")),
        CONTEXT_MADE_EXAMPLE,
    ));
    out.push(made(
        in_memory_of(name),
        format!("the struct of the port that holds `{name}` whole in memory"),
        Some(format!("the bounded context `{name}`")),
        CONTEXT_MADE_EXAMPLE,
    ));
    out.push(made(
        Ident::new(GROUP_CONTEXT, name.span()),
        format!(
            "the group of the lemmas that give each arm of `step` and of the other formulas of \
             `{name}` where its command or its event is the one, which every bounded context writes"
        ),
        None,
        CONTEXT_EXAMPLE,
    ));
    out
}

/// What the entries of a context, or of a part of it, take: the formula of each invariant, and
/// the enum of them where there are any.
fn of_entries(context: &Ident, entries: &Entries) -> Vec<Taken> {
    of_invariants(context, &entries.invariants)
}

fn of_invariants(context: &Ident, invariants: &[crate::bounded_context::Invariant]) -> Vec<Taken> {
    let mut out: Vec<Taken> = invariants
        .iter()
        .map(|invariant| {
            let i = &invariant.name;
            own(
                i,
                None,
                format!("the formula of the invariant `{i}` of `{context}`"),
                INVARIANT_EXAMPLE,
            )
        })
        .collect();
    if !invariants.is_empty() {
        out.push(made(
            invariant_of(context),
            format!("the enum of the invariants of `{context}`"),
            Some(format!("the bounded context `{context}`")),
            CONTEXT_MADE_EXAMPLE,
        ));
    }
    out
}

/// A whole context: a declaring block of a context of one block, or one gathered with its parts.
fn of_context(context: &BoundedContext) -> Vec<Taken> {
    let mut out = of_head(&context.name);
    out.extend(of_invariants(&context.name, &context.invariants));
    out.extend(of_open(
        &context.name,
        &context.tables,
        context.open.as_ref(),
    ));
    out
}

const OPEN_EXAMPLE: &str = "the tool hire's members open the table `members`, and write `MembersRead`, \
                            the question a tie asks of it";

/// A context that writes `open` takes the question a tie asks of each table it opens by key,
/// `<Table>Read`, and of each question it opens, `<Question>Asked`.
fn of_open(
    context: &Ident,
    tables: &[crate::bounded_context::Table],
    open: Option<&crate::open::Opened>,
) -> Vec<Taken> {
    let from = || Some(format!("the context `{context}`"));
    let names = made(
        crate::open::names_of(context),
        format!("the names a tie and a `joins` read of `{context}`"),
        from(),
        OPEN_EXAMPLE,
    );
    let Some(crate::open::Opened::Opens(opens)) = open else {
        return open.map(|_| names).into_iter().collect();
    };
    let mut out: Vec<Taken> = std::iter::once(names)
        .chain(
            opens
                .tables
                .iter()
                .filter(|table| tables.iter().any(|t| t.name == **table && t.key.is_some()))
                .map(|table| {
                    made(
                        crate::open::read_question(table),
                        format!("the question a tie asks of `{table}` of `{context}`"),
                        from(),
                        OPEN_EXAMPLE,
                    )
                }),
        )
        .collect();
    for asked in &opens.questions {
        out.push(made(
            crate::open::asked_question(&asked.code()),
            format!("the question `{}` a tie asks of `{context}`", asked.name),
            from(),
            OPEN_EXAMPLE,
        ));
    }
    out
}

/// A declaring block with parts: what its own text takes. Each part's text takes its own.
fn of_declaring(declaring: &Declaring) -> Vec<Taken> {
    let mut out = of_head(&declaring.name);
    out.extend(of_entries(&declaring.name, &declaring.entries));
    out.extend(of_open(
        &declaring.name,
        &declaring.tables,
        declaring.open.as_ref(),
    ));
    out
}

fn of_part(part: &Part) -> Vec<Taken> {
    let (name, context) = (&part.name, &part.of);
    let mut out = vec![made(
        crate::bounded_context::macro_of(name, context),
        format!("the macro that carries the part `{name}` to the block that declares `{context}`"),
        Some(format!("the part `{name}`")),
        PART_EXAMPLE,
    )];
    out.extend(of_entries(context, &part.entries));
    out
}

/// A scenario takes its own name: the lemma, and the module of the same name, in Rust's other
/// namespace, that gives what it writes beside the lemma its names; and the name of each item it
/// writes there (`taken`).
fn of_scenario_block(scenario: &Scenario) -> Vec<Taken> {
    let name = &scenario.name;
    vec![own(
        name,
        None,
        format!(
            "the lemma of the scenario `{name}` and the module `{name}` of what it writes beside \
             it"
        ),
        SCENARIO_EXAMPLE,
    )]
}

const TIE_EXAMPLE: &str = "the tie of the tool hire's bookings to its members writes `BookingsTie`, \
                           `BookingsAcross` and the module `bookings_tie`";

/// A tie takes the names it writes at the top of the module: its type, which is the macro that
/// carries it to a `joins` too, the enum of its invariants across, its module, and each invariant
/// across, a name of the author's.
fn of_tie(tie: &crate::tie::Tie) -> Vec<Taken> {
    let left = &tie.left;
    let from = || Some(format!("the context `{left}`"));
    let mut out = vec![
        made(
            joined(left.span(), &[left, &"Tie"]),
            format!("the type of the tie of `{left}`, and the macro that carries it to a `joins`"),
            from(),
            TIE_EXAMPLE,
        ),
        made(
            crate::apart::named(left, "tie"),
            format!("the module of what the tie of `{left}` writes"),
            from(),
            TIE_EXAMPLE,
        ),
    ];
    if !tie.invariants.is_empty() {
        out.push(made(
            joined(left.span(), &[left, &"Across"]),
            format!("the enum of the invariants across of the tie of `{left}`"),
            from(),
            TIE_EXAMPLE,
        ));
    }
    for invariant in &tie.invariants {
        out.push(own(
            &invariant.name,
            None,
            format!(
                "the invariant across `{}` of the tie of `{left}`",
                invariant.name
            ),
            TIE_EXAMPLE,
        ));
    }
    out
}

const JOINS_EXAMPLE: &str = "the tool hire's `Hire joins { .. }` writes `Hire`, `HireWorking`, \
                             `HireExternal` and the aliases `T1` to `T4`";

/// A `joins` takes the joined context's name, the macro of that name, its working set and ports,
/// the enum of each kind of thing, and an alias for each row.
fn of_joins(joins: &crate::joins::Joins) -> Vec<Taken> {
    let name = &joins.name;
    let mut out = vec![own(
        name,
        None,
        format!("the joined bounded context `{name}`, and the macro of its name"),
        JOINS_EXAMPLE,
    )];
    let from = || Some(format!("the joined context `{name}`"));
    for (suffix, what) in [
        ("Working", "its working set"),
        ("Ports", "the port of its working set"),
        ("External", "the enum of its external commands"),
        ("Event", "the enum of what happens in it"),
        ("Request", "the enum of its requests"),
        ("Rejection", "the enum of its rejections"),
        ("Actor", "the enum of its actors"),
        ("Waiting", "the enum of what its actors wait for"),
    ] {
        out.push(made(
            joined(name.span(), &[name, &suffix]),
            format!("{what}, of `{name}`"),
            from(),
            JOINS_EXAMPLE,
        ));
    }
    for module in [
        "external",
        "domainevent",
        "request",
        "rejection",
        "actor",
        "awaited",
        "every_history",
        "every_command",
        "every_kind",
    ] {
        out.push(made(
            crate::apart::named(name, module),
            format!("a module of what the block writes of `{name}`"),
            from(),
            JOINS_EXAMPLE,
        ));
    }
    for at in 0..joins.rows.len() {
        out.push(made(
            Ident::new(&format!("T{}", at + 1), joins.rows[at].context.span()),
            format!("the alias of row {} of `{name}`", at + 1),
            from(),
            JOINS_EXAMPLE,
        ));
    }
    out
}
