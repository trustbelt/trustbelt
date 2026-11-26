//! Commands and decisions: a command and an aggregate give one event, nothing, or an error.

use crate::aggregate::Aggregate;
use vstd::prelude::*;

verus! {

/// The error of a decider that rejects nothing, such as one that records what an external
/// system answered.
///
/// Verus takes no type without a value, so this one has a value that is never made: a decider
/// whose `decided` never rejects cannot return it. It is its own kind (`ErrorKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoError;

/// The events of a decider's aggregate.
pub type AggregateEventOf<D> = <<D as Decider>::Aggregate as Aggregate>::Event;

/// One decision: a command and the aggregate it meets give a rejection with its reason, nothing
/// at all, or one named event. An event of a command is one event of its aggregate
/// (`aggregate_event` names which).
///
/// The decider is the command itself: a request to do something, which, unlike an event, can be
/// rejected. Who may send it is said once, by the bounded context: `BoundedContext::permitted`,
/// for each external command.
///
/// An event may carry data (the day an application is due, the amount repaid): it is a value of
/// an enum of the domain whose variants may have named fields. Its kind is the event without
/// what it carries: a second enum, `Kind`, with the same variant names and no fields. What the
/// frame asks for every event it asks for every kind.
///
/// An error may carry data too (what is owed, beside an overpayment), and has a kind in the same
/// way: `ErrorKind`, the error without what it carries. The frame asks one example for each kind
/// of error, and the example states the exact error it gives, with what it carries.
///
/// An event goes along one of its arrows, from a state it starts at to the state it leads to;
/// an event may have arrows from several states. `Arrow` names each arrow, and each arrow has
/// an example that walks it, so every arrow drawn is walked.
///
/// The variants of `Event` are the arrows of the aggregate, so a decision cannot do something
/// its events do not name. `decided`, `along` and `aggregate_event` are the contract a person
/// reads. `decide` is the code, and it carries no conditions of its own: the frame states them
/// here once.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a command: no `command!` block declares it",
    note = "a `command!` block writes `Decider` for its command; write one for `{Self}` with its fields, the aggregate it `changes`, its `events`, its `errors` (or `errors: none`), `decide`, and in `examples` one input for each arrow and each error, as the shop's `command!` for `RecordPayment` does; or name a command that has a `command!` block"
)]
pub trait Decider: Sized {
    type Aggregate: Aggregate;

    /// A business reason to say no: an enum of the domain with one variant for each, whose
    /// fields are what the error carries; or `NoError`, for a decider that rejects nothing.
    type Error;

    /// The kinds of error: an enum of the domain with one variant for each variant of `Error`,
    /// of the same name, none carrying anything; `NoError` for a decider that rejects nothing.
    type ErrorKind;

    /// The kind of an error: a `match` with one arm for each variant of `Error`, giving the kind
    /// of the same name.
    spec fn error_kind(error: Self::Error) -> Self::ErrorKind;

    /// The named events of this decision: an enum of the domain with one variant for each,
    /// whose fields are what the event carries.
    type Event;

    /// The kinds of event: an enum of the domain with one variant for each variant of
    /// `Event`, of the same name, none carrying anything.
    type Kind;

    /// The kind of an event: a `match` with one arm for each variant of `Event`, giving the
    /// kind of the same name.
    spec fn kind(event: Self::Event) -> Self::Kind;

    /// The decision: a rejection with its reason, nothing at all (`Ok(None)`), or one named event.
    spec fn decided(aggregate: &Self::Aggregate, command: &Self) -> Result<
        Option<Self::Event>,
        Self::Error,
    >;

    /// Which event of the aggregate an event is. A `match` with no wildcard arm.
    spec fn aggregate_event(event: Self::Event) -> AggregateEventOf<Self>;

    /// The arrows of the events: an enum of the domain with one variant for each arrow, none
    /// carrying anything.
    type Arrow;

    /// The kind of event an arrow is drawn for.
    spec fn arrow_kind(arrow: Self::Arrow) -> Self::Kind;

    /// Whether going from `before` to `after` walks the arrow: `before` stands in the state it
    /// starts from, and `after` in the state it leads to.
    spec fn along(arrow: Self::Arrow, before: &Self::Aggregate, after: &Self::Aggregate) -> bool;

    /// One input for each arrow: an aggregate and a command that give an event of the arrow's kind
    /// and walk it. Data, not a proof.
    spec fn example(arrow: Self::Arrow) -> (Self::Aggregate, Self);

    /// One input for each kind of error: an aggregate, a command, and the error of that kind it is
    /// rejected with, exactly, with what it carries. Data, not a proof. A `match` on the kind with
    /// `Some((aggregate, command, error))` in every arm; `None` only for `NoError`, the error of a
    /// decider that rejects nothing.
    spec fn error_example(kind: Self::ErrorKind) -> Option<(Self::Aggregate, Self, Self::Error)>;

    /// The decision, as code: exactly `decided`.
    fn decide(aggregate: &Self::Aggregate, command: &Self) -> (decision: Result<
        Option<Self::Event>,
        Self::Error,
    >)
        requires
            aggregate.consistent(),
        ensures
            decision == Self::decided(aggregate, command),
    ;

    /// Which event of the aggregate an event is, as code.
    fn occurred(event: &Self::Event) -> (aggregate_event: AggregateEventOf<Self>)
        ensures
            aggregate_event == Self::aggregate_event(*event),
    ;

    /// An event goes along one of the arrows of its kind (`goes_along`, written out here) and
    /// leaves the aggregate consistent.
    proof fn event_lands(aggregate: Self::Aggregate, command: Self, event: Self::Event)
        requires
            aggregate.consistent(),
            Self::decided(&aggregate, &command) == Ok::<Option<Self::Event>, Self::Error>(
                Some(event),
            ),
        ensures
            exists|arrow: Self::Arrow|
                Self::arrow_kind(arrow) == Self::kind(event) && #[trigger] Self::along(
                    arrow,
                    &aggregate,
                    &aggregate.evolved(Self::aggregate_event(event)),
                ),
            aggregate.evolved(Self::aggregate_event(event)).consistent(),
    ;

    /// Each arrow's example is a consistent aggregate and a command that give an event of the
    /// arrow's kind, which walks that arrow.
    proof fn example_walks_its_arrow(arrow: Self::Arrow)
        ensures
            Self::example(arrow).0.consistent(),
            Self::decided(&Self::example(arrow).0, &Self::example(arrow).1) matches Ok(Some(event))
                && Self::kind(event) == Self::arrow_kind(arrow) && Self::along(
                arrow,
                &Self::example(arrow).0,
                &Self::example(arrow).0.evolved(Self::aggregate_event(event)),
            ),
    ;

    /// Each kind of error's example is a consistent aggregate and a command rejected with exactly
    /// the error the example states, which is of that kind, so a kind of error no input can give
    /// does not verify. Without an example the decider rejects no command on a consistent
    /// aggregate at all.
    proof fn example_gives_its_error(kind: Self::ErrorKind)
        ensures
            match Self::error_example(kind) {
                Some(example) => example.0.consistent() && Self::error_kind(example.2) == kind
                    && Self::decided(&example.0, &example.1) == Err::<
                    Option<Self::Event>,
                    Self::Error,
                >(example.2),
                None => forall|aggregate: Self::Aggregate, command: Self|
                    aggregate.consistent() ==> !(#[trigger] Self::decided(
                        &aggregate,
                        &command,
                    ) is Err),
            },
    ;
}

/// A command that creates its aggregate (`creates`): the frame decides it only on the aggregate's
/// `initial()`, where no aggregate stands under its key yet, and rejects it before any decision
/// where one stands (`context::created_in`). Only such a command is created in a table, so its
/// decision is asked in no other state: `command!` writes what it gives there, which nothing reads.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is taken for a command that creates its aggregate, and its `command!` says it `changes` it",
    note = "a command written `.. creates <aggregate>;` is routed `creates <table>` in `bounded_context!` and named in a proof by `lemma_created_in`; one written `.. changes <aggregate>;` is routed `on <table>` and named by `lemma_handled_in`: change the one that is wrong"
)]
pub trait Creates: Decider {

}

/// A command that changes an aggregate that stands under its key, or an aggregate alone
/// (`changes`): the frame decides it on what is stored (`context::handled_in`,
/// `context::handled_alone`).
#[diagnostic::on_unimplemented(
    message = "`{Self}` is taken for a command that changes its aggregate, and its `command!` says it `creates` it",
    note = "a command written `.. changes <aggregate>;` is routed `on <table>` in `bounded_context!` and named in a proof by `lemma_handled_in`; one written `.. creates <aggregate>;` is routed `creates <table>` and named by `lemma_created_in`: change the one that is wrong"
)]
pub trait Changes: Decider {

}

/// A command every field of which is the sender's: none is declared `from facts`. A field `from
/// facts` is a claim about the context that the application reads from it, and that the row of
/// the command in `bounded_context!` holds true after `facts:`; so a row of `facts: none`, an
/// `internal` row and a row of `policies` that issues the command each take only such a command.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has a field `from facts`, and is taken here for a command whose every field is the sender's",
    note = "a field `from facts` is read from the context, and the row of `{Self}` in `bounded_context!` holds it true after `facts:`, as in `facts: (command.card_use == CardUse::Taken) == members.any(..)`; facts enter only with an external command an actor or the outside sends, so `{Self}` is `external`, not issued by a row of `policies`, and its row does not say `facts: none`"
)]
pub trait NoFieldFromFacts: Decider {

}

/// That `C` has no field `from facts`: what `bounded_context!` writes for each command a row of
/// `facts: none`, an `internal` row or a row of `policies` takes, so that the compiler refuses one
/// with a field `from facts` at that row. It does nothing.
pub fn senders_alone<C: NoFieldFromFacts>() {
}

/// A command with at least one field `from facts`, whose row in `bounded_context!` states the
/// fact that holds them true. `sent_alike` says that two commands hold the same value in every
/// field the sender gives, whatever their fields `from facts` hold: `command!` writes it from the
/// fields it declares, and `work::ReadsFacts` gives back a command `sent_alike` the one it was
/// given, with its fields `from facts` read from the context.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no field `from facts`, and its row in `bounded_context!` states a fact",
    note = "a fact holds true the fields `from facts` of its command, which the unit of work reads from the context: declare the field the fact says what it equals `from facts` in `command!` (`card_use: CardUse from facts`), or write `facts: none` on the row"
)]
pub trait FieldsFromFacts: Decider {
    /// Whether `other` holds what `self` holds in every field the sender gives: every field but
    /// those `from facts`.
    spec fn sent_alike(self, other: Self) -> bool;
}

/// A choice of two variants that carry nothing, as `value_objects!` declares one (`PanUse { Free,
/// Taken }`): where a fact says when a field is one of them, `(command.taken == PanUse::Taken) ==
/// <condition>`, the field is the other where the condition is false, so the fact says what the
/// field is in every case, and the unit of work reads it so.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a choice of two variants that carry nothing, so `(command.f == Case) == <condition>` does not say what the field is where the condition is false",
    note = "a fact says what each field `from facts` equals in every case, so that the unit of work reads one value of it: write `command.f == match t.get(k) {{ Some(State) => Case::A, .. }}` or `command.f == if <condition> {{ Case::A }} else {{ Case::B }}`, a variant in each arm"
)]
pub trait ChoiceOfTwo: Sized {
    /// The other variant.
    fn other(self) -> (other: Self)
        ensures
            other != self,
    ;
}

/// Whether going from `before` to `after` walks one of the arrows of the event's kind.
pub open spec fn goes_along<D: Decider>(
    event: D::Event,
    before: &D::Aggregate,
    after: &D::Aggregate,
) -> bool {
    exists|arrow: D::Arrow|
        D::arrow_kind(arrow) == D::kind(event) && #[trigger] D::along(arrow, before, after)
}

/// When the command is not carried out.
pub open spec fn rejected_by<D: Decider>(aggregate: &D::Aggregate, command: &D) -> bool {
    D::decided(aggregate, command) is Err
}

/// The event of the aggregate that follows: none for a rejection or when nothing happens, and
/// otherwise the event of the aggregate the decided event is.
pub open spec fn event_of<D: Decider>(aggregate: &D::Aggregate, command: &D) -> Option<
    AggregateEventOf<D>,
> {
    match D::decided(aggregate, command) {
        Err(error) => None,
        Ok(None) => None,
        Ok(Some(event)) => Some(D::aggregate_event(event)),
    }
}

/// The aggregate after a decision that does not reject: unchanged when nothing happens, and after
/// the event otherwise.
pub open spec fn decided_aggregate<D: Decider>(
    aggregate: D::Aggregate,
    command: D,
) -> D::Aggregate {
    match D::decided(&aggregate, &command) {
        Err(error) => aggregate,
        Ok(None) => aggregate,
        Ok(Some(event)) => aggregate.evolved(D::aggregate_event(event)),
    }
}

/// A decision that does not reject leaves the aggregate consistent.
pub proof fn lemma_decision_is_consistent<D: Decider>(aggregate: D::Aggregate, command: D)
    requires
        aggregate.consistent(),
        !rejected_by::<D>(&aggregate, &command),
    ensures
        decided_aggregate::<D>(aggregate, command).consistent(),
{
    if let Ok(Some(event)) = D::decided(&aggregate, &command) {
        D::event_lands(aggregate, command, event);
    }
}

/// Every decision that gives the aggregate an event gives one of the named events, the
/// aggregate's event is that event's, and it goes along one of that event's arrows: nothing
/// happens that the events do not name.
pub proof fn lemma_every_decision_is_an_event<D: Decider>(aggregate: D::Aggregate, command: D)
    requires
        aggregate.consistent(),
        !rejected_by::<D>(&aggregate, &command),
        event_of::<D>(&aggregate, &command) is Some,
    ensures
        D::decided(&aggregate, &command) matches Ok(Some(event)) && event_of::<D>(
            &aggregate,
            &command,
        ) == Some(D::aggregate_event(event)) && goes_along::<D>(
            event,
            &aggregate,
            &decided_aggregate::<D>(aggregate, command),
        ),
{
    if let Ok(Some(event)) = D::decided(&aggregate, &command) {
        D::event_lands(aggregate, command, event);
    }
}

/// Every arrow is walked: some consistent aggregate and command give an event of the arrow's
/// kind that goes along exactly that arrow. No arrow is drawn that nothing walks, and since each
/// kind of event is the kind of an arrow (each line of `events` names the states it starts from,
/// and the rule `unstated` holds it in what `command!` writes), every kind of event happens.
pub proof fn lemma_every_arrow_is_walked<D: Decider>(arrow: D::Arrow)
    ensures
        exists|aggregate: D::Aggregate, command: D|
            #![trigger D::decided(&aggregate, &command)]
            aggregate.consistent() && (D::decided(&aggregate, &command) matches Ok(Some(event))
                && D::kind(event) == D::arrow_kind(arrow) && event_of::<D>(&aggregate, &command)
                == Some(D::aggregate_event(event)) && D::along(
                arrow,
                &aggregate,
                &decided_aggregate::<D>(aggregate, command),
            )),
{
    let (aggregate, command) = D::example(arrow);
    D::example_walks_its_arrow(arrow);
}

/// Every kind of error a decider declares is given by some consistent aggregate and command, or
/// the decider rejects nothing: no kind of error is declared that no input can give.
pub proof fn lemma_every_error_happens<D: Decider>(kind: D::ErrorKind)
    ensures
        (exists|aggregate: D::Aggregate, command: D|
            #![trigger D::decided(&aggregate, &command)]
            aggregate.consistent() && (D::decided(&aggregate, &command) matches Err(error)
                && D::error_kind(error) == kind)) || (forall|aggregate: D::Aggregate, command: D|
            aggregate.consistent() ==> !(#[trigger] D::decided(&aggregate, &command) is Err)),
{
    D::example_gives_its_error(kind);
    if let Some(example) = D::error_example(kind) {
        assert(example.0.consistent() && (D::decided(&example.0, &example.1) matches Err(error)
            && D::error_kind(error) == kind));
    }
}

/// The aggregate after a command: `None` when the decider rejects it.
pub open spec fn handled<D: Decider>(aggregate: D::Aggregate, command: D) -> Option<D::Aggregate> {
    if rejected_by::<D>(&aggregate, &command) {
        None
    } else {
        Some(decided_aggregate::<D>(aggregate, command))
    }
}

/// A command that is carried out leaves a consistent aggregate that may follow the one before
/// (`Aggregate::transition`).
pub proof fn lemma_handled<D: Decider>(aggregate: D::Aggregate, command: D)
    requires
        aggregate.consistent(),
        !rejected_by::<D>(&aggregate, &command),
    ensures
        handled::<D>(aggregate, command) matches Some(after) && after.consistent()
            && aggregate.transition(&after),
{
    lemma_decision_is_consistent::<D>(aggregate, command);
    match D::decided(&aggregate, &command) {
        Err(error) => {},
        Ok(None) => {
            aggregate.transition_is_reflexive();
        },
        Ok(Some(event)) => {
            aggregate.evolved_is_a_transition(D::aggregate_event(event));
        },
    }
}

/// The aggregate after a decision, and its event, if any, or its error.
pub type DecidedAs<D> = (
    <D as Decider>::Aggregate,
    Result<Option<AggregateEventOf<D>>, <D as Decider>::Error>,
);

/// The decision, as code: the aggregate after it and its event, if any, or the error. The
/// aggregate is unchanged when the decider rejects the command.
pub fn decide_and_evolve<D: Decider>(aggregate: D::Aggregate, command: &D) -> (result: DecidedAs<D>)
    requires
        aggregate.consistent(),
    ensures
        match result.1 {
            Ok(event) => !rejected_by::<D>(&aggregate, command) && result.0 == decided_aggregate::<
                D,
            >(aggregate, *command) && event == event_of::<D>(&aggregate, command),
            Err(error) => D::decided(&aggregate, command) == Err::<Option<D::Event>, D::Error>(
                error,
            ) && result.0 == aggregate,
        },
{
    match D::decide(&aggregate, command) {
        Err(error) => (aggregate, Err(error)),
        Ok(None) => (aggregate, Ok(None)),
        Ok(Some(event)) => {
            let after = aggregate.evolve(&D::occurred(&event));
            (after, Ok(Some(D::occurred(&event))))
        },
    }
}

} // verus!
