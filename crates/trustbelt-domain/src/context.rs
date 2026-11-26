//! The whole bounded context as one state machine, and the invariants that hold across it.

#[cfg(verus_only)]
use crate::aggregate::Aggregate;
#[cfg(verus_only)]
use crate::decider::{AggregateEventOf, Changes, Creates, lemma_handled, rejected_by};
use crate::decider::{Decider, NoFieldFromFacts};
use crate::policy::{Deferral, Then};
#[cfg(verus_only)]
use crate::table::{Happens, NotHandled};
use vstd::prelude::*;

verus! {

/// The whole bounded context: every aggregate it holds, every command that can change it, what
/// the policy of each thing that happens issues, and the invariants that hold whatever happens.
///
/// A bounded context exists only in specifications. No code loads it.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a bounded context, but no `bounded_context!` block declares it",
    note = "a `bounded_context!` block writes `BoundedContext`, `Chained`, `Sound` and the working set for the bounded context it names; write one for `{Self}` with its tables, `parts`, `actors`, `commands`, `requests`, `waiting`, `policies` and `invariants`, each with the context it refuses, as the shop's `bounded_context!` block does"
)]
pub trait BoundedContext: Sized {
    /// A command that may start a chain: an actor sends it, the outside answers with it, or it was
    /// put off. One variant for each command and its target.
    type External: Copy;

    /// A command only a reaction issues, inside a chain. It is never sent on its own, and it
    /// carries no fact: `truthful` is not defined on it.
    type Internal;

    /// The kinds of external commands: an enum of the domain with one variant for each variant of
    /// `External`, of the same name, none carrying anything. `Sound::carried_example` gives one
    /// command of each kind.
    type ExternalKind;

    /// Everything that can happen: an event of an aggregate, with what names that aggregate.
    type DomainEvent;

    /// What the context asks of the outside: an external system or the clock.
    type Request;

    /// Why a command did not happen.
    type Rejection;

    /// Who can act in this context.
    type Actor;

    /// What an actor is told it still waits for: which process, where it stands, and what for.
    type Waiting;

    /// The context before anything happened.
    spec fn initial() -> Self;

    /// What holds between the steps of one command: every aggregate is consistent, and the list of
    /// the keys of each table that has one (`listed in`) holds every key of its table, each once
    /// (`listed_once`).
    spec fn steady(&self) -> bool;

    /// What holds after every command: the named invariants, joined.
    spec fn sound(&self) -> bool;

    /// The facts an external command carries about the rest of the context are true of it.
    spec fn truthful(&self, routed: &Self::External) -> bool;

    /// The kind of an external command: a `match` with one arm for each variant of `External`,
    /// giving the kind of the same name.
    spec fn external_kind(routed: &Self::External) -> Self::ExternalKind;

    /// One step: the context after the command's own decision and what happened, its one event
    /// or nothing, or why not.
    spec fn step(self, routed: Routed<Self::External, Self::Internal>) -> Result<
        (Self, Option<Self::DomainEvent>),
        Self::Rejection,
    >;

    /// The context after one thing that happened: its event applied to the aggregate it names, by
    /// that aggregate's `evolved`, and nothing else changed. A `match` with one arm for each
    /// table: `applied_in` for a table with a key, with `listed_after` for the list of its keys
    /// (`listed in`), and `evolved` for an aggregate alone. `Chained::step_is_what_happened`
    /// holds every step to it.
    spec fn applied(self, happened: Self::DomainEvent) -> Self;

    /// Everything the policy of one thing that happened issues, in order.
    spec fn reaction(happened: Self::DomainEvent) -> Seq<
        Then<Self::Internal, Self::External, Self::Request>,
    >;

    /// A measure that every command issued at once lowers, so that no chain of reactions is
    /// endless.
    spec fn weight(routed: Routed<Self::External, Self::Internal>) -> nat;

    /// Whether this actor may send this external command at all: the general permit, a `match`
    /// with one arm for each external command. It is the one place that says who may send what;
    /// `store::execute` checks it, through `Working::permits`, before anything else. A rule that
    /// depends on the aggregate is a decider's.
    spec fn permitted(actor: &Self::Actor, routed: &Self::External) -> bool;

    /// Whether this external command answers this request: a `match` with one arm for each
    /// request, which holds for the kinds of command its row of `requests` names after `answered
    /// by` and for no other, and for none where it says `nothing`. It is the one place that says
    /// what comes back from the outside; `store::answer` checks it, through `Working::answering`,
    /// before anything else, and refuses any other command under an answer's identifier. It
    /// speaks of the kind of command, not of its key.
    spec fn answers(request: Self::Request, routed: Self::External) -> bool;

    /// What the actor of an external command still waits for once the command is carried out, in
    /// the context it left: what the state of the aggregate the command was sent to waits for, in
    /// the context's one table of what each state waits for. `None` means everything it asked for
    /// is done.
    spec fn awaited(&self, routed: &Self::External) -> Option<Self::Waiting>;

    /// The requests that bring what the aggregate `happened` happened to waits for, as it stands
    /// in this context: where the table of what each state waits for names its state, the
    /// requests that row is asked by; nothing where its state waits for nothing, and nothing where
    /// no aggregate stands under its key. `Chained::waiting_is_asked_for` holds the policy of
    /// every event to send them, but those still open before the step.
    spec fn asked_for(&self, happened: Self::DomainEvent) -> Seq<Self::Request>;
}

/// A command of a bounded context with its key, a routed command: an external one, which may
/// start a chain, or an internal one, which only a reaction issues.
pub enum Routed<External, Internal> {
    External(External),
    Internal(Internal),
}

/// The routed commands of a bounded context.
pub type RoutedOf<B> = Routed<<B as BoundedContext>::External, <B as BoundedContext>::Internal>;

/// The facts a command carries are true of the context. An internal command carries none.
pub open spec fn true_of<B: BoundedContext>(context: B, routed: RoutedOf<B>) -> bool {
    match routed {
        Routed::External(external) => context.truthful(&external),
        Routed::Internal(_) => true,
    }
}

/// What one command did once everything it leads to at once was carried out.
pub ghost struct Carried<B: BoundedContext> {
    /// The context after the whole chain.
    pub context: B,
    /// Everything that happened, in order.
    pub happened: Seq<B::DomainEvent>,
    /// The requests to the outside, in order.
    pub outbox: Seq<B::Request>,
    /// The commands put off, each with its reason, in order.
    pub later: Seq<(B::External, Deferral)>,
}

/// One chain joined to the chain that ran inside it.
pub open spec fn joined<B: BoundedContext>(outer: Carried<B>, inner: Carried<B>) -> Carried<B> {
    Carried {
        context: inner.context,
        happened: outer.happened + inner.happened,
        outbox: outer.outbox + inner.outbox,
        later: outer.later + inner.later,
    }
}

/// A command carried out as one unit of work: its own step, then everything the policy of its
/// event issues at once, depth first and in order, each seeing the context the ones before it
/// left. A step gives one event or none; a chain gives several, one from each step.
///
/// A rejection anywhere rejects the whole command, but for an `Attempt`, which is then skipped.
pub open spec fn carried<B: BoundedContext>(context: B, routed: RoutedOf<B>) -> Result<
    Carried<B>,
    B::Rejection,
>
    decreases B::weight(routed), 1nat, 0nat,
{
    match context.step(routed) {
        Err(rejection) => Err(rejection),
        Ok(done) => match done.1 {
            None => Ok(begun(done)),
            Some(event) => after_thens(begun(done), B::reaction(event), B::weight(routed)),
        },
    }
}

/// What a step gives as happened, as the events of a chain: its one event, or none.
pub open spec fn events_in<E>(happened: Option<E>) -> Seq<E> {
    match happened {
        Some(event) => seq![event],
        None => seq![],
    }
}

/// The chain after each of `thens`, in order.
///
/// A command of weight not below the bound is skipped; `Chained::issued_commands_weigh_less` makes
/// that case impossible, and it is here only so that the definition ends.
pub open spec fn after_thens<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
) -> Result<Carried<B>, B::Rejection>
    decreases bound, 0nat, thens.len(),
{
    if thens.len() == 0 {
        Ok(so_far)
    } else {
        let rest = thens.drop_first();
        match thens.first() {
            Then::Now(routed) => if B::weight(Routed::Internal(routed)) < bound {
                match carried(so_far.context, Routed::Internal(routed)) {
                    Err(rejection) => Err(rejection),
                    Ok(inner) => after_thens(joined(so_far, inner), rest, bound),
                }
            } else {
                after_thens(so_far, rest, bound)
            },
            Then::Attempt(routed) => if B::weight(Routed::Internal(routed)) < bound {
                match carried(so_far.context, Routed::Internal(routed)) {
                    Err(_) => after_thens(so_far, rest, bound),
                    Ok(inner) => after_thens(joined(so_far, inner), rest, bound),
                }
            } else {
                after_thens(so_far, rest, bound)
            },
            Then::Outside(request) => after_thens(
                Carried { outbox: so_far.outbox.push(request), ..so_far },
                rest,
                bound,
            ),
            Then::Later(routed, why) => after_thens(
                Carried { later: so_far.later.push((routed, why)), ..so_far },
                rest,
                bound,
            ),
        }
    }
}

/// A command a reaction puts off is truthful in this context.
pub open spec fn fits<B: BoundedContext>(
    context: B,
    then: Then<B::Internal, B::External, B::Request>,
) -> bool {
    match then {
        Then::Later(routed, _) => context.truthful(&routed),
        Then::Now(_) | Then::Attempt(_) | Then::Outside(_) => true,
    }
}

/// A command a reaction issues to be carried out at once weighs less than the bound.
pub open spec fn lighter<B: BoundedContext>(
    then: Then<B::Internal, B::External, B::Request>,
    bound: nat,
) -> bool {
    match then {
        Then::Now(routed) | Then::Attempt(routed) => B::weight(Routed::Internal(routed)) < bound,
        Then::Outside(_) | Then::Later(_, _) => true,
    }
}

/// The commands of a context are carried out as chains that end and never meet an inconsistent
/// aggregate.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is a bounded context whose chains are not proved well formed",
    note = "`bounded_context!` writes `Chained` for the bounded context it names, from its `commands`, `waiting` and `policies`; `{Self}` has no `bounded_context!` block"
)]
pub trait Chained: BoundedContext {
    /// Every step leaves every aggregate consistent.
    proof fn step_keeps_steady(self, routed: RoutedOf<Self>)
        requires
            self.steady(),
            true_of(self, routed),
        ensures
            self.step(routed) matches Ok(done) ==> done.0.steady(),
    ;

    /// What happened gives the context back: the context after a step is the context before it
    /// with the step's event applied to the aggregate it names (`applied`), or the context as it
    /// was where nothing happened, and nothing else changed. An event of a command that creates
    /// its aggregate is applied to that aggregate's `initial()`, since its key is free. It holds
    /// in every context, sound or not, and it lifts to a whole command
    /// (`lemma_carried_is_replayed`) and to every history from the initial context
    /// (`lemma_reached_is_replayed`): a journal of what happened gives the context back.
    proof fn step_is_what_happened(self, routed: RoutedOf<Self>)
        ensures
            self.step(routed) matches Ok(done) ==> done.0 == match done.1 {
                Some(event) => self.applied(event),
                None => self,
            },
    ;

    /// A command a reaction puts off carries no fact about the context: facts enter only with a
    /// command an actor or the outside sends. A command carried out at once is internal and
    /// carries none by its type.
    proof fn put_off_commands_carry_no_facts(self, happened: Self::DomainEvent, index: int)
        requires
            0 <= index < Self::reaction(happened).len(),
        ensures
            fits(self, Self::reaction(happened)[index]),
    ;

    /// A command a reaction issues to be carried out at once weighs less than the command that led
    /// to it, so the reactions form no cycle.
    proof fn issued_commands_weigh_less(self, routed: RoutedOf<Self>, index: int)
        requires
            self.step(routed) is Ok,
            self.step(routed)->Ok_0.1 is Some,
            0 <= index < Self::reaction(self.step(routed)->Ok_0.1->Some_0).len(),
        ensures
            lighter::<Self>(
                Self::reaction(self.step(routed)->Ok_0.1->Some_0)[index],
                Self::weight(routed),
            ),
    ;

    /// An event that leaves its aggregate in a state that waits sends out what brings the
    /// answer: each request the table of what each state waits for names for the state the step
    /// left the aggregate in is among what the policy of that event sends out, whatever else it
    /// issues, unless the aggregate already waited for the same request before the step (the same
    /// request with the same arguments, `asked_for` read in the context before the step) and the
    /// command of the step is not one that answers it (`answers`; an internal command answers
    /// nothing). A request sent when the aggregate entered the state is still open until a command
    /// that answers it is carried out: the event of any other command leaves it open, so nothing
    /// needs to be asked again; the event of a command that answers closes it, so a state that
    /// still waits asks again (a failed payment that leaves an order open). Before a command that
    /// creates its aggregate, `asked_for` gives nothing, so its event sends every request. So no
    /// process waits for something nobody was asked for.
    proof fn waiting_is_asked_for(self, routed: RoutedOf<Self>, at: int)
        requires
            self.step(routed) is Ok,
            self.step(routed)->Ok_0.1 is Some,
            0 <= at < self.step(routed)->Ok_0.0.asked_for(self.step(routed)->Ok_0.1->Some_0).len(),
        ensures
            sends::<Self>(
                Self::reaction(self.step(routed)->Ok_0.1->Some_0),
                self.step(routed)->Ok_0.0.asked_for(self.step(routed)->Ok_0.1->Some_0)[at],
            ) || (self.asked_for(self.step(routed)->Ok_0.1->Some_0).contains(
                self.step(routed)->Ok_0.0.asked_for(self.step(routed)->Ok_0.1->Some_0)[at],
            ) && !(routed matches Routed::External(sent) && Self::answers(
                self.step(routed)->Ok_0.0.asked_for(self.step(routed)->Ok_0.1->Some_0)[at],
                sent,
            ))),
    ;
}

/// Whether `thens` sends `request` out: one of them is `Then::Outside(request)`.
pub open spec fn sends<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    request: B::Request,
) -> bool
    decreases thens.len(),
{
    thens.len() > 0 && (thens.first() == Then::<B::Internal, B::External, B::Request>::Outside(
        request,
    ) || sends::<B>(thens.drop_first(), request))
}

/// Every truthful step keeps `holds`.
spec fn steps_keep<B: BoundedContext>(holds: spec_fn(B) -> bool) -> bool {
    forall|context: B, routed: RoutedOf<B>|
        holds(context) && true_of(context, routed) ==> (#[trigger] context.step(routed) matches Ok(
            done,
        ) ==> holds(done.0))
}

/// What every truthful step keeps, a whole command keeps.
proof fn lemma_carried_keeps<B: Chained>(holds: spec_fn(B) -> bool, context: B, routed: RoutedOf<B>)
    requires
        steps_keep::<B>(holds),
        holds(context),
        true_of(context, routed),
    ensures
        carried(context, routed) matches Ok(done) ==> holds(done.context),
    decreases B::weight(routed), 1nat, 0nat,
{
    if let Ok(done) = context.step(routed) {
        if let Some(event) = done.1 {
            lemma_after_thens_keeps::<B>(holds, begun(done), B::reaction(event), B::weight(routed));
        }
    }
}

proof fn lemma_after_thens_keeps<B: Chained>(
    holds: spec_fn(B) -> bool,
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
)
    requires
        steps_keep::<B>(holds),
        holds(so_far.context),
    ensures
        after_thens(so_far, thens, bound) matches Ok(done) ==> holds(done.context),
    decreases bound, 0nat, thens.len(),
{
    if thens.len() > 0 {
        let rest = thens.drop_first();
        match thens.first() {
            Then::Now(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    lemma_carried_keeps::<B>(holds, so_far.context, Routed::Internal(routed));
                    if let Ok(inner) = carried(so_far.context, Routed::Internal(routed)) {
                        lemma_after_thens_keeps::<B>(holds, joined(so_far, inner), rest, bound);
                    }
                } else {
                    lemma_after_thens_keeps::<B>(holds, so_far, rest, bound);
                }
            },
            Then::Attempt(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    lemma_carried_keeps::<B>(holds, so_far.context, Routed::Internal(routed));
                    match carried(so_far.context, Routed::Internal(routed)) {
                        Ok(inner) => {
                            lemma_after_thens_keeps::<B>(holds, joined(so_far, inner), rest, bound);
                        },
                        Err(_) => {
                            lemma_after_thens_keeps::<B>(holds, so_far, rest, bound);
                        },
                    }
                } else {
                    lemma_after_thens_keeps::<B>(holds, so_far, rest, bound);
                }
            },
            Then::Outside(request) => {
                lemma_after_thens_keeps::<B>(
                    holds,
                    Carried { outbox: so_far.outbox.push(request), ..so_far },
                    rest,
                    bound,
                );
            },
            Then::Later(routed, why) => {
                lemma_after_thens_keeps::<B>(
                    holds,
                    Carried { later: so_far.later.push((routed, why)), ..so_far },
                    rest,
                    bound,
                );
            },
        }
    }
}

/// That nothing happened is told apart from done: a command carried out has no event exactly where
/// its own step decides nothing (`Ok((_, None))`: a late or a repeated answer, say), and then its
/// chain is the context as it was, with nothing sent out and nothing put off. `work::carry` gives
/// the chain's events as code, so whoever carries a command out reads "nothing happened" as its
/// events empty, and "done" as at least one.
pub proof fn lemma_nothing_happened<B: Chained>(context: B, routed: RoutedOf<B>)
    ensures
        carried(context, routed) matches Ok(done) ==> ((done.happened.len() == 0) == (context.step(
            routed,
        )->Ok_0.1 is None)),
        context.step(routed) matches Ok(done) && done.1 is None ==> carried(context, routed)
            == Ok::<Carried<B>, B::Rejection>(
            Carried { context, happened: Seq::empty(), outbox: Seq::empty(), later: Seq::empty() },
        ),
{
    context.step_is_what_happened(routed);
    if let Ok(done) = context.step(routed) {
        if let Some(event) = done.1 {
            lemma_after_thens_grows::<B>(begun(done), B::reaction(event), B::weight(routed));
        } else {
            assert(begun(done) == Carried::<B> {
                context,
                happened: Seq::empty(),
                outbox: Seq::empty(),
                later: Seq::empty(),
            });
        }
    }
}

/// A chain only adds events: whatever the things an event issues do, the events so far stay at the
/// head of the chain's.
proof fn lemma_after_thens_grows<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
)
    ensures
        after_thens(so_far, thens, bound) matches Ok(done) ==> done.happened.len()
            >= so_far.happened.len(),
    decreases thens.len(),
{
    if thens.len() > 0 {
        let rest = thens.drop_first();
        match thens.first() {
            Then::Now(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    if let Ok(inner) = carried(so_far.context, Routed::Internal(routed)) {
                        lemma_after_thens_grows::<B>(joined(so_far, inner), rest, bound);
                    }
                } else {
                    lemma_after_thens_grows::<B>(so_far, rest, bound);
                }
            },
            Then::Attempt(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    match carried(so_far.context, Routed::Internal(routed)) {
                        Ok(inner) => {
                            lemma_after_thens_grows::<B>(joined(so_far, inner), rest, bound);
                        },
                        Err(_) => {
                            lemma_after_thens_grows::<B>(so_far, rest, bound);
                        },
                    }
                } else {
                    lemma_after_thens_grows::<B>(so_far, rest, bound);
                }
            },
            Then::Outside(request) => {
                lemma_after_thens_grows::<B>(
                    Carried { outbox: so_far.outbox.push(request), ..so_far },
                    rest,
                    bound,
                );
            },
            Then::Later(routed, why) => {
                lemma_after_thens_grows::<B>(
                    Carried { later: so_far.later.push((routed, why)), ..so_far },
                    rest,
                    bound,
                );
            },
        }
    }
}

/// A command carried out leaves every aggregate consistent, whatever it does to the invariants in
/// between.
pub proof fn lemma_carried_is_steady<B: Chained>(context: B, routed: RoutedOf<B>)
    requires
        context.steady(),
        true_of(context, routed),
    ensures
        carried(context, routed) matches Ok(done) ==> done.context.steady(),
{
    let holds = |context: B| context.steady();
    assert forall|context: B, routed: RoutedOf<B>|
        holds(context) && true_of(context, routed) implies (#[trigger] context.step(
        routed,
    ) matches Ok(done) ==> holds(done.0)) by {
        context.step_keeps_steady(routed);
    }
    lemma_carried_keeps::<B>(holds, context, routed);
}

/// The context after `happened`, each event applied in order (`BoundedContext::applied`).
pub open spec fn replayed<B: BoundedContext>(context: B, happened: Seq<B::DomainEvent>) -> B
    decreases happened.len(),
{
    if happened.len() == 0 {
        context
    } else {
        replayed(context.applied(happened.first()), happened.drop_first())
    }
}

/// Two stretches of what happened, replayed one after the other, are both replayed at once.
pub proof fn lemma_replayed_joined<B: BoundedContext>(
    context: B,
    first: Seq<B::DomainEvent>,
    second: Seq<B::DomainEvent>,
)
    ensures
        replayed(context, first + second) == replayed(replayed(context, first), second),
    decreases first.len(),
{
    if first.len() == 0 {
        assert(first + second =~= second);
    } else {
        assert((first + second).first() == first.first());
        assert((first + second).drop_first() =~= first.drop_first() + second);
        lemma_replayed_joined::<B>(context.applied(first.first()), first.drop_first(), second);
    }
}

/// What happened in a whole command gives the context back: the context after the command, with
/// everything its policies issue at once, is the context before it with everything that happened
/// applied in order.
pub proof fn lemma_carried_is_replayed<B: Chained>(context: B, routed: RoutedOf<B>)
    ensures
        carried(context, routed) matches Ok(done) ==> done.context == replayed(
            context,
            done.happened,
        ),
    decreases B::weight(routed), 1nat, 0nat,
{
    context.step_is_what_happened(routed);
    if let Ok(done) = context.step(routed) {
        match done.1 {
            None => {},
            Some(event) => {
                assert(seq![event].first() == event);
                assert(replayed(context.applied(event), seq![event].drop_first())
                    == context.applied(event));
                lemma_after_thens_replayed::<B>(
                    context,
                    begun(done),
                    B::reaction(event),
                    B::weight(routed),
                );
            },
        }
    }
}

/// The chain after `thens` is still `start` with what happened replayed.
proof fn lemma_after_thens_replayed<B: Chained>(
    start: B,
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
)
    requires
        so_far.context == replayed(start, so_far.happened),
    ensures
        after_thens(so_far, thens, bound) matches Ok(done) ==> done.context == replayed(
            start,
            done.happened,
        ),
    decreases bound, 0nat, thens.len(),
{
    if thens.len() > 0 {
        let rest = thens.drop_first();
        match thens.first() {
            Then::Now(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    lemma_carried_is_replayed::<B>(so_far.context, Routed::Internal(routed));
                    if let Ok(inner) = carried(so_far.context, Routed::Internal(routed)) {
                        lemma_replayed_joined::<B>(start, so_far.happened, inner.happened);
                        lemma_after_thens_replayed::<B>(start, joined(so_far, inner), rest, bound);
                    }
                } else {
                    lemma_after_thens_replayed::<B>(start, so_far, rest, bound);
                }
            },
            Then::Attempt(routed) => {
                if B::weight(Routed::Internal(routed)) < bound {
                    lemma_carried_is_replayed::<B>(so_far.context, Routed::Internal(routed));
                    match carried(so_far.context, Routed::Internal(routed)) {
                        Ok(inner) => {
                            lemma_replayed_joined::<B>(start, so_far.happened, inner.happened);
                            lemma_after_thens_replayed::<B>(
                                start,
                                joined(so_far, inner),
                                rest,
                                bound,
                            );
                        },
                        Err(_) => {
                            lemma_after_thens_replayed::<B>(start, so_far, rest, bound);
                        },
                    }
                } else {
                    lemma_after_thens_replayed::<B>(start, so_far, rest, bound);
                }
            },
            Then::Outside(request) => {
                lemma_after_thens_replayed::<B>(
                    start,
                    Carried { outbox: so_far.outbox.push(request), ..so_far },
                    rest,
                    bound,
                );
            },
            Then::Later(routed, why) => {
                lemma_after_thens_replayed::<B>(
                    start,
                    Carried { later: so_far.later.push((routed, why)), ..so_far },
                    rest,
                    bound,
                );
            },
        }
    }
}

/// The chain of a command once its own step is done: the context the step left and what happened
/// in it, with nothing sent out or put off yet. `carried` starts every command so.
pub open spec fn begun<B: BoundedContext>(done: (B, Option<B::DomainEvent>)) -> Carried<B> {
    Carried {
        context: done.0,
        happened: events_in(done.1),
        outbox: Seq::empty(),
        later: Seq::empty(),
    }
}

/// One link of a chain: one thing the policy of an event issues, carried out on the chain so far.
/// A command carried out at once is joined to the chain with everything it leads to, and its
/// rejection rejects the chain; an attempt is joined where it is carried out and leaves no trace
/// where it is rejected; a request is sent out, and a command put off is put off.
pub open spec fn link<B: BoundedContext>(
    so_far: Carried<B>,
    then: Then<B::Internal, B::External, B::Request>,
) -> Result<Carried<B>, B::Rejection> {
    match then {
        Then::Now(routed) => match carried(so_far.context, Routed::Internal(routed)) {
            Err(rejection) => Err(rejection),
            Ok(inner) => Ok(joined(so_far, inner)),
        },
        Then::Attempt(routed) => match carried(so_far.context, Routed::Internal(routed)) {
            Err(_) => Ok(so_far),
            Ok(inner) => Ok(joined(so_far, inner)),
        },
        Then::Outside(request) => Ok(Carried { outbox: so_far.outbox + seq![request], ..so_far }),
        Then::Later(routed, why) => Ok(
            Carried { later: so_far.later + seq![(routed, why)], ..so_far },
        ),
    }
}

/// The links of `thens`, in order, each on the chain the link before it left; the first rejection
/// rejects them all.
pub open spec fn linked<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
) -> Result<Carried<B>, B::Rejection>
    decreases thens.len(),
{
    if thens.len() == 0 {
        Ok(so_far)
    } else {
        match link(so_far, thens.first()) {
            Err(rejection) => Err(rejection),
            Ok(next) => linked(next, thens.drop_first()),
        }
    }
}

/// A command carried out is its own step, then the links the policy of its event issues, in order
/// (`linked`, read by place as `linked_from`); a command its step rejects is rejected, and one
/// whose step gives no event is its step alone. The argument that a chain ends is made once, in
/// `carried`: each command carried out at once weighs less than the one that led to it
/// (`Chained::issued_commands_weigh_less`), so the links, which carry each such command out by
/// `carried`, need no bound. With `lemma_link`, a proof walks a chain of any shape one link at a
/// time. It needs no guard.
pub proof fn lemma_carried_reacts<B: Chained>(context: B, routed: RoutedOf<B>)
    ensures
        carried(context, routed) == match context.step(routed) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok((after, None)) => Ok(begun::<B>((after, None))),
            Ok((after, Some(event))) => linked(
                begun::<B>((after, Some(event))),
                B::reaction(event),
            ),
        },
        carried(context, routed) == match context.step(routed) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok((after, None)) => Ok(begun::<B>((after, None))),
            Ok((after, Some(event))) => linked_from(
                begun::<B>((after, Some(event))),
                B::reaction(event),
                0,
            ),
        },
{
    if let Ok(done) = context.step(routed) {
        if let Some(event) = done.1 {
            assert forall|index: int| 0 <= index < B::reaction(event).len() implies lighter::<B>(
                #[trigger] B::reaction(event)[index],
                B::weight(routed),
            ) by {
                context.issued_commands_weigh_less(routed, index);
            }
            lemma_after_thens_links::<B>(begun(done), B::reaction(event), B::weight(routed));
            lemma_linked_from::<B>(begun(done), B::reaction(event));
        }
    }
}

/// The chain after `thens`, with a bound none of them reaches, is their links.
proof fn lemma_after_thens_links<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
)
    requires
        forall|index: int|
            0 <= index < thens.len() ==> lighter::<B>(#[trigger] thens[index], bound),
    ensures
        after_thens(so_far, thens, bound) == linked(so_far, thens),
    decreases thens.len(),
{
    if thens.len() > 0 {
        let rest = thens.drop_first();
        assert(lighter::<B>(thens[0], bound));
        assert(thens.first() == thens[0]);
        assert forall|index: int| 0 <= index < rest.len() implies lighter::<B>(
            #[trigger] rest[index],
            bound,
        ) by {
            assert(rest[index] == thens[index + 1]);
            assert(lighter::<B>(thens[index + 1], bound));
        }
        match thens.first() {
            Then::Outside(request) => {
                assert(so_far.outbox.push(request) =~= so_far.outbox + seq![request]);
            },
            Then::Later(routed, why) => {
                assert(so_far.later.push((routed, why)) =~= so_far.later + seq![(routed, why)]);
            },
            Then::Now(_) | Then::Attempt(_) => {},
        }
        if let Ok(next) = link(so_far, thens.first()) {
            lemma_after_thens_links::<B>(next, rest, bound);
        }
    }
}

/// The links of `thens` from the one at `at` on, each on the chain the link before it left; the
/// first rejection rejects them all. It is `linked` of what is left of `thens` (`lemma_linked_from`),
/// read by its place, so that a proof walks it without taking `thens` apart. Closed: `lemma_link`
/// says what it is, one link at a time.
pub closed spec fn linked_from<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
) -> Result<Carried<B>, B::Rejection>
    decreases thens.len() - at,
{
    if at < 0 || at >= thens.len() {
        Ok(so_far)
    } else {
        match link(so_far, thens[at]) {
            Err(rejection) => Err(rejection),
            Ok(next) => linked_from(next, thens, at + 1),
        }
    }
}

/// The links of `thens` are the links from the first of them on.
proof fn lemma_linked_from<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
)
    ensures
        linked(so_far, thens) == linked_from(so_far, thens, 0),
{
    lemma_linked_from_at::<B>(so_far, thens, 0);
    assert(thens.skip(0) =~= thens);
}

/// The links of what is left of `thens` from `at` on are the links from `at` on.
proof fn lemma_linked_from_at<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
)
    requires
        0 <= at <= thens.len(),
    ensures
        linked(so_far, thens.skip(at)) == linked_from(so_far, thens, at),
    decreases thens.len() - at,
{
    if at == thens.len() {
        assert(thens.skip(at).len() == 0);
    } else {
        assert(thens.skip(at).first() == thens[at]);
        assert(thens.skip(at).drop_first() =~= thens.skip(at + 1));
        if let Ok(next) = link(so_far, thens[at]) {
            lemma_linked_from_at::<B>(next, thens, at + 1);
        }
    }
}

/// A link of a chain: the links of `thens` from `at` on are the link of the thing at `at`, then
/// the links from the next on, on the chain it leaves, or the rejection of that link; from the
/// last, the link alone. The lemma hands back what the link gives (`next`), and names the chain
/// it leaves (`linked_at`), so that a proof walks a chain one link at a time, from the first
/// (`lemma_carried_reacts`) to the last. It needs no guard: it says what holds whether the link is
/// carried out or rejected.
pub proof fn lemma_link<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
) -> (next: Result<Carried<B>, B::Rejection>)
    requires
        0 <= at < thens.len(),
    ensures
        next == link(so_far, thens[at]),
        linked_from(so_far, thens, at) == match next {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok(after) => linked_from(after, thens, at + 1),
        },
        at + 1 == thens.len() ==> linked_from(so_far, thens, at) == next,
        next matches Ok(after) ==> linked_at(so_far, thens, at) == after,
{
    reveal_with_fuel(linked_from, 2);
    link(so_far, thens[at])
}

/// The chain the link of the thing at `at` of `thens` leaves on `so_far`, where it is carried
/// out; `so_far` where it is rejected or past the last. Closed, so that a proof names the chain
/// after each link without Verus reading a link that is not there; `lemma_link` says what it is.
pub closed spec fn linked_at<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
) -> Carried<B> {
    if 0 <= at < thens.len() {
        match link(so_far, thens[at]) {
            Ok(after) => after,
            Err(_) => so_far,
        }
    } else {
        so_far
    }
}

/// Nothing in `thens` is carried out at once.
pub open spec fn nothing_now<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
) -> bool {
    forall|index: int|
        0 <= index < thens.len() ==> (#[trigger] thens[index] is Outside || thens[index] is Later)
}

/// A command whose event leads to nothing at once is its one step; a command its step rejects is
/// rejected. It needs no guard: where the step rejects the command, or gives no event, it asks
/// nothing.
pub proof fn lemma_quiet_command<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    requires
        context.step(routed) matches Ok((_, Some(event))) ==> nothing_now::<B>(B::reaction(event)),
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok(done) => carried(context, routed) matches Ok(whole) && whole.context == done.0
                && whole.happened == events_in(done.1),
        },
{
    lemma_quiet_or_rejected::<B>(context, routed);
}

/// The first thing `thens` issues is `next`, carried out at once, and nothing after it is carried
/// out at once or attempted: a row of `policies` that writes its one command at once first.
pub open spec fn leads_with<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    next: B::Internal,
) -> bool {
    &&& thens.len() > 0
    &&& thens[0] == Then::<B::Internal, B::External, B::Request>::Now(next)
    &&& forall|index: int|
        1 <= index < thens.len() ==> (#[trigger] thens[index] is Outside || thens[index] is Later)
}

/// A link of a chain: where the event of a command issues one command at once, first in its row
/// (`leads_with`), the whole command is its own step, then that one command's chain, with what
/// the rest of the row sends out and puts off after it, in order; a rejection of that one command
/// rejects the whole command, and a command its step rejects is rejected. It needs no guard:
/// where the step rejects the command it asks nothing.
///
/// A proof that a chain keeps the invariants walks it link by link with this lemma, from the last
/// command back to the first, and checks the invariants once, on the context the last command
/// leaves. A row whose one command at once is not written first is walked with
/// `lemma_carried_reacts` and `lemma_link`, as a row that issues several is. Together with
/// `lemma_quiet_or_rejected` for the last command of a chain, it gives everything a chain does
/// from the steps and the reactions of a concrete context, without unfolding `carried`.
pub proof fn lemma_one_command_follows<B: BoundedContext>(
    context: B,
    routed: RoutedOf<B>,
    next: B::Internal,
)
    requires
        context.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& leads_with::<B>(B::reaction(done.1->Some_0), next)
            &&& B::weight(Routed::Internal(next)) < B::weight(routed)
        },
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok(done) => match carried(done.0, Routed::Internal(next)) {
                Ok(inner) => carried(context, routed) == Ok::<Carried<B>, B::Rejection>(
                    Carried {
                        context: inner.context,
                        happened: seq![done.1->Some_0] + inner.happened,
                        outbox: inner.outbox + requests_in::<B>(
                            B::reaction(done.1->Some_0).skip(1),
                        ),
                        later: inner.later + put_off_in::<B>(B::reaction(done.1->Some_0).skip(1)),
                    },
                ),
                Err(rejection) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(
                    rejection,
                ),
            },
        },
{
    if let Ok(done) = context.step(routed) {
        let thens = B::reaction(done.1->Some_0);
        let start = begun::<B>(done);
        let rest = thens.drop_first();
        assert(thens.first() == thens[0]);
        assert(thens.skip(1) =~= rest);
        if let Ok(inner) = carried(done.0, Routed::Internal(next)) {
            assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k] is Outside
                || rest[k] is Later) by {
                assert(rest[k] == thens[k + 1]);
            }
            let joined = joined(start, inner);
            lemma_quiet_thens_give::<B>(joined, rest, B::weight(routed));
            assert(joined.outbox + requests_in::<B>(rest) =~= inner.outbox + requests_in::<B>(
                rest,
            ));
            assert(joined.later + put_off_in::<B>(rest) =~= inner.later + put_off_in::<B>(rest));
        }
    }
}

/// The requests among `thens`, in order.
pub open spec fn requests_in<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
) -> Seq<B::Request>
    decreases thens.len(),
{
    if thens.len() == 0 {
        seq![]
    } else {
        match thens.first() {
            Then::Outside(request) => seq![request] + requests_in::<B>(thens.drop_first()),
            Then::Now(_) | Then::Attempt(_) | Then::Later(_, _) => requests_in::<B>(
                thens.drop_first(),
            ),
        }
    }
}

/// The commands put off among `thens`, each with its reason, in order.
pub open spec fn put_off_in<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
) -> Seq<(B::External, Deferral)>
    decreases thens.len(),
{
    if thens.len() == 0 {
        seq![]
    } else {
        match thens.first() {
            Then::Later(routed, why) => seq![(routed, why)] + put_off_in::<B>(thens.drop_first()),
            Then::Now(_) | Then::Attempt(_) | Then::Outside(_) => put_off_in::<B>(
                thens.drop_first(),
            ),
        }
    }
}

/// What a command gives where its event leads to nothing at once: its one step, with what the
/// policy of its event sends out and puts off, in order; and its rejection where its step rejects
/// it. It needs no guard: it says nothing of a command whose event leads to something at once,
/// which is a level of its own (`lemma_carried_reacts`).
pub proof fn lemma_quiet_or_rejected<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok((after, None)) => carried(context, routed) == Ok::<Carried<B>, B::Rejection>(
                Carried { context: after, happened: seq![], outbox: seq![], later: seq![] },
            ),
            Ok((after, Some(event))) => nothing_now::<B>(B::reaction(event)) ==> carried(
                context,
                routed,
            ) == Ok::<Carried<B>, B::Rejection>(
                Carried {
                    context: after,
                    happened: seq![event],
                    outbox: requests_in::<B>(B::reaction(event)),
                    later: put_off_in::<B>(B::reaction(event)),
                },
            ),
        },
{
    if let Ok(done) = context.step(routed) {
        if let Some(event) = done.1 {
            if nothing_now::<B>(B::reaction(event)) {
                let start = begun::<B>(done);
                let thens = B::reaction(event);
                lemma_quiet_thens_give::<B>(start, thens, B::weight(routed));
                assert(start.outbox + requests_in::<B>(thens) =~= requests_in::<B>(thens));
                assert(start.later + put_off_in::<B>(thens) =~= put_off_in::<B>(thens));
            }
        }
    }
}

/// The chain after `thens`, none of which is carried out at once.
proof fn lemma_quiet_thens_give<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    bound: nat,
)
    requires
        nothing_now::<B>(thens),
    ensures
        after_thens(so_far, thens, bound) == Ok::<Carried<B>, B::Rejection>(
            Carried {
                outbox: so_far.outbox + requests_in::<B>(thens),
                later: so_far.later + put_off_in::<B>(thens),
                ..so_far
            },
        ),
    decreases thens.len(),
{
    if thens.len() == 0 {
        assert(so_far.outbox + requests_in::<B>(thens) =~= so_far.outbox);
        assert(so_far.later + put_off_in::<B>(thens) =~= so_far.later);
    } else {
        let rest = thens.drop_first();
        assert forall|index: int| 0 <= index < rest.len() implies (#[trigger] rest[index] is Outside
            || rest[index] is Later) by {
            assert(rest[index] == thens[index + 1]);
        }
        assert(thens[0] is Outside || thens[0] is Later);
        match thens.first() {
            Then::Now(_) | Then::Attempt(_) => {},
            Then::Outside(request) => {
                let next = Carried { outbox: so_far.outbox.push(request), ..so_far };
                lemma_quiet_thens_give::<B>(next, rest, bound);
                assert(next.outbox + requests_in::<B>(rest) =~= so_far.outbox + requests_in::<B>(
                    thens,
                ));
                assert(so_far.later + put_off_in::<B>(rest) =~= so_far.later + put_off_in::<B>(
                    thens,
                ));
            },
            Then::Later(routed, why) => {
                let next = Carried { later: so_far.later.push((routed, why)), ..so_far };
                lemma_quiet_thens_give::<B>(next, rest, bound);
                assert(so_far.outbox + requests_in::<B>(rest) =~= so_far.outbox + requests_in::<B>(
                    thens,
                ));
                assert(next.later + put_off_in::<B>(rest) =~= so_far.later + put_off_in::<B>(
                    thens,
                ));
            },
        }
    }
}

/// One command of a fan carried out on the chain so far: its one step, with what the policy of its
/// event sends out and puts off; its rejection, or one before it, rejects the fan.
pub open spec fn fanned_one<B: BoundedContext>(
    so_far: Result<Carried<B>, B::Rejection>,
    routed: B::Internal,
) -> Result<Carried<B>, B::Rejection> {
    match so_far {
        Err(rejection) => Err(rejection),
        Ok(chain) => match chain.context.step(Routed::Internal(routed)) {
            Err(rejection) => Err(rejection),
            Ok((after, None)) => Ok(Carried { context: after, ..chain }),
            Ok((after, Some(event))) => Ok(
                Carried {
                    context: after,
                    happened: chain.happened.push(event),
                    outbox: chain.outbox + requests_in::<B>(B::reaction(event)),
                    later: chain.later + put_off_in::<B>(B::reaction(event)),
                },
            ),
        },
    }
}

/// A command for each of `elements`, carried out at once on the chain so far, in their order: the
/// fold of their steps (`Seq::fold_left`), each one step that leaves the context the next meets,
/// adds its event to what happened, and adds what the policy of its event sends out and puts off;
/// the first rejection rejects them all. What a row of `policies` that issues a command for each
/// element of a list and nothing else (`each .., |..| now ..`) does, where no event of that command
/// issues anything at once (`lemma_each_command_follows`); `linked_each` is the fold of whole
/// chains, for any row.
pub open spec fn fanned<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
) -> Result<Carried<B>, B::Rejection> {
    elements.fold_left(
        Ok(so_far),
        |chain: Result<Carried<B>, B::Rejection>, element: T| fanned_one::<B>(chain, each(element)),
    )
}

/// A command carried out at once for each of `elements`, in their order: what the reaction of an
/// event is where its row of `policies` issues a command for each element of a list it carries
/// and nothing else (`each .., |..| now ..`).
pub open spec fn each_now<B: BoundedContext, T>(
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
) -> Seq<Then<B::Internal, B::External, B::Request>> {
    elements.map_values(
        |element: T| Then::<B::Internal, B::External, B::Request>::Now(each(element)),
    )
}

/// The links of two stretches of things issued, one after the other: the links of the first, then
/// those of the second on the chain the first leaves. A row of `policies` written in stretches,
/// fixed things and a thing for each element of a list, is walked one stretch at a time.
pub proof fn lemma_linked_joined<B: BoundedContext>(
    so_far: Carried<B>,
    first: Seq<Then<B::Internal, B::External, B::Request>>,
    second: Seq<Then<B::Internal, B::External, B::Request>>,
)
    ensures
        linked(so_far, first + second) == match linked(so_far, first) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok(after) => linked(after, second),
        },
    decreases first.len(),
{
    if first.len() == 0 {
        assert(first + second =~= second);
    } else {
        assert((first + second).first() == first.first());
        assert((first + second).drop_first() =~= first.drop_first() + second);
        if let Ok(next) = link(so_far, first.first()) {
            lemma_linked_joined::<B>(next, first.drop_first(), second);
        }
    }
}

/// A command of weight 0 issues nothing at once: whatever its event, its policy only sends out and
/// puts off (`Chained::issued_commands_weigh_less`).
proof fn lemma_weightless_is_quiet<B: Chained>(context: B, routed: RoutedOf<B>)
    requires
        B::weight(routed) == 0,
    ensures
        context.step(routed) matches Ok((_, Some(event))) ==> nothing_now::<B>(B::reaction(event)),
{
    if let Ok((_, Some(event))) = context.step(routed) {
        assert forall|index: int| 0 <= index < B::reaction(event).len() implies (
        #[trigger] B::reaction(event)[index] is Outside || B::reaction(event)[index] is Later) by {
            context.issued_commands_weigh_less(routed, index);
        }
    }
}

/// The links of a command at once for each of `elements`, each of weight 0, are their fold.
proof fn lemma_linked_fan<B: Chained, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
)
    requires
        forall|at: int|
            0 <= at < elements.len() ==> B::weight(Routed::Internal(each(#[trigger] elements[at])))
                == 0,
    ensures
        linked(so_far, each_now::<B, T>(elements, each)) == fanned(so_far, elements, each),
    decreases elements.len(),
{
    reveal_with_fuel(linked, 2);
    if elements.len() == 0 {
        assert(each_now::<B, T>(elements, each) =~= Seq::<
            Then<B::Internal, B::External, B::Request>,
        >::empty());
    } else {
        let rest = elements.drop_last();
        let last = elements.last();
        assert forall|at: int| 0 <= at < rest.len() implies B::weight(
            Routed::Internal(each(#[trigger] rest[at])),
        ) == 0 by {
            assert(rest[at] == elements[at]);
            assert(B::weight(Routed::Internal(each(elements[at]))) == 0);
        }
        lemma_linked_fan::<B, T>(so_far, rest, each);
        let one = seq![Then::<B::Internal, B::External, B::Request>::Now(each(last))];
        assert(each_now::<B, T>(elements, each) =~= each_now::<B, T>(rest, each) + one);
        lemma_linked_joined::<B>(so_far, each_now::<B, T>(rest, each), one);
        if let Ok(after) = fanned(so_far, rest, each) {
            let routed = Routed::<B::External, B::Internal>::Internal(each(last));
            assert(B::weight(routed) == 0) by {
                assert(elements[elements.len() - 1] == last);
            }
            lemma_weightless_is_quiet::<B>(after.context, routed);
            lemma_quiet_or_rejected::<B>(after.context, routed);
            assert(one.first() == Then::<B::Internal, B::External, B::Request>::Now(each(last)));
            assert(one.drop_first() =~= Seq::<Then<B::Internal, B::External, B::Request>>::empty());
            if let Ok(inner) = carried(after.context, routed) {
                let joined = joined(after, inner);
                match after.context.step(routed) {
                    Ok((_, None)) => {
                        assert(joined.happened =~= after.happened);
                        assert(joined.outbox =~= after.outbox);
                        assert(joined.later =~= after.later);
                    },
                    Ok((_, Some(event))) => {
                        assert(joined.happened =~= after.happened.push(event));
                    },
                    Err(_) => {},
                }
            }
        }
    }
}

/// A link of a chain: where the event of a command issues one command at once for each element of
/// a list it carries and nothing else (`each .., |..| now ..`, whose reaction is `elements` mapped to those
/// commands), each command of weight 0, so that none of their events issues anything at once, the
/// whole command is its own step, then the fold of their steps over the elements, in order
/// (`fanned`): the context each leaves is the one the next meets, and what happened, the outbox
/// and what is put off are the step's event, then each command's event and what the policy of
/// that event sends out and puts off, in order; a rejection of one of them rejects the whole
/// command, and a command its step rejects is rejected. It needs no guard: where the step rejects
/// the command it asks nothing.
///
/// A proof that such a chain keeps the invariants takes the fold apart with `lemma_fanned_keeps`,
/// one element at a time, and reads the elements of the list with `List::lemma_all_is_every` and
/// a sum over them with `List::lemma_sum_is_fold`.
pub proof fn lemma_each_command_follows<B: Chained, T>(
    context: B,
    routed: RoutedOf<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
)
    requires
        context.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& B::reaction(done.1->Some_0) == each_now::<B, T>(elements, each)
            &&& forall|at: int|
                0 <= at < elements.len() ==> B::weight(
                    Routed::Internal(each(#[trigger] elements[at])),
                ) == 0
        },
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok(done) => carried(context, routed) == fanned(begun::<B>(done), elements, each),
        },
{
    lemma_carried_reacts::<B>(context, routed);
    if let Ok(done) = context.step(routed) {
        lemma_linked_fan::<B, T>(begun(done), elements, each);
    }
}

/// What holds of the context after the first `at` commands of a fan, and holds before the first,
/// holds after them all, and none of them is rejected: the induction over the elements a proof of a
/// fan makes, made once. `holds(context, at)` says what holds once the commands of the elements
/// before `at` are carried out; the step of the command of the element at `at`, from a context
/// where it holds for `at`, is carried out and leaves a context where it holds for `at + 1`.
pub proof fn lemma_fanned_keeps<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
    holds: spec_fn(B, int) -> bool,
)
    requires
        holds(so_far.context, 0),
        forall|context: B, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) ==> (context.step(
                Routed::Internal(each(elements[at])),
            ) matches Ok(done) && holds(done.0, at + 1)),
    ensures
        fanned(so_far, elements, each) matches Ok(done) && holds(
            done.context,
            elements.len() as int,
        ),
{
    lemma_fanned_up_to::<B, T>(so_far, elements, each, holds, elements.len() as int);
    assert(elements.take(elements.len() as int) =~= elements);
}

/// What holds of the context after the first `at` commands of a fan, and holds before the first,
/// holds after them all wherever the fan is carried out: `lemma_fanned_keeps` where a step may be
/// rejected, for the first part of `Sound::command_keeps_sound` (the context a command leaves, if
/// it is carried out). `holds(context, at)` says what holds once the commands of the elements
/// before `at` are carried out; each step of the command of the element at `at` that is carried
/// out from a context where it holds for `at` leaves a context where it holds for `at + 1`.
pub proof fn lemma_fanned_keeps_where_carried<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
    holds: spec_fn(B, int) -> bool,
)
    requires
        holds(so_far.context, 0),
        forall|context: B, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) ==> (context.step(
                Routed::Internal(each(elements[at])),
            ) matches Ok(done) ==> holds(done.0, at + 1)),
    ensures
        fanned(so_far, elements, each) matches Ok(done) ==> holds(
            done.context,
            elements.len() as int,
        ),
{
    lemma_fanned_where_carried_up_to::<B, T>(so_far, elements, each, holds, elements.len() as int);
    assert(elements.take(elements.len() as int) =~= elements);
}

/// `lemma_fanned_keeps_where_carried` for the first `at` elements.
proof fn lemma_fanned_where_carried_up_to<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
    holds: spec_fn(B, int) -> bool,
    at: int,
)
    requires
        0 <= at <= elements.len(),
        holds(so_far.context, 0),
        forall|context: B, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) ==> (context.step(
                Routed::Internal(each(elements[at])),
            ) matches Ok(done) ==> holds(done.0, at + 1)),
    ensures
        fanned(so_far, elements.take(at), each) matches Ok(done) ==> holds(done.context, at),
    decreases at,
{
    if at == 0 {
        assert(elements.take(0) =~= Seq::<T>::empty());
    } else {
        lemma_fanned_where_carried_up_to::<B, T>(so_far, elements, each, holds, at - 1);
        let prefix = elements.take(at);
        assert(prefix.drop_last() =~= elements.take(at - 1));
        assert(prefix.last() == elements[at - 1]);
    }
}

/// `lemma_fanned_keeps` for the first `at` elements.
proof fn lemma_fanned_up_to<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    each: spec_fn(T) -> B::Internal,
    holds: spec_fn(B, int) -> bool,
    at: int,
)
    requires
        0 <= at <= elements.len(),
        holds(so_far.context, 0),
        forall|context: B, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) ==> (context.step(
                Routed::Internal(each(elements[at])),
            ) matches Ok(done) && holds(done.0, at + 1)),
    ensures
        fanned(so_far, elements.take(at), each) matches Ok(done) && holds(done.context, at),
    decreases at,
{
    if at == 0 {
        assert(elements.take(0) =~= Seq::<T>::empty());
    } else {
        lemma_fanned_up_to::<B, T>(so_far, elements, each, holds, at - 1);
        let prefix = elements.take(at);
        assert(prefix.drop_last() =~= elements.take(at - 1));
        assert(prefix.last() == elements[at - 1]);
    }
}

/// The links of one thing issued for each of `elements`, in their order: the fold of the links of
/// what `item` gives of each (`Seq::fold_left`), each on the chain the one before it left; the
/// first rejection rejects them all. The link of a command carried out at once is that command's
/// whole chain, so this is a fold of chains, whatever each command leads to at once. What a row of
/// `policies` does for each element of a list (`each`), whatever it issues for an element
/// (`lemma_linked_each`).
pub open spec fn linked_each<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
) -> Result<Carried<B>, B::Rejection> {
    elements.fold_left(
        Ok(so_far),
        |chain: Result<Carried<B>, B::Rejection>, element: T|
            match chain {
                Err(rejection) => Err(rejection),
                Ok(chain) => link(chain, item(element)),
            },
    )
}

/// The links of one thing for each of `elements` (`elements.map_values(item)`, what the block
/// writes for `each`) are their fold, one link for each element (`linked_each`).
pub proof fn lemma_linked_each<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
)
    ensures
        linked(so_far, elements.map_values(item)) == linked_each(so_far, elements, item),
    decreases elements.len(),
{
    reveal_with_fuel(linked, 2);
    if elements.len() == 0 {
        assert(elements.map_values(item) =~= Seq::<
            Then<B::Internal, B::External, B::Request>,
        >::empty());
    } else {
        let rest = elements.drop_last();
        lemma_linked_each::<B, T>(so_far, rest, item);
        let one = seq![item(elements.last())];
        assert(elements.map_values(item) =~= rest.map_values(item) + one);
        lemma_linked_joined::<B>(so_far, rest.map_values(item), one);
        assert(one.first() == item(elements.last()));
        assert(one.drop_first() =~= Seq::<Then<B::Internal, B::External, B::Request>>::empty());
    }
}

/// A link of a chain: where the policy of a command's event is written in two stretches, one
/// after the other (`first + second`, as the block writes a row of fixed things and of things for
/// each element of a list), the whole command is its own step, then the links of the first
/// stretch, then those of the second on the chain the first leaves; a rejection in the first
/// rejects the whole command, and a command its step rejects is rejected. It needs no guard: where
/// the step rejects the command it asks nothing.
///
/// A proof of a row of `policies` written in stretches cuts it with this lemma, takes a fixed
/// stretch apart with `reveal_with_fuel(linked, ..)` or one link at a time, and a stretch for each
/// element of a list with `lemma_linked_each` and `lemma_linked_each_keeps`.
pub proof fn lemma_carried_joined<B: Chained>(
    context: B,
    routed: RoutedOf<B>,
    first: Seq<Then<B::Internal, B::External, B::Request>>,
    second: Seq<Then<B::Internal, B::External, B::Request>>,
)
    requires
        context.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& B::reaction(done.1->Some_0) == first + second
        },
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok(done) => carried(context, routed) == match linked(begun::<B>(done), first) {
                Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
                Ok(after) => linked(after, second),
            },
        },
{
    lemma_carried_reacts::<B>(context, routed);
    if let Ok(done) = context.step(routed) {
        lemma_linked_joined::<B>(begun(done), first, second);
    }
}

/// What holds of the chain after the links of the first `at` elements, and holds before the first,
/// holds after them all, and none of them is rejected: the induction over the elements a proof of
/// `each` makes, made once, for a fold of whole chains (`linked_each`). `holds(chain, at)` says
/// what holds once the links of the elements before `at` are carried out; the link of the element
/// at `at` (`link`: for a command at once, its whole chain, `carried`), from a chain where it holds
/// for `at`, is carried out and leaves a chain where it holds for `at + 1`. It speaks of the whole
/// chain, its context, what happened, what is sent out and what is put off, so that a proof
/// follows any of them.
pub proof fn lemma_linked_each_keeps<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
    holds: spec_fn(Carried<B>, int) -> bool,
)
    requires
        holds(so_far, 0),
        forall|chain: Carried<B>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) ==> (link(
                chain,
                item(elements[at]),
            ) matches Ok(next) && holds(next, at + 1)),
    ensures
        linked_each(so_far, elements, item) matches Ok(done) && holds(done, elements.len() as int),
{
    lemma_linked_each_up_to::<B, T>(so_far, elements, item, holds, elements.len() as int);
    assert(elements.take(elements.len() as int) =~= elements);
}

/// What holds of the chain after the links of the first `at` elements, and holds before the first,
/// holds after them all wherever the fold is carried out: `lemma_linked_each_keeps` where a link
/// may be rejected, for the first part of `Sound::command_keeps_sound`.
pub proof fn lemma_linked_each_keeps_where_carried<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
    holds: spec_fn(Carried<B>, int) -> bool,
)
    requires
        holds(so_far, 0),
        forall|chain: Carried<B>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) ==> (link(
                chain,
                item(elements[at]),
            ) matches Ok(next) ==> holds(next, at + 1)),
    ensures
        linked_each(so_far, elements, item) matches Ok(done) ==> holds(done, elements.len() as int),
{
    lemma_linked_each_where_carried_up_to::<B, T>(
        so_far,
        elements,
        item,
        holds,
        elements.len() as int,
    );
    assert(elements.take(elements.len() as int) =~= elements);
}

/// `lemma_linked_each_keeps` for the first `at` elements.
proof fn lemma_linked_each_up_to<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
    holds: spec_fn(Carried<B>, int) -> bool,
    at: int,
)
    requires
        0 <= at <= elements.len(),
        holds(so_far, 0),
        forall|chain: Carried<B>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) ==> (link(
                chain,
                item(elements[at]),
            ) matches Ok(next) && holds(next, at + 1)),
    ensures
        linked_each(so_far, elements.take(at), item) matches Ok(done) && holds(done, at),
    decreases at,
{
    if at == 0 {
        assert(elements.take(0) =~= Seq::<T>::empty());
    } else {
        lemma_linked_each_up_to::<B, T>(so_far, elements, item, holds, at - 1);
        let prefix = elements.take(at);
        assert(prefix.drop_last() =~= elements.take(at - 1));
        assert(prefix.last() == elements[at - 1]);
    }
}

/// `lemma_linked_each_keeps_where_carried` for the first `at` elements.
proof fn lemma_linked_each_where_carried_up_to<B: BoundedContext, T>(
    so_far: Carried<B>,
    elements: Seq<T>,
    item: spec_fn(T) -> Then<B::Internal, B::External, B::Request>,
    holds: spec_fn(Carried<B>, int) -> bool,
    at: int,
)
    requires
        0 <= at <= elements.len(),
        holds(so_far, 0),
        forall|chain: Carried<B>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) ==> (link(
                chain,
                item(elements[at]),
            ) matches Ok(next) ==> holds(next, at + 1)),
    ensures
        linked_each(so_far, elements.take(at), item) matches Ok(done) ==> holds(done, at),
    decreases at,
{
    if at == 0 {
        assert(elements.take(0) =~= Seq::<T>::empty());
    } else {
        lemma_linked_each_where_carried_up_to::<B, T>(so_far, elements, item, holds, at - 1);
        let prefix = elements.take(at);
        assert(prefix.drop_last() =~= elements.take(at - 1));
        assert(prefix.last() == elements[at - 1]);
    }
}

/// What two stretches of things issued send out, one after the other, is what either sends: the
/// block's proof that a row of `policies` written in stretches sends what `waiting` asks
/// (`Chained::waiting_is_asked_for`) reads each stretch alone.
pub broadcast proof fn lemma_sends_joined<B: BoundedContext>(
    first: Seq<Then<B::Internal, B::External, B::Request>>,
    second: Seq<Then<B::Internal, B::External, B::Request>>,
    request: B::Request,
)
    ensures
        #[trigger] sends::<B>(first + second, request) == (sends::<B>(first, request) || sends::<B>(
            second,
            request,
        )),
    decreases first.len(),
{
    if first.len() == 0 {
        assert(first + second =~= second);
    } else {
        assert((first + second).first() == first.first());
        assert((first + second).drop_first() =~= first.drop_first() + second);
        lemma_sends_joined::<B>(first.drop_first(), second, request);
    }
}

/// A request at any place of `thens` is sent out: what a proof reads of a request issued for an
/// element of a list (`each`), at that element's place.
pub proof fn lemma_sends_at<B: BoundedContext>(
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
)
    requires
        0 <= at < thens.len(),
        thens[at] is Outside,
    ensures
        sends::<B>(thens, thens[at]->Outside_0),
    decreases at,
{
    if at > 0 {
        assert(thens.drop_first()[at - 1] == thens[at]);
        lemma_sends_at::<B>(thens.drop_first(), at - 1);
    }
}

/// One part of what `lemma_one_command_follows` says, where the step is carried out, for a proof
/// that states one part of a chain alone, so that Verus does not read the others: the context the
/// chain ends in.
pub proof fn lemma_one_command_follows_context<B: BoundedContext>(
    context: B,
    routed: RoutedOf<B>,
    next: B::Internal,
)
    requires
        context.step(routed) is Ok,
        context.step(routed)->Ok_0.1 is Some,
        leads_with::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0), next),
        B::weight(Routed::Internal(next)) < B::weight(routed),
    ensures
        match carried(context.step(routed)->Ok_0.0, Routed::Internal(next)) {
            Ok(inner) => carried(context, routed) matches Ok(whole) && whole.context
                == inner.context,
            Err(rejection) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(
                rejection,
            ),
        },
{
    lemma_one_command_follows::<B>(context, routed, next);
}

/// One part of what `lemma_one_command_follows` says, where the step is carried out: everything
/// that happened in the chain.
pub proof fn lemma_one_command_follows_happened<B: BoundedContext>(
    context: B,
    routed: RoutedOf<B>,
    next: B::Internal,
)
    requires
        context.step(routed) is Ok,
        context.step(routed)->Ok_0.1 is Some,
        leads_with::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0), next),
        B::weight(Routed::Internal(next)) < B::weight(routed),
    ensures
        match carried(context.step(routed)->Ok_0.0, Routed::Internal(next)) {
            Ok(inner) => carried(context, routed) matches Ok(whole) && whole.happened == seq![
                context.step(routed)->Ok_0.1->Some_0,
            ] + inner.happened,
            Err(rejection) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(
                rejection,
            ),
        },
{
    lemma_one_command_follows::<B>(context, routed, next);
}

/// One part of what `lemma_one_command_follows` says, where the step is carried out: what the
/// chain sends out.
pub proof fn lemma_one_command_follows_outbox<B: BoundedContext>(
    context: B,
    routed: RoutedOf<B>,
    next: B::Internal,
)
    requires
        context.step(routed) is Ok,
        context.step(routed)->Ok_0.1 is Some,
        leads_with::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0), next),
        B::weight(Routed::Internal(next)) < B::weight(routed),
    ensures
        match carried(context.step(routed)->Ok_0.0, Routed::Internal(next)) {
            Ok(inner) => carried(context, routed) matches Ok(whole) && whole.outbox == inner.outbox
                + requests_in::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0).skip(1)),
            Err(rejection) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(
                rejection,
            ),
        },
{
    lemma_one_command_follows::<B>(context, routed, next);
}

/// One part of what `lemma_one_command_follows` says, where the step is carried out: what the
/// chain puts off.
pub proof fn lemma_one_command_follows_later<B: BoundedContext>(
    context: B,
    routed: RoutedOf<B>,
    next: B::Internal,
)
    requires
        context.step(routed) is Ok,
        context.step(routed)->Ok_0.1 is Some,
        leads_with::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0), next),
        B::weight(Routed::Internal(next)) < B::weight(routed),
    ensures
        match carried(context.step(routed)->Ok_0.0, Routed::Internal(next)) {
            Ok(inner) => carried(context, routed) matches Ok(whole) && whole.later == inner.later
                + put_off_in::<B>(B::reaction(context.step(routed)->Ok_0.1->Some_0).skip(1)),
            Err(rejection) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(
                rejection,
            ),
        },
{
    lemma_one_command_follows::<B>(context, routed, next);
}

/// One part of what `lemma_quiet_or_rejected` says, for a proof that states one part of a chain
/// alone: the context a command whose event leads to nothing at once ends in, its one step's; and
/// its rejection where its step rejects it. It needs no guard.
pub proof fn lemma_quiet_or_rejected_context<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok((after, None)) => carried(context, routed) matches Ok(whole) && whole.context
                == after,
            Ok((after, Some(event))) => nothing_now::<B>(B::reaction(event)) ==> (carried(
                context,
                routed,
            ) matches Ok(whole) && whole.context == after),
        },
{
    lemma_quiet_or_rejected::<B>(context, routed);
}

/// One part of what `lemma_quiet_or_rejected` says: what happened, its one step's event.
pub proof fn lemma_quiet_or_rejected_happened<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok((_, None)) => carried(context, routed) matches Ok(whole) && whole.happened == Seq::<
                B::DomainEvent,
            >::empty(),
            Ok((_, Some(event))) => nothing_now::<B>(B::reaction(event)) ==> (carried(
                context,
                routed,
            ) matches Ok(whole) && whole.happened == seq![event]),
        },
{
    lemma_quiet_or_rejected::<B>(context, routed);
}

/// One part of what `lemma_quiet_or_rejected` says: what the policy of its event sends out.
pub proof fn lemma_quiet_or_rejected_outbox<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok((_, None)) => carried(context, routed) matches Ok(whole) && whole.outbox == Seq::<
                B::Request,
            >::empty(),
            Ok((_, Some(event))) => nothing_now::<B>(B::reaction(event)) ==> (carried(
                context,
                routed,
            ) matches Ok(whole) && whole.outbox == requests_in::<B>(B::reaction(event))),
        },
{
    lemma_quiet_or_rejected::<B>(context, routed);
}

/// One part of what `lemma_quiet_or_rejected` says: what the policy of its event puts off.
pub proof fn lemma_quiet_or_rejected_later<B: BoundedContext>(context: B, routed: RoutedOf<B>)
    ensures
        match context.step(routed) {
            Err(why) => carried(context, routed) == Err::<Carried<B>, B::Rejection>(why),
            Ok((_, None)) => carried(context, routed) matches Ok(whole) && whole.later == Seq::<
                (B::External, Deferral),
            >::empty(),
            Ok((_, Some(event))) => nothing_now::<B>(B::reaction(event)) ==> (carried(
                context,
                routed,
            ) matches Ok(whole) && whole.later == put_off_in::<B>(B::reaction(event))),
        },
{
    lemma_quiet_or_rejected::<B>(context, routed);
}

/// What is left of a chain carried out depth first, once some of its links are: for each command
/// begun whose event issued things not all carried out yet, those things from a place on, the
/// innermost first. The things of an attempted command's event hold the chain as it stood before
/// the attempt, which the chain goes back to where something inside the attempt is rejected.
pub ghost enum Pending<B: BoundedContext> {
    /// Nothing is left: the chain is carried out.
    Nothing,
    /// The things of `thens` from `at` on, then what is left `below`. `before` is the chain as it
    /// stood before the attempt whose event issued `thens`; `None` where the command that gave the
    /// event was carried out at once, or is the one that starts the chain.
    Left {
        thens: Seq<Then<B::Internal, B::External, B::Request>>,
        at: int,
        before: Option<Carried<B>>,
        below: Box<Pending<B>>,
    },
}

/// The chain `so_far` with what is left carried out: the things of each part left, innermost
/// first, each on the chain the one before it left. A rejection inside an attempt goes back to the
/// chain before the attempt and goes on below it; any other rejection rejects the chain. Closed:
/// `lemma_walked_once` says what it is, one link at a time.
pub closed spec fn resumed<B: BoundedContext>(so_far: Carried<B>, left: Pending<B>) -> Result<
    Carried<B>,
    B::Rejection,
>
    decreases left,
{
    match left {
        Pending::Nothing => Ok(so_far),
        Pending::Left { thens, at, before, below } => match linked_from(so_far, thens, at) {
            Ok(next) => resumed(next, *below),
            Err(rejection) => match before {
                Some(back) => resumed(back, *below),
                None => unwound(rejection, *below),
            },
        },
    }
}

/// A rejection carried down what is left: to the first attempt below, whose chain before it goes
/// on, or out of the chain where there is none.
pub closed spec fn unwound<B: BoundedContext>(rejection: B::Rejection, left: Pending<B>) -> Result<
    Carried<B>,
    B::Rejection,
>
    decreases left,
{
    match left {
        Pending::Nothing => Err(rejection),
        Pending::Left { before, below, .. } => match before {
            Some(back) => resumed(back, *below),
            None => unwound(rejection, *below),
        },
    }
}

/// Where a rejection carried down what is left goes on: the chain before the first attempt below,
/// with what is left below that attempt; or the rejection, where no attempt is below.
pub open spec fn unwinding<B: BoundedContext>(rejection: B::Rejection, left: Pending<B>) -> Result<
    (Carried<B>, Pending<B>),
    B::Rejection,
>
    decreases left,
{
    match left {
        Pending::Nothing => Err(rejection),
        Pending::Left { before, below, .. } => match before {
            Some(back) => Ok((back, *below)),
            None => unwinding(rejection, *below),
        },
    }
}

/// The first link of a chain walked depth first: the step of the command that starts it, with
/// the things its event issues left.
pub open spec fn walk_begun<B: BoundedContext>(context: B, routed: RoutedOf<B>) -> Result<
    (Carried<B>, Pending<B>),
    B::Rejection,
> {
    walk_begun_with::<B>(context.step(routed))
}

/// The first link of a chain walked depth first, from what the step of its command gave. Closed,
/// and read by `group_walk` for a step that gave something, so that Verus reads no step that is not
/// there.
pub closed spec fn walk_begun_with<B: BoundedContext>(
    stepped: Result<(B, Option<B::DomainEvent>), B::Rejection>,
) -> Result<(Carried<B>, Pending<B>), B::Rejection> {
    match stepped {
        Err(rejection) => Err(rejection),
        Ok((after, None)) => Ok((begun::<B>((after, None)), Pending::Nothing)),
        Ok((after, Some(event))) => Ok(
            (
                begun::<B>((after, Some(event))),
                Pending::Left {
                    thens: B::reaction(event),
                    at: 0,
                    before: None,
                    below: Box::new(Pending::Nothing),
                },
            ),
        ),
    }
}

/// One link of a chain walked depth first: the next thing left, carried out on the chain so far.
/// A request is sent and a command put off; a command at once, or attempted, takes its one step,
/// and the things its event issues are left before the rest; a part left with nothing in it is
/// done. A command at once that is rejected rejects the chain, or goes back to the chain before
/// the attempt it stands in; an attempt whose step is rejected leaves no trace.
pub open spec fn walked_once<B: BoundedContext>(so_far: Carried<B>, left: Pending<B>) -> Result<
    (Carried<B>, Pending<B>),
    B::Rejection,
> {
    match left {
        Pending::Nothing => Ok((so_far, Pending::Nothing)),
        Pending::Left { thens, at, before, below } => walked_at(so_far, thens, at, before, *below),
    }
}

/// One link of a chain walked depth first, where something is left: the thing of `thens` at
/// `at`, carried out on the chain so far, or the part done where nothing of it is left.
pub open spec fn walked_at<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
    before: Option<Carried<B>>,
    below: Pending<B>,
) -> Result<(Carried<B>, Pending<B>), B::Rejection> {
    if at < 0 || at >= thens.len() {
        Ok((so_far, below))
    } else {
        walked_then(
            so_far,
            thens[at],
            Pending::Left { thens, at: at + 1, before, below: Box::new(below) },
            before,
            below,
        )
    }
}

/// One thing issued, carried out on the chain so far, with `rest` left after it: a request sent,
/// a command put off, or a command at once or attempted, which takes its one step. Closed, and
/// read by `group_walk` for each kind of thing, so that Verus reads no thing that is not there.
pub closed spec fn walked_then<B: BoundedContext>(
    so_far: Carried<B>,
    then: Then<B::Internal, B::External, B::Request>,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
) -> Result<(Carried<B>, Pending<B>), B::Rejection> {
    match then {
        Then::Outside(request) => Ok(
            (Carried { outbox: so_far.outbox.push(request), ..so_far }, rest),
        ),
        Then::Later(routed, why) => Ok(
            (Carried { later: so_far.later.push((routed, why)), ..so_far }, rest),
        ),
        Then::Now(routed) => walked_stepped(
            so_far,
            false,
            so_far.context.step(Routed::Internal(routed)),
            rest,
            before,
            below,
        ),
        Then::Attempt(routed) => walked_stepped(
            so_far,
            true,
            so_far.context.step(Routed::Internal(routed)),
            rest,
            before,
            below,
        ),
    }
}

/// A command at once, or attempted, from what its one step gave, with `rest` left after it, and
/// the things its event issues before `rest`. A command at once that is rejected rejects the
/// chain, or goes back to the chain before the attempt it stands in (`before`, with what is left
/// `below` it); an attempt whose step is rejected leaves no trace. Closed, and read by
/// `group_walk` for a step that gave something.
pub closed spec fn walked_stepped<B: BoundedContext>(
    so_far: Carried<B>,
    attempted: bool,
    stepped: Result<(B, Option<B::DomainEvent>), B::Rejection>,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
) -> Result<(Carried<B>, Pending<B>), B::Rejection> {
    match stepped {
        Err(rejection) => if attempted {
            Ok((so_far, rest))
        } else {
            match before {
                Some(back) => Ok((back, below)),
                None => unwinding(rejection, below),
            }
        },
        Ok((after, None)) => Ok((Carried { context: after, ..so_far }, rest)),
        Ok((after, Some(event))) => Ok(
            (
                Carried { context: after, happened: so_far.happened.push(event), ..so_far },
                Pending::Left {
                    thens: B::reaction(event),
                    at: 0,
                    before: if attempted {
                        Some(so_far)
                    } else {
                        None
                    },
                    below: Box::new(rest),
                },
            ),
        ),
    }
}

/// A chain walked one link further: the next link of the chain so far, or the rejection the walk
/// met before. Closed, and read by `group_walk` for a walk that is rejected, ended, or has
/// something left.
pub closed spec fn walked_on<B: BoundedContext>(
    walk: Result<(Carried<B>, Pending<B>), B::Rejection>,
) -> Result<(Carried<B>, Pending<B>), B::Rejection> {
    match walk {
        Err(rejection) => Err(rejection),
        Ok((so_far, left)) => walked_once(so_far, left),
    }
}

/// A walk begun on a step that is rejected is rejected.
pub broadcast proof fn lemma_walk_begun_rejected<B: BoundedContext>(rejection: B::Rejection)
    ensures
        #[trigger] walk_begun_with::<B>(Err(rejection)) == Err::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >(rejection),
{
}

/// A walk begun on a step that gives no event has nothing left.
pub broadcast proof fn lemma_walk_begun_quiet<B: BoundedContext>(after: B)
    ensures
        #[trigger] walk_begun_with::<B>(Ok((after, None))) == Ok::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >((begun::<B>((after, None)), Pending::Nothing)),
{
}

/// A walk begun on a step that gives an event has the things that event issues left.
pub broadcast proof fn lemma_walk_begun_happened<B: BoundedContext>(after: B, event: B::DomainEvent)
    ensures
        #[trigger] walk_begun_with::<B>(Ok((after, Some(event)))) == Ok::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >(
            (
                begun::<B>((after, Some(event))),
                Pending::Left {
                    thens: B::reaction(event),
                    at: 0,
                    before: None,
                    below: Box::new(Pending::Nothing),
                },
            ),
        ),
{
}

/// A walk rejected stays rejected.
pub broadcast proof fn lemma_walked_on_rejected<B: BoundedContext>(rejection: B::Rejection)
    ensures
        #[trigger] walked_on::<B>(Err(rejection)) == Err::<(Carried<B>, Pending<B>), B::Rejection>(
            rejection,
        ),
{
}

/// A walk with nothing left stays where it is.
pub broadcast proof fn lemma_walked_on_ended<B: BoundedContext>(so_far: Carried<B>)
    ensures
        #[trigger] walked_on::<B>(Ok((so_far, Pending::Nothing))) == Ok::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >((so_far, Pending::Nothing)),
{
}

/// A walk with something left takes its next link.
pub broadcast proof fn lemma_walked_on_left<B: BoundedContext>(
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
    before: Option<Carried<B>>,
    below: Box<Pending<B>>,
)
    ensures
        #[trigger] walked_on::<B>(Ok((so_far, Pending::Left { thens, at, before, below })))
            == walked_at(so_far, thens, at, before, *below),
{
}

/// A request is sent.
pub broadcast proof fn lemma_walked_then_outside<B: BoundedContext>(
    so_far: Carried<B>,
    request: B::Request,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_then(so_far, Then::Outside(request), rest, before, below) == Ok::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >((Carried { outbox: so_far.outbox.push(request), ..so_far }, rest)),
{
}

/// A command is put off.
pub broadcast proof fn lemma_walked_then_later<B: BoundedContext>(
    so_far: Carried<B>,
    routed: B::External,
    why: Deferral,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_then(so_far, Then::Later(routed, why), rest, before, below) == Ok::<
            (Carried<B>, Pending<B>),
            B::Rejection,
        >((Carried { later: so_far.later.push((routed, why)), ..so_far }, rest)),
{
}

/// A command at once takes its one step.
pub broadcast proof fn lemma_walked_then_now<B: BoundedContext>(
    so_far: Carried<B>,
    routed: B::Internal,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_then(so_far, Then::Now(routed), rest, before, below) == walked_stepped(
            so_far,
            false,
            so_far.context.step(Routed::Internal(routed)),
            rest,
            before,
            below,
        ),
{
}

/// A command attempted takes its one step.
pub broadcast proof fn lemma_walked_then_attempt<B: BoundedContext>(
    so_far: Carried<B>,
    routed: B::Internal,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_then(so_far, Then::Attempt(routed), rest, before, below)
            == walked_stepped(
            so_far,
            true,
            so_far.context.step(Routed::Internal(routed)),
            rest,
            before,
            below,
        ),
{
}

/// A command whose step is rejected: an attempt leaves no trace; a command at once goes back to
/// the chain before the attempt it stands in, or rejects the chain.
pub broadcast proof fn lemma_walked_stepped_rejected<B: BoundedContext>(
    so_far: Carried<B>,
    attempted: bool,
    rejection: B::Rejection,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_stepped(so_far, attempted, Err(rejection), rest, before, below)
            == if attempted {
            Ok::<(Carried<B>, Pending<B>), B::Rejection>((so_far, rest))
        } else {
            match before {
                Some(back) => Ok((back, below)),
                None => unwinding(rejection, below),
            }
        },
{
}

/// A command whose step gives no event changes the context alone.
pub broadcast proof fn lemma_walked_stepped_quiet<B: BoundedContext>(
    so_far: Carried<B>,
    attempted: bool,
    after: B,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_stepped(so_far, attempted, Ok((after, None)), rest, before, below)
            == Ok::<(Carried<B>, Pending<B>), B::Rejection>(
            (Carried { context: after, ..so_far }, rest),
        ),
{
}

/// A command whose step gives an event: the event happened, and the things it issues are left
/// before the rest.
pub broadcast proof fn lemma_walked_stepped_happened<B: BoundedContext>(
    so_far: Carried<B>,
    attempted: bool,
    after: B,
    event: B::DomainEvent,
    rest: Pending<B>,
    before: Option<Carried<B>>,
    below: Pending<B>,
)
    ensures
        #[trigger] walked_stepped(so_far, attempted, Ok((after, Some(event))), rest, before, below)
            == Ok::<(Carried<B>, Pending<B>), B::Rejection>(
            (
                Carried { context: after, happened: so_far.happened.push(event), ..so_far },
                Pending::Left {
                    thens: B::reaction(event),
                    at: 0,
                    before: if attempted {
                        Some(so_far)
                    } else {
                        None
                    },
                    below: Box::new(rest),
                },
            ),
        ),
{
}

/// What a chain walked depth first gives, link by link, read for the values a link has: a step
/// that gave something, a thing issued of its kind, a walk rejected, ended or with something left.
/// A scenario uses it, so that Verus reads each link of the chain that is there and none that is
/// not.
pub broadcast group group_walk {
    lemma_walk_begun_rejected,
    lemma_walk_begun_quiet,
    lemma_walk_begun_happened,
    lemma_walked_on_rejected,
    lemma_walked_on_ended,
    lemma_walked_on_left,
    lemma_walked_then_outside,
    lemma_walked_then_later,
    lemma_walked_then_now,
    lemma_walked_then_attempt,
    lemma_walked_stepped_rejected,
    lemma_walked_stepped_quiet,
    lemma_walked_stepped_happened,
}

/// What a chain walked so far gives: the chain so far with what is left carried out, or the
/// rejection the walk met.
pub open spec fn walk_gives<B: BoundedContext>(
    walk: Result<(Carried<B>, Pending<B>), B::Rejection>,
) -> Result<Carried<B>, B::Rejection> {
    match walk {
        Err(rejection) => Err(rejection),
        Ok((so_far, left)) => resumed(so_far, left),
    }
}

/// A chain walked depth first begins with the step of the command that starts it: the chain
/// carried out is what that walk gives.
pub proof fn lemma_walk_begins<B: Chained>(context: B, routed: RoutedOf<B>)
    ensures
        carried(context, routed) == walk_gives(walk_begun(context, routed)),
{
    lemma_walk_begun::<B>(context, routed);
}

/// A chain walked one link further gives what it gave; where nothing is left, it gives the chain
/// so far. With `lemma_walk_begins`, then this lemma for each link (`walked_on` of the walk
/// before), and `group_walk` to read each link, a scenario walks a chain of any shape, the things
/// of each event in order, depth first, as `carried` carries it out, and needs no guard: the
/// shape is read from the policies of the events the walk meets, on the scenario's values.
pub proof fn lemma_walk_on<B: Chained>(walk: Result<(Carried<B>, Pending<B>), B::Rejection>)
    ensures
        walk_gives(walk) == walk_gives(walked_on(walk)),
        walk matches Ok(reached) ==> (reached.1 is Nothing ==> walk_gives(walk) == Ok::<
            Carried<B>,
            B::Rejection,
        >(reached.0)),
{
    if let Ok((so_far, left)) = walk {
        lemma_walked_once::<B>(so_far, left);
    }
}

/// A chain walked depth first for `links` links: `walked_on` taken `links` times, from `walk`.
pub open spec fn walked_for<B: BoundedContext>(
    walk: Result<(Carried<B>, Pending<B>), B::Rejection>,
    links: nat,
) -> Result<(Carried<B>, Pending<B>), B::Rejection>
    decreases links,
{
    if links == 0 {
        walk
    } else {
        walked_on(walked_for(walk, (links - 1) as nat))
    }
}

/// A chain walked depth first for `links` links at once, for a proof by hand: the chain carried
/// out is what that walk gives, and where nothing is left after it, the chain the walk reached.
/// With `reveal_with_fuel(walked_for, links + 1)` and `group_walk`, Verus reads each link for the
/// values it has, as `scenario!` does. A chain longer than such a walk proves is split first, at a
/// command of it (`lemma_one_command_follows`, `lemma_link`), and each part walked so: the walk
/// of a scenario's ending by hand (`proved by` of `scenario!`).
pub proof fn lemma_walk_through<B: Chained>(context: B, routed: RoutedOf<B>, links: nat)
    ensures
        carried(context, routed) == walk_gives(walked_for(walk_begun(context, routed), links)),
        walked_for(walk_begun(context, routed), links) matches Ok(reached) ==> (reached.1 is Nothing
            ==> carried(context, routed) == Ok::<Carried<B>, B::Rejection>(reached.0)),
    decreases links,
{
    if links == 0 {
        lemma_walk_begins::<B>(context, routed);
    } else {
        lemma_walk_through::<B>(context, routed, (links - 1) as nat);
        lemma_walk_on::<B>(walked_for(walk_begun(context, routed), (links - 1) as nat));
    }
    lemma_walk_on::<B>(walked_for(walk_begun(context, routed), links));
}

/// The first step of a chain walked depth first: the chain is that step with the things its event
/// issues left.
proof fn lemma_walk_begun<B: Chained>(context: B, routed: RoutedOf<B>)
    ensures
        carried(context, routed) == match walk_begun(context, routed) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok((so_far, left)) => resumed(so_far, left),
        },
{
    lemma_carried_reacts::<B>(context, routed);
    if let Ok((after, Some(event))) = context.step(routed) {
        let start = begun::<B>((after, Some(event)));
        let thens = B::reaction(event);
        let left = Pending::<B>::Left {
            thens,
            at: 0,
            before: None,
            below: Box::new(Pending::Nothing),
        };
        assert(resumed(start, left) == match linked_from(start, thens, 0) {
            Ok(next) => resumed(next, Pending::<B>::Nothing),
            Err(rejection) => unwound(rejection, Pending::<B>::Nothing),
        });
    }
}

/// A rejection carried down what is left goes on where `unwinding` says.
proof fn lemma_unwinding<B: BoundedContext>(rejection: B::Rejection, left: Pending<B>)
    ensures
        unwound(rejection, left) == match unwinding(rejection, left) {
            Err(why) => Err::<Carried<B>, B::Rejection>(why),
            Ok((so_far, rest)) => resumed(so_far, rest),
        },
    decreases left,
{
    if let Pending::Left { before, below, .. } = left {
        if before is None {
            lemma_unwinding::<B>(rejection, *below);
        }
    }
}

/// The links of `thens` from `at` on, on a chain joined to an earlier one, are the links on the
/// later chain alone, joined to the earlier: a link reads only the context of the chain so far.
proof fn lemma_linked_from_joined<B: BoundedContext>(
    earlier: Carried<B>,
    so_far: Carried<B>,
    thens: Seq<Then<B::Internal, B::External, B::Request>>,
    at: int,
)
    ensures
        linked_from(joined(earlier, so_far), thens, at) == match linked_from(so_far, thens, at) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok(after) => Ok(joined(earlier, after)),
        },
    decreases thens.len() - at,
{
    if 0 <= at < thens.len() {
        let whole = joined(earlier, so_far);
        lemma_link::<B>(whole, thens, at);
        lemma_link::<B>(so_far, thens, at);
        match thens[at] {
            Then::Now(routed) => {
                if let Ok(inner) = carried(so_far.context, Routed::Internal(routed)) {
                    lemma_joined_joined::<B>(earlier, so_far, inner);
                    lemma_linked_from_joined::<B>(earlier, joined(so_far, inner), thens, at + 1);
                }
            },
            Then::Attempt(routed) => {
                match carried(so_far.context, Routed::Internal(routed)) {
                    Ok(inner) => {
                        lemma_joined_joined::<B>(earlier, so_far, inner);
                        lemma_linked_from_joined::<B>(
                            earlier,
                            joined(so_far, inner),
                            thens,
                            at + 1,
                        );
                    },
                    Err(_) => {
                        lemma_linked_from_joined::<B>(earlier, so_far, thens, at + 1);
                    },
                }
            },
            Then::Outside(request) => {
                let next = Carried { outbox: so_far.outbox + seq![request], ..so_far };
                assert(Carried { outbox: whole.outbox + seq![request], ..whole } == joined(
                    earlier,
                    next,
                )) by {
                    assert(whole.outbox + seq![request] =~= earlier.outbox + next.outbox);
                }
                lemma_linked_from_joined::<B>(earlier, next, thens, at + 1);
            },
            Then::Later(routed, why) => {
                let next = Carried { later: so_far.later + seq![(routed, why)], ..so_far };
                assert(Carried { later: whole.later + seq![(routed, why)], ..whole } == joined(
                    earlier,
                    next,
                )) by {
                    assert(whole.later + seq![(routed, why)] =~= earlier.later + next.later);
                }
                lemma_linked_from_joined::<B>(earlier, next, thens, at + 1);
            },
        }
    } else {
        reveal_with_fuel(linked_from, 1);
    }
}

/// Joining is associative.
proof fn lemma_joined_joined<B: BoundedContext>(a: Carried<B>, b: Carried<B>, c: Carried<B>)
    ensures
        joined(joined(a, b), c) == joined(a, joined(b, c)),
{
    assert(joined(joined(a, b), c).happened =~= joined(a, joined(b, c)).happened);
    assert(joined(joined(a, b), c).outbox =~= joined(a, joined(b, c)).outbox);
    assert(joined(joined(a, b), c).later =~= joined(a, joined(b, c)).later);
}

/// One link of a chain walked depth first: the chain so far with what is left carried out is the
/// chain after the next link with what that leaves, or the rejection the link meets.
pub proof fn lemma_walked_once<B: Chained>(so_far: Carried<B>, left: Pending<B>)
    ensures
        resumed(so_far, left) == match walked_once(so_far, left) {
            Err(rejection) => Err::<Carried<B>, B::Rejection>(rejection),
            Ok((next, rest)) => resumed(next, rest),
        },
{
    if let Pending::Left { thens, at, before, below } = left {
        if 0 <= at < thens.len() {
            let rest = Pending::<B>::Left { thens, at: at + 1, before, below };
            lemma_link::<B>(so_far, thens, at);
            // What is left after this part, once the part rejects: the same for the link that
            // rejects and for any later one.
            match thens[at] {
                Then::Now(routed) | Then::Attempt(routed) => {
                    let routed = Routed::<B::External, B::Internal>::Internal(routed);
                    lemma_carried_reacts::<B>(so_far.context, routed);
                    match so_far.context.step(routed) {
                        Err(rejection) => {
                            if before is None {
                                lemma_unwinding::<B>(rejection, *below);
                            }
                        },
                        Ok((after, None)) => {
                            let inner = begun::<B>((after, None));
                            assert(joined(so_far, inner) == Carried { context: after, ..so_far })
                                by {
                                assert(joined(so_far, inner).happened =~= so_far.happened);
                                assert(joined(so_far, inner).outbox =~= so_far.outbox);
                                assert(joined(so_far, inner).later =~= so_far.later);
                            }
                        },
                        Ok((after, Some(event))) => {
                            let start = begun::<B>((after, Some(event)));
                            let next = joined(so_far, start);
                            assert(next == Carried {
                                context: after,
                                happened: so_far.happened.push(event),
                                ..so_far
                            }) by {
                                assert(next.happened =~= so_far.happened.push(event));
                                assert(next.outbox =~= so_far.outbox);
                                assert(next.later =~= so_far.later);
                            }
                            let reaction = B::reaction(event);
                            lemma_linked_from_joined::<B>(so_far, start, reaction, 0);
                            let deeper = Pending::<B>::Left {
                                thens: reaction,
                                at: 0,
                                before: if thens[at] is Attempt {
                                    Some(so_far)
                                } else {
                                    None
                                },
                                below: Box::new(rest),
                            };
                            assert(resumed(next, deeper) == match linked_from(next, reaction, 0) {
                                Ok(after_all) => resumed(after_all, rest),
                                Err(rejection) => match deeper->before {
                                    Some(back) => resumed(back, rest),
                                    None => unwound(rejection, rest),
                                },
                            });
                        },
                    }
                },
                Then::Outside(request) => {
                    assert(so_far.outbox.push(request) =~= so_far.outbox + seq![request]);
                },
                Then::Later(routed, why) => {
                    assert(so_far.later.push((routed, why)) =~= so_far.later + seq![(routed, why)]);
                },
            }
        } else {
            reveal_with_fuel(linked_from, 1);
        }
    }
}

/// The invariants of a bounded context hold: the obligations a person cares about.
///
/// It stands apart from `Chained` so that its proofs can use the frame's lemmas about chains.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is a bounded context whose invariants are not proved",
    note = "`bounded_context!` writes `Sound` for the bounded context it names, from its `invariants` with the context each refuses (`broken`), `proofs` (for each external command, `one step` or a proof written by hand) and `examples` (a `scenario!` for each external command); `{Self}` has no `bounded_context!` block"
)]
pub trait Sound: Chained {
    /// The named invariants: an enum of the domain with one variant for each invariant of
    /// `invariants`, of its name in upper camel case, none carrying anything; the frame's
    /// `NoInvariant` for a context with `invariants: none`.
    type Invariant;

    /// Whether the context keeps the named invariant.
    spec fn keeps(&self, invariant: Self::Invariant) -> bool;

    /// For each named invariant, a context in which every aggregate is consistent and that
    /// invariant is broken. Data, not a proof. A `match` on the invariant with `Some(context)` in
    /// every arm; `None` only for `NoInvariant`, the invariant of a context that asks no more than
    /// `steady`.
    spec fn unsound_example(invariant: Self::Invariant) -> Option<Self>;

    /// A context is sound exactly where it is steady and keeps every named invariant.
    proof fn sound_is_every_invariant_kept(self)
        ensures
            self.sound() <==> (self.steady() && forall|invariant: Self::Invariant| #[trigger]
                self.keeps(invariant)),
    ;

    /// Each invariant says something: its example is steady and breaks that invariant, not merely
    /// some invariant; or, for `NoInvariant`, the context asks no more than `steady`. An invariant
    /// that the invariants of the aggregates' states imply is broken by no steady context, so its
    /// example cannot be given: it says nothing those do not say already.
    proof fn unsound_example_is_unsound(invariant: Self::Invariant)
        ensures
            match Self::unsound_example(invariant) {
                Some(example) => example.steady() && !example.keeps(invariant),
                None => forall|context: Self| context.steady() ==> #[trigger] context.sound(),
            },
    ;

    proof fn initial_is_sound()
        ensures
            Self::initial().sound(),
    ;

    /// No command that starts a chain breaks an invariant, once everything it leads to at once is
    /// done; and nothing after its own step rejects it. Where the context is sound and the facts
    /// are true, as `store::execute` has found them before it carries the command out, a command
    /// whose own step is carried out is carried out whole: every command its policies issue `now`
    /// is carried out too, and an `attempt`, which may be rejected, is skipped. So the one
    /// rejection a command meets is one its own block writes (`decide`), never one hidden inside
    /// its chain.
    proof fn command_keeps_sound(self, routed: Self::External)
        requires
            self.sound(),
            self.truthful(&routed),
        ensures
            carried(self, Routed::External(routed)) matches Ok(done) ==> done.context.sound(),
            self.step(Routed::External(routed)) is Ok ==> carried(
                self,
                Routed::External(routed),
            ) is Ok,
    ;

    /// One input for each kind of external command: a history of external commands that leads
    /// from the initial context to the context the example starts from, an actor and a command of
    /// that kind. Data, not a proof.
    spec fn carried_example(kind: Self::ExternalKind) -> (
        Seq<Self::External>,
        Self::Actor,
        Self::External,
    );

    /// Every kind of external command is carried out somewhere the context reaches: its example's
    /// history reaches a context from the initial one, each of its commands true and carried out;
    /// its actor may send its command, and in the context reached the command's facts are true,
    /// its whole chain is carried out, and something happens. So an external command that is
    /// always rejected, one nobody may send, a command issued at once that is always rejected
    /// inside every chain of some kind, a `truthful` that never holds for some kind, and an
    /// example that starts from a context no command builds do not verify: rejecting is not always
    /// safe. A context reached is sound (`lemma_reached_is_sound`).
    proof fn example_is_carried(kind: Self::ExternalKind)
        ensures
            Self::permitted(&Self::carried_example(kind).1, &Self::carried_example(kind).2),
            Self::external_kind(&Self::carried_example(kind).2) == kind,
            reached::<Self>(Self::carried_example(kind).0) matches Some(context)
                && context.truthful(&Self::carried_example(kind).2) && (carried(
                context,
                Routed::External(Self::carried_example(kind).2),
            ) matches Ok(done) && done.happened.len() > 0),
    ;
}

/// The bounded context whose external commands these are: `bounded_context!` writes it for its
/// `External`, so that a block that names a command and not its context, a scenario that starts
/// from the initial context or after another, names the context as `<External as
/// Commands>::Context`. The compiler holds that the context's external commands are these.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not the type of the external commands of a bounded context",
    note = "`bounded_context!` writes `External` and `Commands` for the bounded context it names; a `scenario!` that writes `given: initial` or `given: after <scenario>` stands where that `External` is in scope"
)]
pub trait Commands {
    type Context: BoundedContext<External = Self>;
}

/// The context a history of external commands reaches from the initial context, first to last,
/// each command's facts true of the context it meets and its whole chain carried out there;
/// `None` where one of them is not.
pub open spec fn reached<B: BoundedContext>(history: Seq<B::External>) -> Option<B>
    decreases history.len(),
{
    if history.len() == 0 {
        Some(B::initial())
    } else {
        match reached::<B>(history.drop_last()) {
            None => None,
            Some(before) => if before.truthful(&history.last()) {
                match carried(before, Routed::External(history.last())) {
                    Ok(done) => Some(done.context),
                    Err(_) => None,
                }
            } else {
                None
            },
        }
    }
}

/// One command more: what a history and one more command reach is what that command, true and
/// carried out, leaves of what the history reaches. A scenario that starts where another ends is
/// proved reached with it, from the other's ending.
pub proof fn lemma_reached_one_more<B: BoundedContext>(
    history: Seq<B::External>,
    command: B::External,
)
    ensures
        reached::<B>(history.push(command)) == match reached::<B>(history) {
            None => None,
            Some(before) => if before.truthful(&command) {
                match carried(before, Routed::External(command)) {
                    Ok(done) => Some(done.context),
                    Err(_) => None,
                }
            } else {
                None
            },
        },
{
    assert(history.push(command).drop_last() =~= history);
}

/// A context a history reaches from the initial context is sound: the initial context is, and each
/// command of the history, true and carried out, keeps it so (`Sound::command_keeps_sound`).
pub proof fn lemma_reached_is_sound<B: Sound>(history: Seq<B::External>)
    ensures
        reached::<B>(history) matches Some(context) ==> context.sound(),
    decreases history.len(),
{
    if history.len() == 0 {
        B::initial_is_sound();
    } else {
        lemma_reached_is_sound::<B>(history.drop_last());
        if let Some(before) = reached::<B>(history.drop_last()) {
            if before.truthful(&history.last()) {
                before.command_keeps_sound(history.last());
            }
        }
    }
}

/// Every kind of external command may be sent by some actor, and is carried out in some context
/// a history reaches from the initial context, which is sound and its facts are true of, and
/// something happens.
pub proof fn lemma_every_external_kind_is_carried<B: Sound>(kind: B::ExternalKind)
    ensures
        exists|history: Seq<B::External>, actor: B::Actor, routed: B::External|
            #![trigger B::permitted(&actor, &routed), reached::<B>(history)]
            B::permitted(&actor, &routed) && B::external_kind(&routed) == kind && (reached::<B>(
                history,
            ) matches Some(context) && context.sound() && context.truthful(&routed) && (carried(
                context,
                Routed::External(routed),
            ) matches Ok(done) && done.happened.len() > 0)),
{
    B::example_is_carried(kind);
    let (history, actor, routed) = B::carried_example(kind);
    lemma_reached_is_sound::<B>(history);
    let context = reached::<B>(history)->Some_0;
    assert(carried(context, Routed::<B::External, B::Internal>::External(routed)) is Ok);
}

/// What happened along a history of external commands from the initial context, first to last:
/// everything the whole chain of each command did where `reached` carries it out. It speaks of a
/// history that reaches a context (`lemma_reached_is_replayed`).
pub open spec fn journal<B: BoundedContext>(history: Seq<B::External>) -> Seq<B::DomainEvent>
    decreases history.len(),
{
    if history.len() == 0 {
        seq![]
    } else {
        match reached::<B>(history.drop_last()) {
            Some(before) => match carried(before, Routed::External(history.last())) {
                Ok(done) => journal::<B>(history.drop_last()) + done.happened,
                Err(_) => journal::<B>(history.drop_last()),
            },
            None => journal::<B>(history.drop_last()),
        }
    }
}

/// A context a history reaches from the initial context is the initial context with the whole
/// journal of the history replayed, so what happened alone is enough to give it back.
pub proof fn lemma_reached_is_replayed<B: Chained>(history: Seq<B::External>)
    ensures
        reached::<B>(history) matches Some(context) ==> context == replayed(
            B::initial(),
            journal::<B>(history),
        ),
    decreases history.len(),
{
    if history.len() > 0 {
        let before = history.drop_last();
        lemma_reached_is_replayed::<B>(before);
        if let Some(start) = reached::<B>(before) {
            let routed = Routed::<B::External, B::Internal>::External(history.last());
            lemma_carried_is_replayed::<B>(start, routed);
            if let Ok(done) = carried(start, routed) {
                lemma_replayed_joined::<B>(B::initial(), journal::<B>(before), done.happened);
            }
        }
    }
}

/// Where `step` rejects an external command, in every context: wherever `meets` gives no aggregate
/// under its key, and otherwise exactly where the decision on the aggregate `meets` gives rejects
/// it; that aggregate is the one a scenario reads when it names the error the command is rejected
/// with. Only rejections are compared, so an aggregate made up where none is stored, on which the
/// command is always rejected, passes too. A command on an aggregate alone, which is there from
/// the start and named by no key, is sent with the key `()` and always meets that aggregate.
///
/// A scenario that ends in `rejected: AcceptOffer::HasOpenLoan` proves that the decision gives
/// that error on what `meets` gives, and that the bounded context rejects the command; the two say
/// the same thing because `step` rejects the command exactly where that decision does, which
/// `step_decides_on_what_it_meets` proves for this command against the context's own `step`.
#[diagnostic::on_unimplemented(
    message = "`{D}` is not an external command of `{Self}`, so nothing says which aggregate it decides on",
    note = "`bounded_context!` writes `Meets` for each `external` command of its `commands`, on a table with the key of its table (`external RecordPayment(id: OrderId) on orders, ..`) or on an aggregate alone without one (`external Adjust on book, ..`); a scenario names an error only of such a command"
)]
pub trait Meets<D: Decider>: BoundedContext {
    /// The key the command is sent with: `()` for a command on an aggregate alone.
    type Key;

    /// The external command of `D`, sent with its key.
    spec fn routed(key: Self::Key, command: D) -> Self::External;

    /// The aggregate the command decides on under its key: the one its table holds there, or the
    /// aggregate's `initial()` where the key is free for a command that creates one; `None` where
    /// the command is rejected before it is decided.
    spec fn meets(self, key: Self::Key) -> Option<D::Aggregate>;

    /// `step` decides the command on the aggregate `meets` gives: it rejects the command where
    /// `meets` gives none, and otherwise exactly where the decision on that aggregate rejects it.
    proof fn step_decides_on_what_it_meets(self, key: Self::Key, command: D)
        ensures
            match self.meets(key) {
                None => self.step(Routed::External(Self::routed(key, command))) is Err,
                Some(aggregate) => (self.step(Routed::External(Self::routed(key, command))) is Err)
                    == rejected_by::<D>(&aggregate, &command),
            },
    ;
}

/// An external command whose row in `bounded_context!` says `facts: none`: it claims nothing of
/// the context, so its facts are true in every context. `bounded_context!` writes it for each such
/// command and Verus proves it from the block's `truthful`, so that an application shows such a
/// command truthful in one line (`context.facts_are_true(key, command)`), and needs no formula the
/// block writes.
#[diagnostic::on_unimplemented(
    message = "`{D}` is no external command of `{Self}` whose row says `facts: none`",
    note = "`bounded_context!` writes `NoFact` for each `external` command whose row says `facts: none`; a command whose row states a fact is read with `work::ReadsFacts`, which gives it with its facts true"
)]
pub trait NoFact<D: NoFieldFromFacts>: Meets<D> {
    /// The command, sent with any key, is truthful in this context.
    proof fn facts_are_true(self, key: Self::Key, command: D)
        ensures
            self.truthful(&Self::routed(key, command)),
    ;
}

/// The aggregate a command on a table (`on`) meets under `id`: the one stored there; `None` where
/// none is, and the command is rejected before it is decided. What `handled_in` decides on, and
/// what `Meets::meets` gives for such a command.
pub open spec fn held_in<K, S>(aggregates: Map<K, S>, id: K) -> Option<S> {
    if aggregates.contains_key(id) {
        Some(aggregates[id])
    } else {
        None
    }
}

/// The aggregate a command that creates one (`creates`) meets under `id`: the aggregate before
/// anything happened to it, its `initial()`, where the key is free; `None` where an aggregate is
/// stored there already, and the command is rejected before it is decided. What `created_in`
/// decides on, and what `Meets::meets` gives for such a command.
pub open spec fn free_in<K, S: Aggregate>(aggregates: Map<K, S>, id: K) -> Option<S> {
    if aggregates.contains_key(id) {
        None
    } else {
        Some(S::initial())
    }
}

/// One step of a command on a table of aggregates, the same for every command: the command's
/// decider decides on `met`, the aggregate the command meets under `id`; what it decides is stored
/// under `id` (`stored_in`), and its event is what happened, named by `id` as the bounded context
/// names it (`happened_on`). The table after the step and what happened; `None` where the decider
/// rejects the command. A decision of nothing stores nothing, since an aggregate changes only by
/// its events: the table stays as it was, and a free key stays free.
///
/// The table and what happened are two formulas of their own, each read from the decision, and
/// not two parts of one `match` on it: of the forms tried, this is the one with which the
/// examples' scenarios that Verus unfolds with fuel verify fastest (those proofs are
/// fragile).
pub open spec fn stepped_in<K, D: Decider, H: Happens<K, AggregateEventOf<D>>>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    met: D::Aggregate,
    command: D,
) -> Option<(Map<K, D::Aggregate>, Option<H>)> {
    if rejected_by::<D>(&met, &command) {
        None
    } else {
        Some(
            (
                stored_in::<K, D>(aggregates, id, met, command),
                happened_on::<K, D, H>(id, met, command),
            ),
        )
    }
}

/// The table after a decision that does not reject: the aggregate after its event stored under
/// `id`, or the table as it was where nothing happened.
pub open spec fn stored_in<K, D: Decider>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    met: D::Aggregate,
    command: D,
) -> Map<K, D::Aggregate> {
    match D::decided(&met, &command) {
        Ok(Some(event)) => aggregates.insert(id, met.evolved(D::aggregate_event(event))),
        Ok(None) => aggregates,
        Err(error) => aggregates,
    }
}

/// What a decision on the aggregate under `id` gives as what happened in the bounded context:
/// its one event, named by `id`, or nothing.
pub open spec fn happened_on<K, D: Decider, H: Happens<K, AggregateEventOf<D>>>(
    id: K,
    met: D::Aggregate,
    command: D,
) -> Option<H> {
    match D::decided(&met, &command) {
        Ok(Some(event)) => Some(H::of(id, D::aggregate_event(event))),
        Ok(None) => None,
        Err(error) => None,
    }
}

/// A command handled by the aggregate stored under `id` (`on`): one step on what the table holds
/// there (`held_in`). `None` when there is no such aggregate or the decider rejects the command.
pub open spec fn handled_in<K, D: Changes, H: Happens<K, AggregateEventOf<D>>>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
) -> Option<(Map<K, D::Aggregate>, Option<H>)> {
    if aggregates.contains_key(id) {
        stepped_in::<K, D, H>(aggregates, id, aggregates[id], command)
    } else {
        None
    }
}

/// A command that creates the aggregate stored under `id` (`creates`): one step on the
/// aggregate's `initial()` under a free key (`free_in`). `None` when the key is taken or the
/// decider rejects the command. An aggregate is stored exactly when something happened to it.
pub open spec fn created_in<K, D: Creates, H: Happens<K, AggregateEventOf<D>>>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
) -> Option<(Map<K, D::Aggregate>, Option<H>)> {
    if aggregates.contains_key(id) {
        None
    } else {
        stepped_in::<K, D, H>(aggregates, id, D::Aggregate::initial(), command)
    }
}

/// A command handled by an aggregate alone, named by no key (`on` an aggregate alone): the
/// aggregate after the decision and what happened, named by `()`. `None` when the decider rejects
/// the command.
pub open spec fn handled_alone<D: Changes, H: Happens<(), AggregateEventOf<D>>>(
    aggregate: D::Aggregate,
    command: D,
) -> Option<(D::Aggregate, Option<H>)> {
    match D::decided(&aggregate, &command) {
        Err(error) => None,
        Ok(None) => Some((aggregate, None)),
        Ok(Some(event)) => Some(
            (
                aggregate.evolved(D::aggregate_event(event)),
                Some(H::of((), D::aggregate_event(event))),
            ),
        ),
    }
}

/// Why `handled_in` gives `None`: no aggregate stands under `id` (`Unknown`), or the decision
/// on the one there rejects the command, with its error (`Rejected`). Read only where
/// `handled_in` is `None`; `table::handle_in` gives it, as code.
pub open spec fn refused_in<K, D: Changes>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
) -> NotHandled<D::Error> {
    if aggregates.contains_key(id) {
        NotHandled::Rejected(D::decided(&aggregates[id], &command)->Err_0)
    } else {
        NotHandled::Unknown
    }
}

/// Why `created_in` gives `None`: an aggregate stands already under `id` (`Taken`), or the
/// decision on the aggregate's `initial()` rejects the command, with its error (`Rejected`). Read
/// only where `created_in` is `None`; `table::create_in` gives it, as code.
pub open spec fn refused_creating<K, D: Creates>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
) -> NotHandled<D::Error> {
    if aggregates.contains_key(id) {
        NotHandled::Taken
    } else {
        NotHandled::Rejected(D::decided(&D::Aggregate::initial(), &command)->Err_0)
    }
}

/// Why `handled_alone` gives `None`: the error the decision on the aggregate rejects the command
/// with. Read only where `handled_alone` is `None`; `table::handle_alone` gives it, as code.
pub open spec fn refused_alone<D: Changes>(aggregate: D::Aggregate, command: D) -> D::Error {
    D::decided(&aggregate, &command)->Err_0
}

/// Every stored aggregate is consistent.
pub open spec fn each_consistent<K, S: Aggregate>(aggregates: Map<K, S>) -> bool {
    forall|id: K| #[trigger] aggregates.contains_key(id) ==> aggregates[id].consistent()
}

/// A handled command changes the one aggregate it names and keeps the others as they were; where
/// every aggregate was consistent, every aggregate is, and the one it names may follow the one
/// before (`Aggregate::transition`). It needs no guard: where the command is rejected, or the
/// table was not consistent, it says what holds of that alone.
pub proof fn lemma_handled_in<K, D: Changes, H: Happens<K, AggregateEventOf<D>>>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
)
    ensures
        handled_in::<K, D, H>(aggregates, id, command) matches Some((next, _)) ==> {
            &&& aggregates.contains_key(id)
            &&& next.dom() == aggregates.dom()
            &&& forall|other: K|
                other != id && #[trigger] aggregates.contains_key(other) ==> next[other]
                    == aggregates[other]
            &&& each_consistent(aggregates) ==> each_consistent(next) && aggregates[id].transition(
                &next[id],
            )
            &&& forall|keys: Seq<K>| #[trigger]
                listed_once(aggregates, keys) ==> listed_once(next, keys)
        },
{
    if each_consistent(aggregates) && aggregates.contains_key(id) && !rejected_by::<D>(
        &aggregates[id],
        &command,
    ) {
        lemma_handled::<D>(aggregates[id], command);
    }
    if aggregates.contains_key(id) {
        assert(aggregates.insert(id, aggregates[id]).dom() =~= aggregates.dom());
    }
}

/// A created aggregate is stored under a key that was free exactly when something happened to it,
/// and every other aggregate is as it was; where every aggregate was consistent, every aggregate
/// is. A decision of nothing leaves the table as it was. It needs no guard: where the command is
/// rejected, or the table was not consistent, it says what holds of that alone.
pub proof fn lemma_created_in<K, D: Creates, H: Happens<K, AggregateEventOf<D>>>(
    aggregates: Map<K, D::Aggregate>,
    id: K,
    command: D,
)
    ensures
        created_in::<K, D, H>(aggregates, id, command) matches Some((next, happened)) ==> {
            &&& !aggregates.contains_key(id)
            &&& next.contains_key(id) == (happened is Some)
            &&& next.dom() == (if next.contains_key(id) {
                aggregates.dom().insert(id)
            } else {
                aggregates.dom()
            })
            &&& forall|other: K| #[trigger]
                aggregates.contains_key(other) ==> next[other] == aggregates[other]
            &&& each_consistent(aggregates) ==> each_consistent(next)
            &&& forall|keys: Seq<K>| #[trigger]
                listed_once(aggregates, keys) ==> listed_once(
                    next,
                    if next.contains_key(id) {
                        keys.push(id)
                    } else {
                        keys
                    },
                )
        },
{
    if each_consistent(aggregates) && !aggregates.contains_key(id) && !rejected_by::<D>(
        &D::Aggregate::initial(),
        &command,
    ) {
        D::Aggregate::initial_is_consistent();
        lemma_handled::<D>(D::Aggregate::initial(), command);
    }
    if let Some((next, _)) = created_in::<K, D, H>(aggregates, id, command) {
        assert forall|keys: Seq<K>| #[trigger] listed_once(aggregates, keys) implies listed_once(
            next,
            if next.contains_key(id) {
                keys.push(id)
            } else {
                keys
            },
        ) by {
            if next.contains_key(id) {
                lemma_listed_once_created(aggregates, keys, next, id);
            }
        }
    }
}

/// A key not yet stored, added at the end of a list that holds every key of its table once, gives
/// a list that holds every key of the table with the key stored, once.
proof fn lemma_listed_once_created<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    next: Map<K, S>,
    id: K,
)
    requires
        listed_once(aggregates, keys),
        !aggregates.contains_key(id),
        next.dom() == aggregates.dom().insert(id),
    ensures
        listed_once(next, keys.push(id)),
{
    let pushed = keys.push(id);
    assert forall|i: int, j: int|
        0 <= i < pushed.len() && 0 <= j < pushed.len() && i != j implies pushed[i] != pushed[j] by {
        if i < keys.len() {
            assert(pushed[i] == keys[i]);
            assert(keys.contains(keys[i]));
        }
        if j < keys.len() {
            assert(pushed[j] == keys[j]);
            assert(keys.contains(keys[j]));
        }
    }
    assert forall|key: K|
        #![trigger next.contains_key(key)]
        #![trigger pushed.contains(key)]
        next.contains_key(key) <==> pushed.contains(key) by {
        if keys.contains(key) {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key;
            assert(pushed[i] == key);
        }
        if pushed.contains(key) && key != id {
            let i = choose|i: int| 0 <= i < pushed.len() && pushed[i] == key;
            assert(keys[i] == key);
        }
        assert(pushed[keys.len() as int] == id);
    }
}

/// A command handled by an aggregate alone: where the aggregate was consistent, it is after the
/// command, and may follow the one before. It needs no guard.
pub proof fn lemma_handled_alone<D: Changes, H: Happens<(), AggregateEventOf<D>>>(
    aggregate: D::Aggregate,
    command: D,
)
    ensures
        handled_alone::<D, H>(aggregate, command) matches Some((after, _)) ==> (
        aggregate.consistent() ==> after.consistent() && aggregate.transition(&after)),
{
    if aggregate.consistent() && !rejected_by::<D>(&aggregate, &command) {
        lemma_handled::<D>(aggregate, command);
    }
}

/// A table after one event of the aggregate under `key`: the event applied by `evolved` to the
/// aggregate stored there, or, where none is stored yet, to the aggregate's `initial()`, so that
/// the event of a command that creates its aggregate starts from the aggregate before anything
/// happened to it. Every other aggregate is as it was.
pub open spec fn applied_in<K, S: Aggregate>(aggregates: Map<K, S>, key: K, event: S::Event) -> Map<
    K,
    S,
> {
    let before = if aggregates.contains_key(key) {
        aggregates[key]
    } else {
        S::initial()
    };
    aggregates.insert(key, before.evolved(event))
}

/// Whether `keys`, the list of the keys of a table (`listed in`), holds every key the table
/// `aggregates` holds, each once, and nothing else: what a bounded context keeps of a table and its
/// list, part of `steady`. Each creation that stores an aggregate adds its key at the end of the
/// list (`lemma_created_in` says it is kept), and nothing else changes the list or the keys of the
/// table (`lemma_handled_in`).
pub open spec fn listed_once<K, S>(aggregates: Map<K, S>, keys: Seq<K>) -> bool {
    &&& keys.no_duplicates()
    &&& forall|key: K|
        #![trigger aggregates.contains_key(key)]
        #![trigger keys.contains(key)]
        aggregates.contains_key(key) <==> keys.contains(key)
}

/// The list of the keys of a table (`listed in`) after one event of the aggregate under `key`:
/// the key added at its end where the table holds no aggregate under it yet, since the event
/// stores the aggregate it creates; the list as it was where one is stored. The list is no
/// aggregate and has no event of its own: the events of its table give it back.
pub open spec fn listed_after<K, S>(keys: Seq<K>, aggregates: Map<K, S>, key: K) -> Seq<K> {
    if aggregates.contains_key(key) {
        keys
    } else {
        keys.push(key)
    }
}

/// The sum of `measure` over the aggregates of a table, taken along a list of its keys: what a
/// helper over a listed table adds up, as the lender's `outstanding_of` adds up what each loan in
/// `opened` owes, `sum_along(loans, ids, |loan: Loan| owed(loan))`. The measure is the domain's.
/// Each key counts once for each place it has in `keys`, so along the list a table keeps
/// (`listed_once`) each aggregate counts once. A step carries the sum through the lemmas below:
/// a key the list does not hold changes nothing (`lemma_sum_along_other`), an aggregate changed
/// changes it by the difference of its measure (`lemma_sum_along_changed`), an aggregate created
/// adds its measure (`lemma_sum_along_created`), and a list written out adds up
/// (`lemma_sum_along_one`).
pub open spec fn sum_along<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    measure: spec_fn(S) -> int,
) -> int
    decreases keys.len(),
{
    if keys.len() == 0 {
        0
    } else {
        sum_along(aggregates, keys.drop_last(), measure) + measure(aggregates[keys.last()])
    }
}

/// A list of one key adds up to the measure of its one aggregate: what a bounded context written
/// out with one aggregate in a list needs, wherever it is read (`broadcast use
/// lemma_sum_along_one;` beside the `bounded_context!`).
pub broadcast proof fn lemma_sum_along_one<K, S>(
    aggregates: Map<K, S>,
    key: K,
    measure: spec_fn(S) -> int,
)
    ensures
        #[trigger] sum_along(aggregates, seq![key], measure) == measure(aggregates[key]),
{
    reveal_with_fuel(sum_along, 2);
    assert(seq![key].drop_last() =~= Seq::<K>::empty());
}

/// An aggregate stored under a key the list does not hold changes nothing in the sum along it.
pub proof fn lemma_sum_along_other<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    id: K,
    aggregate: S,
    measure: spec_fn(S) -> int,
)
    requires
        !keys.contains(id),
    ensures
        sum_along(aggregates.insert(id, aggregate), keys, measure) == sum_along(
            aggregates,
            keys,
            measure,
        ),
    decreases keys.len(),
{
    if keys.len() > 0 {
        let rest = keys.drop_last();
        assert(keys[keys.len() - 1] == keys.last());
        if rest.contains(id) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == id;
            assert(keys[i] == id);
        }
        lemma_sum_along_other(aggregates, rest, id, aggregate, measure);
    }
}

/// An aggregate of a table changed, along the list that holds its table once, changes the sum by
/// the difference of its measure: what a step that changes one aggregate does to the sum.
pub proof fn lemma_sum_along_changed<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    id: K,
    aggregate: S,
    measure: spec_fn(S) -> int,
)
    requires
        listed_once(aggregates, keys),
        aggregates.contains_key(id),
    ensures
        sum_along(aggregates.insert(id, aggregate), keys, measure) == sum_along(
            aggregates,
            keys,
            measure,
        ) - measure(aggregates[id]) + measure(aggregate),
{
    lemma_sum_along_changed_once(aggregates, keys, id, aggregate, measure);
}

/// A key held once in a list: changing its aggregate changes the sum along the list by the
/// difference of its measure.
proof fn lemma_sum_along_changed_once<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    id: K,
    aggregate: S,
    measure: spec_fn(S) -> int,
)
    requires
        keys.no_duplicates(),
        keys.contains(id),
    ensures
        sum_along(aggregates.insert(id, aggregate), keys, measure) == sum_along(
            aggregates,
            keys,
            measure,
        ) - measure(aggregates[id]) + measure(aggregate),
    decreases keys.len(),
{
    let rest = keys.drop_last();
    let last = keys.len() - 1;
    assert(keys[last] == keys.last());
    if keys.last() == id {
        if rest.contains(id) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == id;
            assert(keys[i] == keys[last]);
        }
        lemma_sum_along_other(aggregates, rest, id, aggregate, measure);
    } else {
        let i = choose|i: int| 0 <= i < keys.len() && keys[i] == id;
        assert(rest[i] == id);
        assert forall|a: int, b: int|
            0 <= a < rest.len() && 0 <= b < rest.len() && a != b implies rest[a] != rest[b] by {
            assert(rest[a] == keys[a] && rest[b] == keys[b]);
        }
        lemma_sum_along_changed_once(aggregates, rest, id, aggregate, measure);
    }
}

/// An aggregate created under a key its table does not hold, added at the end of the list that
/// holds the table once (`lemma_created_in`), adds its measure to the sum: what a step that
/// creates an aggregate does to the sum.
pub proof fn lemma_sum_along_created<K, S>(
    aggregates: Map<K, S>,
    keys: Seq<K>,
    id: K,
    aggregate: S,
    measure: spec_fn(S) -> int,
)
    requires
        listed_once(aggregates, keys),
        !aggregates.contains_key(id),
    ensures
        sum_along(aggregates.insert(id, aggregate), keys.push(id), measure) == sum_along(
            aggregates,
            keys,
            measure,
        ) + measure(aggregate),
{
    assert(keys.push(id).drop_last() =~= keys);
    lemma_sum_along_other(aggregates, keys, id, aggregate, measure);
}

} // verus!
