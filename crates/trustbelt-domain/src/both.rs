//! Two bounded contexts as one, tied one way. `Both<A, B, L>` holds a context of each; a command,
//! an event, a request, a rejection of the pair is one of either side (`Either`), and a step of one
//! side leaves the other as it was. What ties them is `L`:
//!
//! - what a command of the left says of the right, a fact read in the right (`Tie::fact`);
//! - what an event of the left issues into the right, in the same unit of work (`Tie::then_left`);
//! - the invariants that read both (`Tie::holds`).
//!
//! The right never reads the left and issues nothing into it: ties run one way, as crates depend
//! one way, so each context is a crate proved alone. `BoundedContext`, `Chained`, `Sound` and
//! `Open` of the pair are proved here once for every pair, from the obligations of `Joint` and
//! `Link`, which whoever ties two contexts proves. A pair is a bounded context like any other, so
//! a whole of many contexts is a pair whose right is a pair, and `Finds` names one context of it
//! wherever it stands.

use crate::context::{BoundedContext, Chained, Routed, Sound};
#[cfg(verus_only)]
use crate::context::{
    Carried, RoutedOf, after_thens, begun, carried, events_in, fits, joined, leads_with,
    lemma_carried_reacts, lemma_linked_joined, lemma_nothing_happened, lemma_one_command_follows,
    lighter, linked, nothing_now, reached, sends, true_of,
};
#[cfg(verus_only)]
use crate::policy::Deferral;
use crate::policy::Then;
use vstd::prelude::*;

verus! {

/// One of two: what belongs to the left context of a pair, or to the right.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Either<L, R> {
    Left(L),
    Right(R),
}

/// One of three: an invariant of the left context, of the right, or one across the two.
pub enum Three<L, R, X> {
    Left(L),
    Right(R),
    Across(X),
}

/// Two bounded contexts side by side, and what ties them.
pub struct Both<A, B, L> {
    pub left: A,
    pub right: B,
    pub link: core::marker::PhantomData<L>,
}

/// What the policy of an event of a context issues.
pub type ThenOf<C> = Then<
    <C as BoundedContext>::Internal,
    <C as BoundedContext>::External,
    <C as BoundedContext>::Request,
>;

/// The external commands of a pair: one of either side.
pub type ExternalOfBoth<A, B> = Either<
    <A as BoundedContext>::External,
    <B as BoundedContext>::External,
>;

/// The internal commands of a pair: one of either side.
pub type InternalOfBoth<A, B> = Either<
    <A as BoundedContext>::Internal,
    <B as BoundedContext>::Internal,
>;

/// What happens in a pair: an event of either side.
pub type EventOfBoth<A, B> = Either<
    <A as BoundedContext>::DomainEvent,
    <B as BoundedContext>::DomainEvent,
>;

/// What a pair asks of the outside: a request of either side.
pub type RequestOfBoth<A, B> = Either<
    <A as BoundedContext>::Request,
    <B as BoundedContext>::Request,
>;

/// Why a pair rejects a command: a rejection of either side.
pub type RejectionOfBoth<A, B> = Either<
    <A as BoundedContext>::Rejection,
    <B as BoundedContext>::Rejection,
>;

/// What the policy of an event of a pair issues.
pub type ThenOfBoth<A, B> = Then<InternalOfBoth<A, B>, ExternalOfBoth<A, B>, RequestOfBoth<A, B>>;

/// The routed commands of a pair.
pub type RoutedOfBoth<A, B> = Routed<ExternalOfBoth<A, B>, InternalOfBoth<A, B>>;

/// The pair with another context on the left, the right as it was.
pub open spec fn put_left<A, B, L>(both: Both<A, B, L>, left: A) -> Both<A, B, L> {
    Both { left, right: both.right, link: both.link }
}

/// The pair with another context on the right, the left as it was.
pub open spec fn put_right<A, B, L>(both: Both<A, B, L>, right: B) -> Both<A, B, L> {
    Both { left: both.left, right, link: both.link }
}

/// What ties two contexts, as formulas.
pub trait Tie<A: BoundedContext, B: BoundedContext>: Sized {
    /// The invariants that read both contexts.
    type Invariant;

    /// Whether the pair keeps the named invariant.
    spec fn keeps(left: A, right: B, invariant: Self::Invariant) -> bool;

    /// Every invariant across the two, joined.
    spec fn holds(left: A, right: B) -> bool;

    /// For each invariant across, a pair of steady contexts that breaks it.
    spec fn broken(invariant: Self::Invariant) -> Option<(A, B)>;

    /// What a command of the left says of the right; `true` where it says nothing.
    spec fn fact(right: B, command: A::External) -> bool;

    /// What an event of the left issues into the right, after everything its own policy issues.
    spec fn then_left(happened: A::DomainEvent) -> Seq<ThenOf<B>>;

    /// A weight above that of every command `then_left` issues at once.
    spec fn heaviest() -> nat;

    /// The commands of the left whose chains never reach the right.
    spec fn calm() -> spec_fn(RoutedOf<A>) -> bool;
}

/// What the policy of the left issues, as the pair's.
pub open spec fn then_left<A: BoundedContext, B: BoundedContext>(then: ThenOf<A>) -> ThenOfBoth<
    A,
    B,
> {
    match then {
        Then::Now(command) => Then::Now(Either::Left(command)),
        Then::Attempt(command) => Then::Attempt(Either::Left(command)),
        Then::Outside(request) => Then::Outside(Either::Left(request)),
        Then::Later(command, why) => Then::Later(Either::Left(command), why),
    }
}

/// Each of `thens` of the left, as the pair's.
pub open spec fn thens_left<A: BoundedContext, B: BoundedContext>(thens: Seq<ThenOf<A>>) -> Seq<
    ThenOfBoth<A, B>,
> {
    Seq::new(thens.len(), |at: int| then_left::<A, B>(thens[at]))
}

/// Events of the left, as the pair's.
pub open spec fn events_left<A: BoundedContext, B: BoundedContext>(
    events: Seq<A::DomainEvent>,
) -> Seq<EventOfBoth<A, B>> {
    Seq::new(events.len(), |at: int| Either::Left(events[at]))
}

/// Requests of the left, as the pair's.
pub open spec fn requests_left<A: BoundedContext, B: BoundedContext>(
    requests: Seq<A::Request>,
) -> Seq<RequestOfBoth<A, B>> {
    Seq::new(requests.len(), |at: int| Either::Left(requests[at]))
}

/// Commands of the left put off, as the pair's.
pub open spec fn later_left<A: BoundedContext, B: BoundedContext>(
    later: Seq<(A::External, Deferral)>,
) -> Seq<(ExternalOfBoth<A, B>, Deferral)> {
    Seq::new(later.len(), |at: int| (Either::Left(later[at].0), later[at].1))
}

/// A history of external commands of the left, as the pair's.
pub open spec fn externals_left<A: BoundedContext, B: BoundedContext>(
    history: Seq<A::External>,
) -> Seq<ExternalOfBoth<A, B>> {
    Seq::new(history.len(), |at: int| Either::Left(history[at]))
}

/// A routed command of the left, as the pair's.
pub open spec fn routed_left<A: BoundedContext, B: BoundedContext>(
    routed: RoutedOf<A>,
) -> RoutedOfBoth<A, B> {
    match routed {
        Routed::External(command) => Routed::External(Either::Left(command)),
        Routed::Internal(command) => Routed::Internal(Either::Left(command)),
    }
}

/// One step of the left context, in the pair: the other side as it was.
pub open spec fn step_left<A: BoundedContext, B: BoundedContext, L>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
) -> Result<(Both<A, B, L>, Option<EventOfBoth<A, B>>), RejectionOfBoth<A, B>> {
    match both.left.step(routed) {
        Ok(done) => Ok(
            (
                put_left(both, done.0),
                match done.1 {
                    Some(event) => Some(Either::Left(event)),
                    None => None,
                },
            ),
        ),
        Err(why) => Err(Either::Left(why)),
    }
}

/// A chain of the left context alone, in the pair.
pub open spec fn carried_left<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    done: Carried<A>,
) -> Carried<Both<A, B, L>> {
    Carried {
        context: put_left(both, done.context),
        happened: events_left::<A, B>(done.happened),
        outbox: requests_left::<A, B>(done.outbox),
        later: later_left::<A, B>(done.later),
    }
}

/// A chain of the left, or its rejection, as the pair's.
pub open spec fn result_left<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    result: Result<Carried<A>, A::Rejection>,
) -> Result<Carried<Both<A, B, L>>, RejectionOfBoth<A, B>> {
    match result {
        Ok(done) => Ok(carried_left(both, done)),
        Err(why) => Err(Either::Left(why)),
    }
}

/// A chain joined to the chain inside it, in the pair.
pub proof fn lemma_joined_left<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    outer: Carried<A>,
    inner: Carried<A>,
)
    ensures
        joined(carried_left(both, outer), carried_left(put_left(both, outer.context), inner))
            == carried_left(both, joined(outer, inner)),
{
    let whole = joined(outer, inner);
    assert(events_left::<A, B>(whole.happened) =~= events_left::<A, B>(outer.happened)
        + events_left::<A, B>(inner.happened));
    assert(requests_left::<A, B>(whole.outbox) =~= requests_left::<A, B>(outer.outbox)
        + requests_left::<A, B>(inner.outbox));
    assert(later_left::<A, B>(whole.later) =~= later_left::<A, B>(outer.later) + later_left::<A, B>(
        inner.later,
    ));
}

/// What the policy of the right issues, or what the tie issues into the right, as the pair's.
pub open spec fn then_right<A: BoundedContext, B: BoundedContext>(then: ThenOf<B>) -> ThenOfBoth<
    A,
    B,
> {
    match then {
        Then::Now(command) => Then::Now(Either::Right(command)),
        Then::Attempt(command) => Then::Attempt(Either::Right(command)),
        Then::Outside(request) => Then::Outside(Either::Right(request)),
        Then::Later(command, why) => Then::Later(Either::Right(command), why),
    }
}

/// Each of `thens` of the right, as the pair's.
pub open spec fn thens_right<A: BoundedContext, B: BoundedContext>(thens: Seq<ThenOf<B>>) -> Seq<
    ThenOfBoth<A, B>,
> {
    Seq::new(thens.len(), |at: int| then_right::<A, B>(thens[at]))
}

/// Events of the right, as the pair's.
pub open spec fn events_right<A: BoundedContext, B: BoundedContext>(
    events: Seq<B::DomainEvent>,
) -> Seq<EventOfBoth<A, B>> {
    Seq::new(events.len(), |at: int| Either::Right(events[at]))
}

/// Requests of the right, as the pair's.
pub open spec fn requests_right<A: BoundedContext, B: BoundedContext>(
    requests: Seq<B::Request>,
) -> Seq<RequestOfBoth<A, B>> {
    Seq::new(requests.len(), |at: int| Either::Right(requests[at]))
}

/// Commands of the right put off, as the pair's.
pub open spec fn later_right<A: BoundedContext, B: BoundedContext>(
    later: Seq<(B::External, Deferral)>,
) -> Seq<(ExternalOfBoth<A, B>, Deferral)> {
    Seq::new(later.len(), |at: int| (Either::Right(later[at].0), later[at].1))
}

/// A history of external commands of the right, as the pair's.
pub open spec fn externals_right<A: BoundedContext, B: BoundedContext>(
    history: Seq<B::External>,
) -> Seq<ExternalOfBoth<A, B>> {
    Seq::new(history.len(), |at: int| Either::Right(history[at]))
}

/// A routed command of the right, as the pair's.
pub open spec fn routed_right<A: BoundedContext, B: BoundedContext>(
    routed: RoutedOf<B>,
) -> RoutedOfBoth<A, B> {
    match routed {
        Routed::External(command) => Routed::External(Either::Right(command)),
        Routed::Internal(command) => Routed::Internal(Either::Right(command)),
    }
}

/// One step of the right context, in the pair: the other side as it was.
pub open spec fn step_right<A: BoundedContext, B: BoundedContext, L>(
    both: Both<A, B, L>,
    routed: RoutedOf<B>,
) -> Result<(Both<A, B, L>, Option<EventOfBoth<A, B>>), RejectionOfBoth<A, B>> {
    match both.right.step(routed) {
        Ok(done) => Ok(
            (
                put_right(both, done.0),
                match done.1 {
                    Some(event) => Some(Either::Right(event)),
                    None => None,
                },
            ),
        ),
        Err(why) => Err(Either::Right(why)),
    }
}

/// A chain of the right context alone, in the pair.
pub open spec fn carried_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    done: Carried<B>,
) -> Carried<Both<A, B, L>> {
    Carried {
        context: put_right(both, done.context),
        happened: events_right::<A, B>(done.happened),
        outbox: requests_right::<A, B>(done.outbox),
        later: later_right::<A, B>(done.later),
    }
}

/// A chain of the right, or its rejection, as the pair's.
pub open spec fn result_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    result: Result<Carried<B>, B::Rejection>,
) -> Result<Carried<Both<A, B, L>>, RejectionOfBoth<A, B>> {
    match result {
        Ok(done) => Ok(carried_right(both, done)),
        Err(why) => Err(Either::Right(why)),
    }
}

/// A chain joined to the chain inside it, in the pair.
pub proof fn lemma_joined_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    outer: Carried<B>,
    inner: Carried<B>,
)
    ensures
        joined(carried_right(both, outer), carried_right(put_right(both, outer.context), inner))
            == carried_right(both, joined(outer, inner)),
{
    let whole = joined(outer, inner);
    assert(events_right::<A, B>(whole.happened) =~= events_right::<A, B>(outer.happened)
        + events_right::<A, B>(inner.happened));
    assert(requests_right::<A, B>(whole.outbox) =~= requests_right::<A, B>(outer.outbox)
        + requests_right::<A, B>(inner.outbox));
    assert(later_right::<A, B>(whole.later) =~= later_right::<A, B>(outer.later) + later_right::<
        A,
        B,
    >(inner.later));
}

/// Every command `thens` issues at once is one `calm` holds of.
pub open spec fn all_calm<A: BoundedContext>(
    thens: Seq<ThenOf<A>>,
    calm: spec_fn(RoutedOf<A>) -> bool,
) -> bool {
    forall|index: int|
        0 <= index < thens.len() ==> match #[trigger] thens[index] {
            Then::Now(command) | Then::Attempt(command) => calm(Routed::Internal(command)),
            Then::Outside(_) | Then::Later(_, _) => true,
        }
}

/// `calm` names commands of the left whose chains never reach the right: the event of a step of
/// one issues nothing into the right, and every command its policy issues at once is one of them.
pub open spec fn calm_closed<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    calm: spec_fn(RoutedOf<A>) -> bool,
) -> bool {
    forall|context: A, routed: RoutedOf<A>|
        #![trigger context.step(routed)]
        calm(routed) ==> match context.step(routed) {
            Ok((_, Some(event))) => L::then_left(event).len() == 0 && all_calm::<A>(
                A::reaction(event),
                calm,
            ),
            Ok((_, None)) | Err(_) => true,
        }
}

/// What every step of a calm command keeps, where the policy of its event issues calm commands
/// alone: `holds` is kept by the step, and the chain never leaves the calm commands.
pub open spec fn steps_keep_calm<C: BoundedContext>(
    holds: spec_fn(C) -> bool,
    calm: spec_fn(RoutedOf<C>) -> bool,
) -> bool {
    forall|context: C, routed: RoutedOf<C>|
        #![trigger context.step(routed)]
        holds(context) && calm(routed) ==> match context.step(routed) {
            Ok((after, happened)) => holds(after) && (happened matches Some(event) ==> all_calm::<
                C,
            >(C::reaction(event), calm)),
            Err(_) => true,
        }
}

/// What every step of a calm command keeps, the whole chain of a calm command keeps: a chain that
/// writes none of the tables a condition reads keeps it, and so does one that only adds to them
/// where the condition allows it. The footprint of a chain, said once.
pub proof fn lemma_carried_keeps_calm<C: BoundedContext>(
    holds: spec_fn(C) -> bool,
    calm: spec_fn(RoutedOf<C>) -> bool,
    context: C,
    routed: RoutedOf<C>,
)
    requires
        steps_keep_calm::<C>(holds, calm),
        holds(context),
        calm(routed),
    ensures
        carried(context, routed) matches Ok(done) ==> holds(done.context),
    decreases C::weight(routed), 1nat, 0nat,
{
    if let Ok(done) = context.step(routed) {
        if let Some(event) = done.1 {
            lemma_after_thens_keeps_calm::<C>(
                holds,
                calm,
                begun::<C>(done),
                C::reaction(event),
                C::weight(routed),
            );
        }
    }
}

/// `lemma_carried_keeps_calm` for the chain after `thens`.
pub proof fn lemma_after_thens_keeps_calm<C: BoundedContext>(
    holds: spec_fn(C) -> bool,
    calm: spec_fn(RoutedOf<C>) -> bool,
    so_far: Carried<C>,
    thens: Seq<ThenOf<C>>,
    bound: nat,
)
    requires
        steps_keep_calm::<C>(holds, calm),
        holds(so_far.context),
        all_calm::<C>(thens, calm),
    ensures
        after_thens(so_far, thens, bound) matches Ok(done) ==> holds(done.context),
    decreases bound, 0nat, thens.len(),
{
    if thens.len() > 0 {
        let rest = thens.drop_first();
        assert(thens.first() == thens[0]);
        assert forall|index: int| 0 <= index < rest.len() implies match #[trigger] rest[index] {
            Then::Now(command) | Then::Attempt(command) => calm(Routed::Internal(command)),
            Then::Outside(_) | Then::Later(_, _) => true,
        } by {
            assert(rest[index] == thens[index + 1]);
        }
        match thens.first() {
            Then::Now(command) => {
                let routed = Routed::<C::External, C::Internal>::Internal(command);
                if C::weight(routed) < bound {
                    lemma_carried_keeps_calm::<C>(holds, calm, so_far.context, routed);
                    if let Ok(inner) = carried(so_far.context, routed) {
                        lemma_after_thens_keeps_calm::<C>(
                            holds,
                            calm,
                            joined(so_far, inner),
                            rest,
                            bound,
                        );
                    }
                } else {
                    lemma_after_thens_keeps_calm::<C>(holds, calm, so_far, rest, bound);
                }
            },
            Then::Attempt(command) => {
                let routed = Routed::<C::External, C::Internal>::Internal(command);
                if C::weight(routed) < bound {
                    lemma_carried_keeps_calm::<C>(holds, calm, so_far.context, routed);
                    match carried(so_far.context, routed) {
                        Ok(inner) => {
                            lemma_after_thens_keeps_calm::<C>(
                                holds,
                                calm,
                                joined(so_far, inner),
                                rest,
                                bound,
                            );
                        },
                        Err(_) => {
                            lemma_after_thens_keeps_calm::<C>(holds, calm, so_far, rest, bound);
                        },
                    }
                } else {
                    lemma_after_thens_keeps_calm::<C>(holds, calm, so_far, rest, bound);
                }
            },
            Then::Outside(request) => {
                lemma_after_thens_keeps_calm::<C>(
                    holds,
                    calm,
                    Carried { outbox: so_far.outbox.push(request), ..so_far },
                    rest,
                    bound,
                );
            },
            Then::Later(routed, why) => {
                lemma_after_thens_keeps_calm::<C>(
                    holds,
                    calm,
                    Carried { later: so_far.later.push((routed, why)), ..so_far },
                    rest,
                    bound,
                );
            },
        }
    }
}

impl<A: BoundedContext, B: BoundedContext, L: Tie<A, B>> BoundedContext for Both<A, B, L> {
    type External = Either<A::External, B::External>;

    type Internal = Either<A::Internal, B::Internal>;

    type ExternalKind = Either<A::ExternalKind, B::ExternalKind>;

    type DomainEvent = Either<A::DomainEvent, B::DomainEvent>;

    type Request = Either<A::Request, B::Request>;

    type Rejection = Either<A::Rejection, B::Rejection>;

    type Actor = Either<A::Actor, B::Actor>;

    type Waiting = Either<A::Waiting, B::Waiting>;

    open spec fn initial() -> Self {
        Both { left: A::initial(), right: B::initial(), link: arbitrary() }
    }

    open spec fn steady(&self) -> bool {
        self.left.steady() && self.right.steady()
    }

    open spec fn sound(&self) -> bool {
        self.left.sound() && self.right.sound() && L::holds(self.left, self.right)
    }

    open spec fn truthful(&self, routed: &Self::External) -> bool {
        match *routed {
            Either::Left(command) => self.left.truthful(&command) && L::fact(self.right, command),
            Either::Right(command) => self.right.truthful(&command),
        }
    }

    open spec fn external_kind(routed: &Self::External) -> Self::ExternalKind {
        match *routed {
            Either::Left(command) => Either::Left(A::external_kind(&command)),
            Either::Right(command) => Either::Right(B::external_kind(&command)),
        }
    }

    open spec fn step(self, routed: Routed<Self::External, Self::Internal>) -> Result<
        (Self, Option<Self::DomainEvent>),
        Self::Rejection,
    > {
        match routed {
            Routed::External(Either::Left(command)) => step_left(self, Routed::External(command)),
            Routed::Internal(Either::Left(command)) => step_left(self, Routed::Internal(command)),
            Routed::External(Either::Right(command)) => step_right(self, Routed::External(command)),
            Routed::Internal(Either::Right(command)) => step_right(self, Routed::Internal(command)),
        }
    }

    open spec fn applied(self, happened: Self::DomainEvent) -> Self {
        match happened {
            Either::Left(event) => put_left(self, self.left.applied(event)),
            Either::Right(event) => put_right(self, self.right.applied(event)),
        }
    }

    open spec fn reaction(happened: Self::DomainEvent) -> Seq<
        Then<Self::Internal, Self::External, Self::Request>,
    > {
        match happened {
            Either::Left(event) => thens_left::<A, B>(A::reaction(event)) + thens_right::<A, B>(
                L::then_left(event),
            ),
            Either::Right(event) => thens_right::<A, B>(B::reaction(event)),
        }
    }

    open spec fn weight(routed: Routed<Self::External, Self::Internal>) -> nat {
        match routed {
            Routed::External(Either::Left(command)) => A::weight(Routed::External(command))
                + L::heaviest(),
            Routed::Internal(Either::Left(command)) => A::weight(Routed::Internal(command))
                + L::heaviest(),
            Routed::External(Either::Right(command)) => B::weight(Routed::External(command)),
            Routed::Internal(Either::Right(command)) => B::weight(Routed::Internal(command)),
        }
    }

    open spec fn permitted(actor: &Self::Actor, routed: &Self::External) -> bool {
        match (*actor, *routed) {
            (Either::Left(who), Either::Left(command)) => A::permitted(&who, &command),
            (Either::Right(who), Either::Right(command)) => B::permitted(&who, &command),
            (Either::Left(_), Either::Right(_)) | (Either::Right(_), Either::Left(_)) => false,
        }
    }

    open spec fn answers(request: Self::Request, routed: Self::External) -> bool {
        match (request, routed) {
            (Either::Left(asked), Either::Left(command)) => A::answers(asked, command),
            (Either::Right(asked), Either::Right(command)) => B::answers(asked, command),
            (Either::Left(_), Either::Right(_)) | (Either::Right(_), Either::Left(_)) => false,
        }
    }

    open spec fn awaited(&self, routed: &Self::External) -> Option<Self::Waiting> {
        match *routed {
            Either::Left(command) => match self.left.awaited(&command) {
                Some(waiting) => Some(Either::Left(waiting)),
                None => None,
            },
            Either::Right(command) => match self.right.awaited(&command) {
                Some(waiting) => Some(Either::Right(waiting)),
                None => None,
            },
        }
    }

    open spec fn asked_for(&self, happened: Self::DomainEvent) -> Seq<Self::Request> {
        match happened {
            Either::Left(event) => requests_left::<A, B>(self.left.asked_for(event)),
            Either::Right(event) => requests_right::<A, B>(self.right.asked_for(event)),
        }
    }
}

/// What a stretch of things issued sends, the stretch with another after it sends.
pub proof fn lemma_sends_prefix<C: BoundedContext>(
    first: Seq<ThenOf<C>>,
    second: Seq<ThenOf<C>>,
    request: C::Request,
)
    requires
        sends::<C>(first, request),
    ensures
        sends::<C>(first + second, request),
    decreases first.len(),
{
    let all = first + second;
    assert(all.first() == first.first());
    assert(all.drop_first() =~= first.drop_first() + second);
    if first.first() != Then::<C::Internal, C::External, C::Request>::Outside(request) {
        lemma_sends_prefix::<C>(first.drop_first(), second, request);
    }
}

/// What the policy of an event of the left sends, lifted into the pair, sends.
pub proof fn lemma_sends_left<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    thens: Seq<ThenOf<A>>,
    request: A::Request,
)
    requires
        sends::<A>(thens, request),
    ensures
        sends::<Both<A, B, L>>(thens_left::<A, B>(thens), Either::Left(request)),
    decreases thens.len(),
{
    let lifted = thens_left::<A, B>(thens);
    assert(lifted.first() == then_left::<A, B>(thens.first()));
    assert(lifted.drop_first() =~= thens_left::<A, B>(thens.drop_first()));
    if thens.first() != Then::<A::Internal, A::External, A::Request>::Outside(request) {
        lemma_sends_left::<A, B, L>(thens.drop_first(), request);
    }
}

/// What the policy of an event of the right sends, lifted into the pair, sends.
pub proof fn lemma_sends_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    thens: Seq<ThenOf<B>>,
    request: B::Request,
)
    requires
        sends::<B>(thens, request),
    ensures
        sends::<Both<A, B, L>>(thens_right::<A, B>(thens), Either::Right(request)),
    decreases thens.len(),
{
    let lifted = thens_right::<A, B>(thens);
    assert(lifted.first() == then_right::<A, B>(thens.first()));
    assert(lifted.drop_first() =~= thens_right::<A, B>(thens.drop_first()));
    if thens.first() != Then::<B::Internal, B::External, B::Request>::Outside(request) {
        lemma_sends_right::<A, B, L>(thens.drop_first(), request);
    }
}

/// A command of the right carried out in the pair is its chain in the right, the left as it was:
/// the right never reaches the left.
pub proof fn lemma_carried_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<B>,
)
    ensures
        carried::<Both<A, B, L>>(both, routed_right::<A, B>(routed)) == result_right(
            both,
            carried::<B>(both.right, routed),
        ),
    decreases B::weight(routed), 1nat, 0nat,
{
    let lifted = routed_right::<A, B>(routed);
    assert(both.step(lifted) == step_right(both, routed));
    assert(<Both<A, B, L> as BoundedContext>::weight(lifted) == B::weight(routed));
    match both.right.step(routed) {
        Err(_) => {},
        Ok(done) => {
            let after = put_right(both, done.0);
            match done.1 {
                None => {
                    assert(events_right::<A, B>(events_in(done.1)) =~= events_in::<
                        EventOfBoth<A, B>,
                    >(None));
                    assert(requests_right::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(later_right::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(carried_right(both, begun::<B>(done)) == begun::<Both<A, B, L>>(
                        (after, None),
                    ));
                },
                Some(event) => {
                    assert(events_right::<A, B>(events_in(done.1)) =~= events_in(
                        Some(Either::<A::DomainEvent, B::DomainEvent>::Right(event)),
                    ));
                    assert(requests_right::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(later_right::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(carried_right(both, begun::<B>(done)) == begun::<Both<A, B, L>>(
                        (after, Some(Either::Right(event))),
                    ));
                    assert(<Both<A, B, L> as BoundedContext>::reaction(Either::Right(event))
                        == thens_right::<A, B>(B::reaction(event)));
                    lemma_after_thens_right::<A, B, L>(
                        both,
                        begun::<B>(done),
                        B::reaction(event),
                        B::weight(routed),
                    );
                },
            }
        },
    }
}

/// `lemma_carried_right` for the chain after `thens`.
pub proof fn lemma_after_thens_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    so_far: Carried<B>,
    thens: Seq<ThenOf<B>>,
    bound: nat,
)
    ensures
        after_thens::<Both<A, B, L>>(carried_right(both, so_far), thens_right::<A, B>(thens), bound)
            == result_right(both, after_thens::<B>(so_far, thens, bound)),
    decreases bound, 0nat, thens.len(),
{
    let lifted = thens_right::<A, B>(thens);
    let here = carried_right(both, so_far);
    if thens.len() > 0 {
        let rest = thens.drop_first();
        assert(lifted.first() == then_right::<A, B>(thens.first()));
        assert(lifted.drop_first() =~= thens_right::<A, B>(rest));
        let now = put_right(both, so_far.context);
        assert(here.context == now);
        match thens.first() {
            Then::Now(command) => {
                let routed = Routed::<B::External, B::Internal>::Internal(command);
                assert(<Both<A, B, L> as BoundedContext>::weight(routed_right::<A, B>(routed))
                    == B::weight(routed));
                if B::weight(routed) < bound {
                    lemma_carried_right::<A, B, L>(now, routed);
                    match carried::<B>(so_far.context, routed) {
                        Err(_) => {},
                        Ok(inner) => {
                            lemma_joined_right::<A, B, L>(both, so_far, inner);
                            lemma_after_thens_right::<A, B, L>(
                                both,
                                joined(so_far, inner),
                                rest,
                                bound,
                            );
                        },
                    }
                } else {
                    lemma_after_thens_right::<A, B, L>(both, so_far, rest, bound);
                }
            },
            Then::Attempt(command) => {
                let routed = Routed::<B::External, B::Internal>::Internal(command);
                assert(<Both<A, B, L> as BoundedContext>::weight(routed_right::<A, B>(routed))
                    == B::weight(routed));
                if B::weight(routed) < bound {
                    lemma_carried_right::<A, B, L>(now, routed);
                    match carried::<B>(so_far.context, routed) {
                        Err(_) => {
                            lemma_after_thens_right::<A, B, L>(both, so_far, rest, bound);
                        },
                        Ok(inner) => {
                            lemma_joined_right::<A, B, L>(both, so_far, inner);
                            lemma_after_thens_right::<A, B, L>(
                                both,
                                joined(so_far, inner),
                                rest,
                                bound,
                            );
                        },
                    }
                } else {
                    lemma_after_thens_right::<A, B, L>(both, so_far, rest, bound);
                }
            },
            Then::Outside(request) => {
                let next = Carried { outbox: so_far.outbox.push(request), ..so_far };
                assert(requests_right::<A, B>(next.outbox) =~= here.outbox.push(
                    Either::Right(request),
                ));
                assert(carried_right(both, next) == Carried {
                    outbox: here.outbox.push(Either::Right(request)),
                    ..here
                });
                lemma_after_thens_right::<A, B, L>(both, next, rest, bound);
            },
            Then::Later(command, why) => {
                let next = Carried { later: so_far.later.push((command, why)), ..so_far };
                assert(later_right::<A, B>(next.later) =~= here.later.push(
                    (Either::Right(command), why),
                ));
                assert(carried_right(both, next) == Carried {
                    later: here.later.push((Either::Right(command), why)),
                    ..here
                });
                lemma_after_thens_right::<A, B, L>(both, next, rest, bound);
            },
        }
    }
}

/// A calm command of the left carried out in the pair is its chain in the left, the right as it
/// was: nothing its chain meets issues into the right.
pub proof fn lemma_carried_left_calm<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
    calm: spec_fn(RoutedOf<A>) -> bool,
)
    requires
        calm(routed),
        calm_closed::<A, B, L>(calm),
    ensures
        carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) == result_left(
            both,
            carried::<A>(both.left, routed),
        ),
    decreases A::weight(routed), 1nat, 0nat,
{
    let lifted = routed_left::<A, B>(routed);
    assert(both.step(lifted) == step_left(both, routed));
    assert(<Both<A, B, L> as BoundedContext>::weight(lifted) == A::weight(routed) + L::heaviest());
    match both.left.step(routed) {
        Err(_) => {},
        Ok(done) => {
            let after = put_left(both, done.0);
            match done.1 {
                None => {
                    assert(events_left::<A, B>(events_in(done.1)) =~= events_in::<
                        EventOfBoth<A, B>,
                    >(None));
                    assert(requests_left::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(later_left::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(carried_left(both, begun::<A>(done)) == begun::<Both<A, B, L>>(
                        (after, None),
                    ));
                },
                Some(event) => {
                    assert(events_left::<A, B>(events_in(done.1)) =~= events_in(
                        Some(Either::<A::DomainEvent, B::DomainEvent>::Left(event)),
                    ));
                    assert(requests_left::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(later_left::<A, B>(Seq::empty()) =~= Seq::empty());
                    assert(carried_left(both, begun::<A>(done)) == begun::<Both<A, B, L>>(
                        (after, Some(Either::Left(event))),
                    ));
                    assert(L::then_left(event).len() == 0);
                    assert(all_calm::<A>(A::reaction(event), calm));
                    assert(thens_right::<A, B>(L::then_left(event)) =~= Seq::empty());
                    assert(<Both<A, B, L> as BoundedContext>::reaction(Either::Left(event))
                        =~= thens_left::<A, B>(A::reaction(event)));
                    lemma_after_thens_left_calm::<A, B, L>(
                        both,
                        begun::<A>(done),
                        A::reaction(event),
                        A::weight(routed),
                        calm,
                    );
                },
            }
        },
    }
}

/// `lemma_carried_left_calm` for the chain after `thens`.
pub proof fn lemma_after_thens_left_calm<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    so_far: Carried<A>,
    thens: Seq<ThenOf<A>>,
    bound: nat,
    calm: spec_fn(RoutedOf<A>) -> bool,
)
    requires
        calm_closed::<A, B, L>(calm),
        all_calm::<A>(thens, calm),
    ensures
        after_thens::<Both<A, B, L>>(
            carried_left(both, so_far),
            thens_left::<A, B>(thens),
            bound + L::heaviest(),
        ) == result_left(both, after_thens::<A>(so_far, thens, bound)),
    decreases bound, 0nat, thens.len(),
{
    let lifted = thens_left::<A, B>(thens);
    let here = carried_left(both, so_far);
    if thens.len() > 0 {
        let rest = thens.drop_first();
        assert(lifted.first() == then_left::<A, B>(thens.first()));
        assert(lifted.drop_first() =~= thens_left::<A, B>(rest));
        assert(thens.first() == thens[0]);
        assert forall|index: int| 0 <= index < rest.len() implies match #[trigger] rest[index] {
            Then::Now(command) | Then::Attempt(command) => calm(Routed::Internal(command)),
            Then::Outside(_) | Then::Later(_, _) => true,
        } by {
            assert(rest[index] == thens[index + 1]);
        }
        let now = put_left(both, so_far.context);
        assert(here.context == now);
        match thens.first() {
            Then::Now(command) => {
                let routed = Routed::<A::External, A::Internal>::Internal(command);
                assert(<Both<A, B, L> as BoundedContext>::weight(routed_left::<A, B>(routed))
                    == A::weight(routed) + L::heaviest());
                if A::weight(routed) < bound {
                    lemma_carried_left_calm::<A, B, L>(now, routed, calm);
                    match carried::<A>(so_far.context, routed) {
                        Err(_) => {},
                        Ok(inner) => {
                            lemma_joined_left::<A, B, L>(both, so_far, inner);
                            lemma_after_thens_left_calm::<A, B, L>(
                                both,
                                joined(so_far, inner),
                                rest,
                                bound,
                                calm,
                            );
                        },
                    }
                } else {
                    lemma_after_thens_left_calm::<A, B, L>(both, so_far, rest, bound, calm);
                }
            },
            Then::Attempt(command) => {
                let routed = Routed::<A::External, A::Internal>::Internal(command);
                assert(<Both<A, B, L> as BoundedContext>::weight(routed_left::<A, B>(routed))
                    == A::weight(routed) + L::heaviest());
                if A::weight(routed) < bound {
                    lemma_carried_left_calm::<A, B, L>(now, routed, calm);
                    match carried::<A>(so_far.context, routed) {
                        Err(_) => {
                            lemma_after_thens_left_calm::<A, B, L>(both, so_far, rest, bound, calm);
                        },
                        Ok(inner) => {
                            lemma_joined_left::<A, B, L>(both, so_far, inner);
                            lemma_after_thens_left_calm::<A, B, L>(
                                both,
                                joined(so_far, inner),
                                rest,
                                bound,
                                calm,
                            );
                        },
                    }
                } else {
                    lemma_after_thens_left_calm::<A, B, L>(both, so_far, rest, bound, calm);
                }
            },
            Then::Outside(request) => {
                let next = Carried { outbox: so_far.outbox.push(request), ..so_far };
                assert(requests_left::<A, B>(next.outbox) =~= here.outbox.push(
                    Either::Left(request),
                ));
                assert(carried_left(both, next) == Carried {
                    outbox: here.outbox.push(Either::Left(request)),
                    ..here
                });
                lemma_after_thens_left_calm::<A, B, L>(both, next, rest, bound, calm);
            },
            Then::Later(command, why) => {
                let next = Carried { later: so_far.later.push((command, why)), ..so_far };
                assert(later_left::<A, B>(next.later) =~= here.later.push(
                    (Either::Left(command), why),
                ));
                assert(carried_left(both, next) == Carried {
                    later: here.later.push((Either::Left(command), why)),
                    ..here
                });
                lemma_after_thens_left_calm::<A, B, L>(both, next, rest, bound, calm);
            },
        }
    }
}

/// What a history of commands of the right reaches in the pair: what it reaches in the right,
/// beside the left before anything happened.
pub proof fn lemma_reached_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    history: Seq<B::External>,
)
    ensures
        reached::<Both<A, B, L>>(externals_right::<A, B>(history)) == match reached::<B>(history) {
            Some(context) => Some(put_right(<Both<A, B, L> as BoundedContext>::initial(), context)),
            None => None,
        },
    decreases history.len(),
{
    let lifted = externals_right::<A, B>(history);
    let start = <Both<A, B, L> as BoundedContext>::initial();
    if history.len() == 0 {
        assert(put_right(start, B::initial()) == start);
    } else {
        assert(lifted.drop_last() =~= externals_right::<A, B>(history.drop_last()));
        assert(lifted.last() == Either::<A::External, B::External>::Right(history.last()));
        lemma_reached_right::<A, B, L>(history.drop_last());
        if let Some(before) = reached::<B>(history.drop_last()) {
            let pair = put_right(start, before);
            let routed = Routed::<B::External, B::Internal>::External(history.last());
            assert(pair.truthful(&lifted.last()) == before.truthful(&history.last()));
            lemma_carried_right::<A, B, L>(pair, routed);
            assert(routed_right::<A, B>(routed) == Routed::<
                ExternalOfBoth<A, B>,
                InternalOfBoth<A, B>,
            >::External(lifted.last()));
        }
    }
}

/// What ties two contexts whose chains end: what the tie must show for the pair's chains to end
/// and to put off no command that carries a fact.
pub trait Joint<A: Chained, B: Chained>: Tie<A, B> {
    /// A command an event of the left issues into the right at once weighs less than `heaviest`.
    proof fn issued_weigh_less(happened: A::DomainEvent, index: int)
        requires
            0 <= index < Self::then_left(happened).len(),
        ensures
            lighter::<B>(Self::then_left(happened)[index], Self::heaviest()),
    ;

    /// A command the left puts off says nothing of the right.
    proof fn put_off_left(right: B, happened: A::DomainEvent, index: int)
        requires
            0 <= index < A::reaction(happened).len(),
        ensures
            A::reaction(happened)[index] matches Then::Later(command, _) ==> Self::fact(
                right,
                command,
            ),
    ;

    /// A command of the right that an event of the left puts off carries no fact.
    proof fn put_off_into_right(right: B, happened: A::DomainEvent, index: int)
        requires
            0 <= index < Self::then_left(happened).len(),
        ensures
            fits::<B>(right, Self::then_left(happened)[index]),
    ;
}

/// A stretch of things that issue nothing at once, then one command at once: the chain is that
/// command's, on the context the chain had, or its rejection.
pub proof fn lemma_after_quiet_then_one<C: BoundedContext>(
    so_far: Carried<C>,
    quiet: Seq<ThenOf<C>>,
    last: C::Internal,
    bound: nat,
)
    requires
        nothing_now::<C>(quiet),
        C::weight(Routed::Internal(last)) < bound,
    ensures
        match carried::<C>(so_far.context, Routed::Internal(last)) {
            Ok(inner) => after_thens::<C>(
                so_far,
                quiet + seq![Then::<C::Internal, C::External, C::Request>::Now(last)],
                bound,
            ) matches Ok(whole) && whole.context == inner.context,
            Err(rejection) => after_thens::<C>(
                so_far,
                quiet + seq![Then::<C::Internal, C::External, C::Request>::Now(last)],
                bound,
            ) == Err::<Carried<C>, C::Rejection>(rejection),
        },
    decreases quiet.len(),
{
    let one = seq![Then::<C::Internal, C::External, C::Request>::Now(last)];
    let all = quiet + one;
    if quiet.len() == 0 {
        assert(all =~= one);
        assert(one.first() == Then::<C::Internal, C::External, C::Request>::Now(last));
        assert(one.drop_first() =~= Seq::<ThenOf<C>>::empty());
        reveal_with_fuel(after_thens, 2);
    } else {
        let rest = quiet.drop_first();
        assert(all.first() == quiet.first());
        assert(quiet.first() == quiet[0]);
        assert(all.drop_first() =~= rest + one);
        assert forall|index: int| 0 <= index < rest.len() implies (#[trigger] rest[index] is Outside
            || rest[index] is Later) by {
            assert(rest[index] == quiet[index + 1]);
        }
        match quiet.first() {
            Then::Outside(request) => {
                lemma_after_quiet_then_one::<C>(
                    Carried { outbox: so_far.outbox.push(request), ..so_far },
                    rest,
                    last,
                    bound,
                );
            },
            Then::Later(routed, why) => {
                lemma_after_quiet_then_one::<C>(
                    Carried { later: so_far.later.push((routed, why)), ..so_far },
                    rest,
                    last,
                    bound,
                );
            },
            Then::Now(_) | Then::Attempt(_) => {},
        }
    }
}

/// A link of a chain of the left, in the pair: where the event of a command of the left issues
/// one command of the left at once, first in its row, and nothing into the right, the whole
/// command in the pair is its own step, then that one command's chain in the pair.
pub proof fn lemma_left_command_follows<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
    next: A::Internal,
)
    requires
        both.left.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& leads_with::<A>(A::reaction(done.1->Some_0), next)
            &&& A::weight(Routed::Internal(next)) < A::weight(routed)
            &&& L::then_left(done.1->Some_0).len() == 0
        },
    ensures
        match both.left.step(routed) {
            Err(why) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) == Err::<
                Carried<Both<A, B, L>>,
                RejectionOfBoth<A, B>,
            >(Either::Left(why)),
            Ok(done) => match carried::<Both<A, B, L>>(
                put_left(both, done.0),
                Routed::Internal(Either::Left(next)),
            ) {
                Ok(inner) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) matches Ok(
                    whole,
                ) && whole.context == inner.context,
                Err(rejection) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed))
                    == Err::<Carried<Both<A, B, L>>, RejectionOfBoth<A, B>>(rejection),
            },
        },
{
    let lifted = routed_left::<A, B>(routed);
    assert(both.step(lifted) == step_left(both, routed));
    assert(<Both<A, B, L> as BoundedContext>::weight(lifted) == A::weight(routed) + L::heaviest());
    if let Ok(done) = both.left.step(routed) {
        let event = done.1->Some_0;
        let own = thens_left::<A, B>(A::reaction(event));
        assert(thens_right::<A, B>(L::then_left(event)) =~= Seq::empty());
        assert(<Both<A, B, L> as BoundedContext>::reaction(Either::Left(event)) =~= own);
        assert(own[0] == then_left::<A, B>(A::reaction(event)[0]));
        assert forall|index: int| 1 <= index < own.len() implies (#[trigger] own[index] is Outside
            || own[index] is Later) by {
            assert(own[index] == then_left::<A, B>(A::reaction(event)[index]));
        }
    }
    lemma_one_command_follows::<Both<A, B, L>>(both, lifted, Either::Left(next));
}

/// The link of a chain of the left that crosses, in the pair: where the event of a command of
/// the left issues nothing at once in the left and one command into the right, the whole command
/// in the pair is its own step, then that command's chain in the right, the left as the step
/// left it; a rejection there rejects it all.
pub proof fn lemma_left_crosses<A: Chained, B: Chained, L: Joint<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
    entry: B::Internal,
)
    requires
        both.left.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& nothing_now::<A>(A::reaction(done.1->Some_0))
            &&& L::then_left(done.1->Some_0) =~= seq![
                Then::<B::Internal, B::External, B::Request>::Now(entry),
            ]
        },
    ensures
        match both.left.step(routed) {
            Err(why) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) == Err::<
                Carried<Both<A, B, L>>,
                RejectionOfBoth<A, B>,
            >(Either::Left(why)),
            Ok(done) => match carried::<B>(both.right, Routed::Internal(entry)) {
                Ok(inner) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) matches Ok(
                    whole,
                ) && whole.context == put_right(put_left(both, done.0), inner.context),
                Err(rejection) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed))
                    == Err::<Carried<Both<A, B, L>>, RejectionOfBoth<A, B>>(
                    Either::Right(rejection),
                ),
            },
        },
{
    let lifted = routed_left::<A, B>(routed);
    assert(both.step(lifted) == step_left(both, routed));
    assert(<Both<A, B, L> as BoundedContext>::weight(lifted) == A::weight(routed) + L::heaviest());
    if let Ok(done) = both.left.step(routed) {
        let event = done.1->Some_0;
        let after = put_left(both, done.0);
        let own = thens_left::<A, B>(A::reaction(event));
        let one = seq![
            Then::<InternalOfBoth<A, B>, ExternalOfBoth<A, B>, RequestOfBoth<A, B>>::Now(
                Either::Right(entry),
            ),
        ];
        assert(L::then_left(event)[0] == Then::<B::Internal, B::External, B::Request>::Now(entry));
        assert(thens_right::<A, B>(L::then_left(event)) =~= one);
        assert(<Both<A, B, L> as BoundedContext>::reaction(Either::Left(event)) =~= own + one);
        assert forall|index: int| 0 <= index < own.len() implies (#[trigger] own[index] is Outside
            || own[index] is Later) by {
            assert(own[index] == then_left::<A, B>(A::reaction(event)[index]));
        }
        L::issued_weigh_less(event, 0);
        assert(<Both<A, B, L> as BoundedContext>::weight(Routed::Internal(Either::Right(entry)))
            == B::weight(Routed::Internal(entry)));
        lemma_after_quiet_then_one::<Both<A, B, L>>(
            begun::<Both<A, B, L>>((after, Some(Either::Left(event)))),
            own,
            Either::Right(entry),
            A::weight(routed) + L::heaviest(),
        );
        lemma_carried_right::<A, B, L>(after, Routed::Internal(entry));
    }
}

/// The links of things none of which is carried out at once leave the context of the chain as
/// it was.
pub proof fn lemma_linked_quiet<C: BoundedContext>(so_far: Carried<C>, quiet: Seq<ThenOf<C>>)
    requires
        nothing_now::<C>(quiet),
    ensures
        linked(so_far, quiet) matches Ok(done) && done.context == so_far.context,
    decreases quiet.len(),
{
    if quiet.len() > 0 {
        let rest = quiet.drop_first();
        assert(quiet.first() == quiet[0]);
        assert forall|index: int| 0 <= index < rest.len() implies (#[trigger] rest[index] is Outside
            || rest[index] is Later) by {
            assert(rest[index] == quiet[index + 1]);
        }
        match quiet.first() {
            Then::Outside(request) => {
                lemma_linked_quiet::<C>(
                    Carried { outbox: so_far.outbox + seq![request], ..so_far },
                    rest,
                );
            },
            Then::Later(command, why) => {
                lemma_linked_quiet::<C>(
                    Carried { later: so_far.later + seq![(command, why)], ..so_far },
                    rest,
                );
            },
            Then::Now(_) | Then::Attempt(_) => {},
        }
    }
}

/// The links of what is issued into the right, in the pair, on a chain whose right is the
/// context of a chain of the right: the links of the same in the right alone, the left as it was;
/// a rejection there is the pair's.
pub proof fn lemma_linked_right<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    so_far: Carried<Both<A, B, L>>,
    alone: Carried<B>,
    thens: Seq<ThenOf<B>>,
)
    requires
        so_far.context.right == alone.context,
    ensures
        match linked::<B>(alone, thens) {
            Ok(inner) => linked::<Both<A, B, L>>(so_far, thens_right::<A, B>(thens)) matches Ok(
                whole,
            ) && whole.context == put_right(so_far.context, inner.context),
            Err(rejection) => linked::<Both<A, B, L>>(so_far, thens_right::<A, B>(thens)) == Err::<
                Carried<Both<A, B, L>>,
                RejectionOfBoth<A, B>,
            >(Either::Right(rejection)),
        },
    decreases thens.len(),
{
    let lifted = thens_right::<A, B>(thens);
    if thens.len() > 0 {
        let rest = thens.drop_first();
        assert(lifted.first() == then_right::<A, B>(thens.first()));
        assert(lifted.drop_first() =~= thens_right::<A, B>(rest));
        match thens.first() {
            Then::Now(command) => {
                let routed = Routed::<B::External, B::Internal>::Internal(command);
                lemma_carried_right::<A, B, L>(so_far.context, routed);
                if let Ok(inner) = carried::<B>(alone.context, routed) {
                    lemma_linked_right::<A, B, L>(
                        joined(so_far, carried_right(so_far.context, inner)),
                        joined(alone, inner),
                        rest,
                    );
                }
            },
            Then::Attempt(command) => {
                let routed = Routed::<B::External, B::Internal>::Internal(command);
                lemma_carried_right::<A, B, L>(so_far.context, routed);
                match carried::<B>(alone.context, routed) {
                    Ok(inner) => {
                        lemma_linked_right::<A, B, L>(
                            joined(so_far, carried_right(so_far.context, inner)),
                            joined(alone, inner),
                            rest,
                        );
                    },
                    Err(_) => {
                        lemma_linked_right::<A, B, L>(so_far, alone, rest);
                    },
                }
            },
            Then::Outside(request) => {
                lemma_linked_right::<A, B, L>(
                    Carried { outbox: so_far.outbox + seq![Either::Right(request)], ..so_far },
                    Carried { outbox: alone.outbox + seq![request], ..alone },
                    rest,
                );
            },
            Then::Later(command, why) => {
                lemma_linked_right::<A, B, L>(
                    Carried { later: so_far.later + seq![(Either::Right(command), why)], ..so_far },
                    Carried { later: alone.later + seq![(command, why)], ..alone },
                    rest,
                );
            },
        }
    }
}

/// The link of a chain of the left that crosses, in the pair, for whatever the tie issues: where
/// the event of a command of the left issues nothing at once in the left, the whole command in
/// the pair is its own step, then everything the tie issues into the right (several commands at
/// once among them), carried out in the right alone on the right as it was, in order (`linked`),
/// the left as the step left it; a rejection there rejects it all. The links in the right are
/// walked one at a time with `lemma_link`.
pub proof fn lemma_left_crosses_all<A: Chained, B: Chained, L: Joint<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
)
    requires
        both.left.step(routed) matches Ok(done) ==> {
            &&& done.1 is Some
            &&& nothing_now::<A>(A::reaction(done.1->Some_0))
        },
    ensures
        match both.left.step(routed) {
            Err(why) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) == Err::<
                Carried<Both<A, B, L>>,
                RejectionOfBoth<A, B>,
            >(Either::Left(why)),
            Ok(done) => match linked::<B>(
                Carried {
                    context: both.right,
                    happened: Seq::empty(),
                    outbox: Seq::empty(),
                    later: Seq::empty(),
                },
                L::then_left(done.1->Some_0),
            ) {
                Ok(inner) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed)) matches Ok(
                    whole,
                ) && whole.context == put_right(put_left(both, done.0), inner.context),
                Err(rejection) => carried::<Both<A, B, L>>(both, routed_left::<A, B>(routed))
                    == Err::<Carried<Both<A, B, L>>, RejectionOfBoth<A, B>>(
                    Either::Right(rejection),
                ),
            },
        },
{
    let lifted = routed_left::<A, B>(routed);
    assert(both.step(lifted) == step_left(both, routed));
    lemma_carried_reacts::<Both<A, B, L>>(both, lifted);
    if let Ok(done) = both.left.step(routed) {
        let event = done.1->Some_0;
        let after = put_left(both, done.0);
        let own = thens_left::<A, B>(A::reaction(event));
        let across = thens_right::<A, B>(L::then_left(event));
        assert(<Both<A, B, L> as BoundedContext>::reaction(Either::Left(event)) == own + across);
        assert forall|index: int| 0 <= index < own.len() implies (#[trigger] own[index] is Outside
            || own[index] is Later) by {
            assert(own[index] == then_left::<A, B>(A::reaction(event)[index]));
        }
        let start = begun::<Both<A, B, L>>((after, Some(Either::Left(event))));
        lemma_linked_joined::<Both<A, B, L>>(start, own, across);
        lemma_linked_quiet::<Both<A, B, L>>(start, own);
        let quiet = linked::<Both<A, B, L>>(start, own)->Ok_0;
        lemma_linked_right::<A, B, L>(
            quiet,
            Carried {
                context: both.right,
                happened: Seq::empty(),
                outbox: Seq::empty(),
                later: Seq::empty(),
            },
            L::then_left(event),
        );
    }
}

/// The thing at `index` of what an event of the left issues in the pair: its own policy's, then
/// the tie's.
proof fn lemma_reaction_left_at<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(
    event: A::DomainEvent,
    index: int,
)
    requires
        0 <= index < <Both<A, B, L> as BoundedContext>::reaction(Either::Left(event)).len(),
    ensures
        <Both<A, B, L> as BoundedContext>::reaction(Either::Left(event)).len() == A::reaction(
            event,
        ).len() + L::then_left(event).len(),
        index < A::reaction(event).len() ==> <Both<A, B, L> as BoundedContext>::reaction(
            Either::Left(event),
        )[index] == then_left::<A, B>(A::reaction(event)[index]),
        index >= A::reaction(event).len() ==> <Both<A, B, L> as BoundedContext>::reaction(
            Either::Left(event),
        )[index] == then_right::<A, B>(L::then_left(event)[index - A::reaction(event).len()]),
{
}

/// `Chained::issued_commands_weigh_less` of the pair, for a step of the left.
proof fn lemma_lighter_left<A: Chained, B: Chained, L: Joint<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
    index: int,
)
    requires
        both.left.step(routed) is Ok,
        both.left.step(routed)->Ok_0.1 is Some,
        0 <= index < <Both<A, B, L> as BoundedContext>::reaction(
            Either::Left(both.left.step(routed)->Ok_0.1->Some_0),
        ).len(),
    ensures
        lighter::<Both<A, B, L>>(
            <Both<A, B, L> as BoundedContext>::reaction(
                Either::Left(both.left.step(routed)->Ok_0.1->Some_0),
            )[index],
            A::weight(routed) + L::heaviest(),
        ),
{
    let event = both.left.step(routed)->Ok_0.1->Some_0;
    lemma_reaction_left_at::<A, B, L>(event, index);
    if index < A::reaction(event).len() {
        both.left.issued_commands_weigh_less(routed, index);
    } else {
        L::issued_weigh_less(event, index - A::reaction(event).len());
    }
}

/// `Chained::waiting_is_asked_for` of the pair, for a step of the left.
proof fn lemma_waiting_left<A: Chained, B: Chained, L: Joint<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<A>,
    at: int,
)
    requires
        both.step(routed_left::<A, B>(routed)) is Ok,
        both.step(routed_left::<A, B>(routed))->Ok_0.1 is Some,
        0 <= at < both.step(routed_left::<A, B>(routed))->Ok_0.0.asked_for(
            both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0,
        ).len(),
    ensures
        sends::<Both<A, B, L>>(
            <Both<A, B, L> as BoundedContext>::reaction(
                both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0,
            ),
            both.step(routed_left::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
        ) || (both.asked_for(both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0).contains(
            both.step(routed_left::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
        ) && !(routed_left::<A, B>(routed) matches Routed::External(sent) && <Both<
            A,
            B,
            L,
        > as BoundedContext>::answers(
            both.step(routed_left::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_left::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
            sent,
        ))),
{
    let lifted = routed_left::<A, B>(routed);
    assert(both.step(lifted) == step_left(both, routed));
    let done = both.left.step(routed)->Ok_0;
    let event = done.1->Some_0;
    let asked = done.0.asked_for(event)[at];
    both.left.waiting_is_asked_for(routed, at);
    if sends::<A>(A::reaction(event), asked) {
        let own = thens_left::<A, B>(A::reaction(event));
        let across = thens_right::<A, B>(L::then_left(event));
        lemma_sends_left::<A, B, L>(A::reaction(event), asked);
        lemma_sends_prefix::<Both<A, B, L>>(own, across, Either::Left(asked));
    } else {
        let before = both.left.asked_for(event);
        let found = choose|found: int| 0 <= found < before.len() && before[found] == asked;
        assert(requests_left::<A, B>(before)[found] == Either::<A::Request, B::Request>::Left(
            asked,
        ));
    }
}

/// `Chained::waiting_is_asked_for` of the pair, for a step of the right.
proof fn lemma_waiting_right<A: Chained, B: Chained, L: Joint<A, B>>(
    both: Both<A, B, L>,
    routed: RoutedOf<B>,
    at: int,
)
    requires
        both.step(routed_right::<A, B>(routed)) is Ok,
        both.step(routed_right::<A, B>(routed))->Ok_0.1 is Some,
        0 <= at < both.step(routed_right::<A, B>(routed))->Ok_0.0.asked_for(
            both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0,
        ).len(),
    ensures
        sends::<Both<A, B, L>>(
            <Both<A, B, L> as BoundedContext>::reaction(
                both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0,
            ),
            both.step(routed_right::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
        ) || (both.asked_for(both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0).contains(
            both.step(routed_right::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
        ) && !(routed_right::<A, B>(routed) matches Routed::External(sent) && <Both<
            A,
            B,
            L,
        > as BoundedContext>::answers(
            both.step(routed_right::<A, B>(routed))->Ok_0.0.asked_for(
                both.step(routed_right::<A, B>(routed))->Ok_0.1->Some_0,
            )[at],
            sent,
        ))),
{
    let lifted = routed_right::<A, B>(routed);
    assert(both.step(lifted) == step_right(both, routed));
    let done = both.right.step(routed)->Ok_0;
    let event = done.1->Some_0;
    let asked = done.0.asked_for(event)[at];
    both.right.waiting_is_asked_for(routed, at);
    if sends::<B>(B::reaction(event), asked) {
        lemma_sends_right::<A, B, L>(B::reaction(event), asked);
    } else {
        let before = both.right.asked_for(event);
        let found = choose|found: int| 0 <= found < before.len() && before[found] == asked;
        assert(requests_right::<A, B>(before)[found] == Either::<A::Request, B::Request>::Right(
            asked,
        ));
    }
}

impl<A: Chained, B: Chained, L: Joint<A, B>> Chained for Both<A, B, L> {
    proof fn step_keeps_steady(self, routed: RoutedOf<Self>) {
        match routed {
            Routed::External(Either::Left(command)) => {
                self.left.step_keeps_steady(Routed::External(command));
            },
            Routed::Internal(Either::Left(command)) => {
                self.left.step_keeps_steady(Routed::Internal(command));
            },
            Routed::External(Either::Right(command)) => {
                self.right.step_keeps_steady(Routed::External(command));
            },
            Routed::Internal(Either::Right(command)) => {
                self.right.step_keeps_steady(Routed::Internal(command));
            },
        }
    }

    proof fn step_is_what_happened(self, routed: RoutedOf<Self>) {
        match routed {
            Routed::External(Either::Left(command)) => {
                self.left.step_is_what_happened(Routed::External(command));
            },
            Routed::Internal(Either::Left(command)) => {
                self.left.step_is_what_happened(Routed::Internal(command));
            },
            Routed::External(Either::Right(command)) => {
                self.right.step_is_what_happened(Routed::External(command));
            },
            Routed::Internal(Either::Right(command)) => {
                self.right.step_is_what_happened(Routed::Internal(command));
            },
        }
    }

    proof fn put_off_commands_carry_no_facts(self, happened: Self::DomainEvent, index: int) {
        match happened {
            Either::Left(event) => {
                lemma_reaction_left_at::<A, B, L>(event, index);
                if index < A::reaction(event).len() {
                    self.left.put_off_commands_carry_no_facts(event, index);
                    L::put_off_left(self.right, event, index);
                } else {
                    L::put_off_into_right(self.right, event, index - A::reaction(event).len());
                }
            },
            Either::Right(event) => {
                self.right.put_off_commands_carry_no_facts(event, index);
            },
        }
    }

    proof fn issued_commands_weigh_less(self, routed: RoutedOf<Self>, index: int) {
        match routed {
            Routed::External(Either::Left(command)) => {
                lemma_lighter_left(self, Routed::External(command), index);
            },
            Routed::Internal(Either::Left(command)) => {
                lemma_lighter_left(self, Routed::Internal(command), index);
            },
            Routed::External(Either::Right(command)) => {
                self.right.issued_commands_weigh_less(Routed::External(command), index);
            },
            Routed::Internal(Either::Right(command)) => {
                self.right.issued_commands_weigh_less(Routed::Internal(command), index);
            },
        }
    }

    proof fn waiting_is_asked_for(self, routed: RoutedOf<Self>, at: int) {
        match routed {
            Routed::External(Either::Left(command)) => {
                lemma_waiting_left(self, Routed::External(command), at);
            },
            Routed::Internal(Either::Left(command)) => {
                lemma_waiting_left(self, Routed::Internal(command), at);
            },
            Routed::External(Either::Right(command)) => {
                lemma_waiting_right(self, Routed::External(command), at);
            },
            Routed::Internal(Either::Right(command)) => {
                lemma_waiting_right(self, Routed::Internal(command), at);
            },
        }
    }
}

/// What a context opens to the contexts tied to it: the internal commands they may issue into it
/// at once (its entries), where each is taken, and what their examples suppose of it.
pub trait Open: Sound {
    /// Whether another context may issue this internal command at once.
    spec fn entry(command: Self::Internal) -> bool;

    /// Where an entry is taken: what whoever issues it shows first.
    spec fn admits(&self, command: Self::Internal) -> bool;

    /// A weight above that of every entry.
    spec fn deepest() -> nat;

    /// What the examples of the contexts tied to this one suppose of it.
    spec fn stands(&self) -> bool;

    /// The commands that build what stands.
    spec fn stage() -> Seq<Self::External>;

    proof fn entries_weigh_less(command: Self::Internal)
        requires
            Self::entry(command),
        ensures
            Self::weight(Routed::Internal(command)) < Self::deepest(),
    ;

    /// The stage is carried out, and what stands does.
    proof fn staged()
        ensures
            reached::<Self>(Self::stage()) matches Some(context) && context.stands(),
    ;

    /// An entry taken where it is admitted is carried out whole, leaves the context sound, and
    /// keeps what stands.
    proof fn entered(self, command: Self::Internal)
        requires
            self.sound(),
            Self::entry(command),
            self.admits(command),
        ensures
            carried(self, Routed::Internal(command)) matches Ok(done) && done.context.sound() && (
            self.stands() ==> done.context.stands()),
    ;
}

/// `kept` is kept by every entry of the context taken where it is admitted.
pub open spec fn kept_by_entries<B: Open>(kept: spec_fn(B) -> bool) -> bool {
    forall|context: B, command: B::Internal|
        #![trigger context.admits(command), kept(context)]
        context.sound() && kept(context) && B::entry(command) && context.admits(command) ==> (
        carried(context, Routed::Internal(command)) matches Ok(done) ==> kept(done.context))
}

/// `kept` is kept by every external command of the context carried out where its facts are true.
pub open spec fn kept_by_commands<B: BoundedContext>(kept: spec_fn(B) -> bool) -> bool {
    forall|context: B, command: B::External|
        #![trigger context.truthful(&command), kept(context)]
        context.sound() && kept(context) && context.truthful(&command) ==> (carried(
            context,
            Routed::External(command),
        ) matches Ok(done) ==> kept(done.context))
}

/// `after` is `before` with entries taken, each where it is admitted: whatever every entry
/// keeps, `after` keeps.
pub open spec fn issued_into<B: Open>(before: B, after: B) -> bool {
    forall|kept: spec_fn(B) -> bool|
        kept_by_entries::<B>(kept) && kept(before) ==> #[trigger] kept(after)
}

/// One entry taken where it is admitted.
pub proof fn lemma_issued_one<B: Open>(before: B, command: B::Internal)
    requires
        before.sound(),
        B::entry(command),
        before.admits(command),
    ensures
        carried(before, Routed::Internal(command)) matches Ok(done) && issued_into(
            before,
            done.context,
        ),
{
    before.entered(command);
}

/// One stretch of entries after another.
pub proof fn lemma_issued_then<B: Open>(before: B, between: B, after: B)
    requires
        issued_into(before, between),
        issued_into(between, after),
    ensures
        issued_into(before, after),
{
}

/// Entries leave a sound context sound, and keep what stands.
pub proof fn lemma_issued_sound<B: Open>(before: B, after: B)
    requires
        before.sound(),
        issued_into(before, after),
    ensures
        after.sound(),
        before.stands() ==> after.stands(),
{
    let sound = |context: B| context.sound();
    assert(kept_by_entries::<B>(sound)) by {
        assert forall|context: B, command: B::Internal|
            #![trigger context.admits(command), sound(context)]
            context.sound() && sound(context) && B::entry(command) && context.admits(
                command,
            ) implies (carried(context, Routed::Internal(command)) matches Ok(done) ==> sound(
            done.context,
        )) by {
            context.entered(command);
        }
    }
    assert(sound(before));
    assert(sound(after));
    let stands = |context: B| context.stands();
    assert(kept_by_entries::<B>(stands)) by {
        assert forall|context: B, command: B::Internal|
            #![trigger context.admits(command), stands(context)]
            context.sound() && stands(context) && B::entry(command) && context.admits(
                command,
            ) implies (carried(context, Routed::Internal(command)) matches Ok(done) ==> stands(
            done.context,
        )) by {
            context.entered(command);
        }
    }
    if before.stands() {
        assert(stands(before));
        assert(stands(after));
    }
}

/// A command of the left carried out in the pair does to the left what it does in the left
/// alone, is rejected where it is rejected there, changes the right by entries alone, and keeps
/// the invariants across.
pub open spec fn faithful<A: BoundedContext, B: Open, L: Tie<A, B>>(
    both: Both<A, B, L>,
    command: A::External,
) -> bool {
    match carried::<A>(both.left, Routed::External(command)) {
        Err(_) => carried::<Both<A, B, L>>(both, Routed::External(Either::Left(command))) is Err,
        Ok(alone) => carried::<Both<A, B, L>>(
            both,
            Routed::External(Either::Left(command)),
        ) matches Ok(done) && done.context.left == alone.context && issued_into(
            both.right,
            done.context.right,
        ) && L::holds(done.context.left, done.context.right),
    }
}

/// The tie of two sound contexts holds: the obligations of whoever ties them.
pub trait Link<A: Open, B: Open>: Joint<A, B> {
    proof fn holds_is_every_kept(left: A, right: B)
        ensures
            Self::holds(left, right) <==> forall|invariant: Self::Invariant| #[trigger]
                Self::keeps(left, right, invariant),
    ;

    proof fn broken_is_broken(invariant: Self::Invariant)
        ensures
            match Self::broken(invariant) {
                Some(pair) => pair.0.steady() && pair.1.steady() && !Self::keeps(
                    pair.0,
                    pair.1,
                    invariant,
                ),
                None => forall|left: A, right: B|
                    left.steady() && right.steady() ==> #[trigger] Self::keeps(
                        left,
                        right,
                        invariant,
                    ),
            },
    ;

    proof fn initial_holds()
        ensures
            Self::holds(A::initial(), B::initial()),
    ;

    /// The calm commands never reach the right.
    proof fn calm_is_closed()
        ensures
            calm_closed::<A, B, Self>(Self::calm()),
    ;

    /// The chain of an entry of the left stays in the left.
    proof fn entries_stay(command: A::Internal)
        requires
            A::entry(command),
        ensures
            Self::calm()(Routed::Internal(command)),
    ;

    /// Every command of the left, carried out in a sound pair where its facts are true, is
    /// `faithful`.
    proof fn left_runs(both: Both<A, B, Self>, command: A::External)
        requires
            both.sound(),
            both.truthful(&Either::Left(command)),
        ensures
            faithful(both, command),
    ;

    /// No entry of the left breaks an invariant across.
    proof fn left_enters(left: A, right: B, command: A::Internal)
        requires
            left.sound(),
            right.sound(),
            Self::holds(left, right),
            A::entry(command),
            left.admits(command),
        ensures
            carried(left, Routed::Internal(command)) matches Ok(done) ==> Self::holds(
                done.context,
                right,
            ),
    ;

    /// No command of the right breaks an invariant across, once its chain is carried out.
    proof fn right_keeps(left: A, right: B, routed: B::External)
        requires
            left.sound(),
            right.sound(),
            Self::holds(left, right),
            right.truthful(&routed),
        ensures
            carried(right, Routed::External(routed)) matches Ok(done) ==> Self::holds(
                left,
                done.context,
            ),
    ;

    /// No entry of the right breaks an invariant across.
    proof fn right_enters(left: A, right: B, command: B::Internal)
        requires
            left.sound(),
            right.sound(),
            Self::holds(left, right),
            B::entry(command),
            right.admits(command),
        ensures
            carried(right, Routed::Internal(command)) matches Ok(done) ==> Self::holds(
                left,
                done.context,
            ),
    ;

    /// Where the right stands, each command of the stage of the left says of it what is true.
    proof fn stage_fits(right: B, at: int)
        requires
            right.sound(),
            right.stands(),
            0 <= at < A::stage().len(),
        ensures
            Self::fact(right, A::stage()[at]),
    ;

    /// Where the right stands, each command of each example of the left says of it what is true.
    proof fn example_fits(right: B, kind: A::ExternalKind, at: int)
        requires
            right.sound(),
            right.stands(),
            0 <= at <= A::carried_example(kind).0.len(),
        ensures
            Self::fact(
                right,
                if at < A::carried_example(kind).0.len() {
                    A::carried_example(kind).0[at]
                } else {
                    A::carried_example(kind).2
                },
            ),
    ;
}

/// `Link::left_runs` for a command whose chain never reaches the right: what is left to show is
/// that the left it leaves keeps the invariants across with the right as it was.
pub proof fn lemma_left_runs_calm<A: BoundedContext, B: Open, L: Tie<A, B>>(
    both: Both<A, B, L>,
    command: A::External,
    calm: spec_fn(RoutedOf<A>) -> bool,
)
    requires
        calm(Routed::External(command)),
        calm_closed::<A, B, L>(calm),
        carried::<A>(both.left, Routed::External(command)) matches Ok(alone) ==> L::holds(
            alone.context,
            both.right,
        ),
    ensures
        faithful(both, command),
{
    lemma_carried_left_calm::<A, B, L>(both, Routed::External(command), calm);
    assert(routed_left::<A, B>(Routed::External(command)) == Routed::<
        ExternalOfBoth<A, B>,
        InternalOfBoth<A, B>,
    >::External(Either::Left(command)));
}

/// The invariants across held with the right as it stands: a condition of the left alone, which
/// a chain of the left that never reaches the right keeps step by step (`steps_keep_calm`).
pub open spec fn kept_with<A: BoundedContext, B: BoundedContext, L: Tie<A, B>>(right: B) -> spec_fn(
    A,
) -> bool {
    |left: A| L::holds(left, right)
}

/// Every command of a context: the commands of a chain of a context after the left, which never
/// leaves it.
pub open spec fn every<C: BoundedContext>() -> spec_fn(RoutedOf<C>) -> bool {
    |_routed: RoutedOf<C>| true
}

/// `Link::left_runs` for a command whose chain never reaches the right and leads on at once in
/// the left: each step of a command that stays keeps the invariants across with the right as it
/// stands, so the whole chain keeps them (`lemma_carried_keeps_calm`).
pub proof fn lemma_left_runs_calm_kept<A: BoundedContext, B: Open, L: Tie<A, B>>(
    both: Both<A, B, L>,
    command: A::External,
    calm: spec_fn(RoutedOf<A>) -> bool,
)
    requires
        calm(Routed::External(command)),
        calm_closed::<A, B, L>(calm),
        steps_keep_calm::<A>(kept_with::<A, B, L>(both.right), calm),
        L::holds(both.left, both.right),
    ensures
        faithful(both, command),
{
    lemma_carried_keeps_calm::<A>(
        kept_with::<A, B, L>(both.right),
        calm,
        both.left,
        Routed::External(command),
    );
    lemma_left_runs_calm::<A, B, L>(both, command, calm);
}

/// What a command of a context after the left carries out, its chain staying in the context,
/// keeps `kept` where each step of every command of the context keeps it.
pub proof fn lemma_chain_keeps<C: BoundedContext>(
    kept: spec_fn(C) -> bool,
    context: C,
    routed: RoutedOf<C>,
)
    requires
        steps_keep_calm::<C>(kept, every::<C>()),
        kept(context),
    ensures
        carried(context, routed) matches Ok(done) ==> kept(done.context),
{
    lemma_carried_keeps_calm::<C>(kept, every::<C>(), context, routed);
}

/// What a history of commands of the right reaches in the pair, where the pair is tied: the left
/// before anything happened beside what the history reaches in the right, sound, the invariants
/// across kept.
pub proof fn lemma_reached_right_sound<A: Open, B: Open, L: Link<A, B>>(history: Seq<B::External>)
    ensures
        match reached::<B>(history) {
            Some(right) => reached::<Both<A, B, L>>(externals_right::<A, B>(history)) == Some(
                put_right(<Both<A, B, L> as BoundedContext>::initial(), right),
            ) && right.sound() && L::holds(A::initial(), right),
            None => reached::<Both<A, B, L>>(externals_right::<A, B>(history)) is None,
        },
    decreases history.len(),
{
    lemma_reached_right::<A, B, L>(history);
    A::initial_is_sound();
    if history.len() == 0 {
        B::initial_is_sound();
        L::initial_holds();
    } else {
        lemma_reached_right_sound::<A, B, L>(history.drop_last());
        if let Some(before) = reached::<B>(history.drop_last()) {
            if before.truthful(&history.last()) {
                before.command_keeps_sound(history.last());
                L::right_keeps(A::initial(), before, history.last());
            }
        }
    }
}

/// The facts of every command of a history hold wherever the right stands.
pub open spec fn fit<A: Open, B: Open, L: Tie<A, B>>(history: Seq<A::External>) -> bool {
    forall|right: B, at: int|
        right.sound() && right.stands() && 0 <= at < history.len() ==> #[trigger] L::fact(
            right,
            history[at],
        )
}

/// What the stage of the right and then a history of commands of the left reach in the pair: on
/// the left what the history reaches in the left alone, the pair sound, and the right standing.
pub proof fn lemma_reached_after_stage<A: Open, B: Open, L: Link<A, B>>(history: Seq<A::External>)
    requires
        reached::<A>(history) is Some,
        fit::<A, B, L>(history),
    ensures
        reached::<Both<A, B, L>>(
            externals_right::<A, B>(B::stage()) + externals_left::<A, B>(history),
        ) matches Some(both) && both.left == reached::<A>(history)->Some_0 && both.sound()
            && both.right.stands(),
    decreases history.len(),
{
    B::staged();
    let staged = externals_right::<A, B>(B::stage());
    let all = staged + externals_left::<A, B>(history);
    if history.len() == 0 {
        assert(all =~= staged);
        lemma_reached_right_sound::<A, B, L>(B::stage());
        A::initial_is_sound();
    } else {
        let shorter = history.drop_last();
        let command = history.last();
        assert(all.drop_last() =~= staged + externals_left::<A, B>(shorter));
        assert(all.last() == Either::<A::External, B::External>::Left(command));
        assert(reached::<A>(shorter) is Some);
        assert(fit::<A, B, L>(shorter)) by {
            assert forall|right: B, at: int|
                right.sound() && right.stands() && 0 <= at
                    < shorter.len() implies #[trigger] L::fact(right, shorter[at]) by {
                assert(shorter[at] == history[at]);
            }
        }
        lemma_reached_after_stage::<A, B, L>(shorter);
        let before = reached::<Both<A, B, L>>(staged + externals_left::<A, B>(shorter))->Some_0;
        assert(history[history.len() - 1] == command);
        assert(L::fact(before.right, history[history.len() - 1]));
        assert(before.truthful(&Either::Left(command)));
        L::left_runs(before, command);
        before.left.command_keeps_sound(command);
        if let Ok(done) = carried::<Both<A, B, L>>(
            before,
            Routed::External(Either::Left(command)),
        ) {
            lemma_issued_sound::<B>(before.right, done.context.right);
        }
    }
}

impl<A: Open, B: Open, L: Link<A, B>> Sound for Both<A, B, L> {
    type Invariant = Three<A::Invariant, B::Invariant, L::Invariant>;

    open spec fn keeps(&self, invariant: Self::Invariant) -> bool {
        match invariant {
            Three::Left(named) => self.left.keeps(named),
            Three::Right(named) => self.right.keeps(named),
            Three::Across(named) => L::keeps(self.left, self.right, named),
        }
    }

    open spec fn unsound_example(invariant: Self::Invariant) -> Option<Self> {
        match invariant {
            Three::Left(named) => match A::unsound_example(named) {
                Some(example) => Some(
                    Both { left: example, right: B::initial(), link: arbitrary() },
                ),
                None => None,
            },
            Three::Right(named) => match B::unsound_example(named) {
                Some(example) => Some(
                    Both { left: A::initial(), right: example, link: arbitrary() },
                ),
                None => None,
            },
            Three::Across(named) => match L::broken(named) {
                Some(pair) => Some(Both { left: pair.0, right: pair.1, link: arbitrary() }),
                None => None,
            },
        }
    }

    proof fn sound_is_every_invariant_kept(self) {
        self.left.sound_is_every_invariant_kept();
        self.right.sound_is_every_invariant_kept();
        L::holds_is_every_kept(self.left, self.right);
        if self.sound() {
            assert forall|invariant: Self::Invariant| #[trigger] self.keeps(invariant) by {
                match invariant {
                    Three::Left(named) => {
                        assert(self.left.keeps(named));
                    },
                    Three::Right(named) => {
                        assert(self.right.keeps(named));
                    },
                    Three::Across(named) => {
                        assert(L::keeps(self.left, self.right, named));
                    },
                }
            }
        }
        if self.steady() && forall|invariant: Self::Invariant| #[trigger] self.keeps(invariant) {
            assert forall|named: A::Invariant| #[trigger] self.left.keeps(named) by {
                assert(self.keeps(Three::Left(named)));
            }
            assert forall|named: B::Invariant| #[trigger] self.right.keeps(named) by {
                assert(self.keeps(Three::Right(named)));
            }
            assert forall|named: L::Invariant| #[trigger]
                L::keeps(self.left, self.right, named) by {
                assert(self.keeps(Three::Across(named)));
            }
        }
    }

    proof fn unsound_example_is_unsound(invariant: Self::Invariant) {
        A::initial_is_sound();
        B::initial_is_sound();
        A::initial().sound_is_every_invariant_kept();
        B::initial().sound_is_every_invariant_kept();
        match invariant {
            Three::Across(named) => {
                L::broken_is_broken(named);
            },
            Three::Left(named) => {
                A::unsound_example_is_unsound(named);
                if A::unsound_example(named) is None {
                    assert forall|context: Self| context.steady() implies #[trigger] context.keeps(
                        invariant,
                    ) by {
                        context.left.sound_is_every_invariant_kept();
                    }
                }
            },
            Three::Right(named) => {
                B::unsound_example_is_unsound(named);
                if B::unsound_example(named) is None {
                    assert forall|context: Self| context.steady() implies #[trigger] context.keeps(
                        invariant,
                    ) by {
                        context.right.sound_is_every_invariant_kept();
                    }
                }
            },
        }
    }

    proof fn initial_is_sound() {
        A::initial_is_sound();
        B::initial_is_sound();
        L::initial_holds();
    }

    proof fn command_keeps_sound(self, routed: Self::External) {
        match routed {
            Either::Left(command) => {
                self.left.command_keeps_sound(command);
                L::left_runs(self, command);
                assert(self.step(Routed::External(Either::Left(command))) == step_left(
                    self,
                    Routed::External(command),
                ));
                if let Ok(done) = carried::<Self>(self, Routed::External(Either::Left(command))) {
                    lemma_issued_sound::<B>(self.right, done.context.right);
                }
            },
            Either::Right(command) => {
                self.right.command_keeps_sound(command);
                lemma_carried_right::<A, B, L>(self, Routed::External(command));
                L::right_keeps(self.left, self.right, command);
            },
        }
    }

    open spec fn carried_example(kind: Self::ExternalKind) -> (
        Seq<Self::External>,
        Self::Actor,
        Self::External,
    ) {
        match kind {
            Either::Left(of) => (
                externals_right::<A, B>(B::stage()) + externals_left::<A, B>(
                    A::carried_example(of).0,
                ),
                Either::Left(A::carried_example(of).1),
                Either::Left(A::carried_example(of).2),
            ),
            Either::Right(of) => (
                externals_right::<A, B>(B::carried_example(of).0),
                Either::Right(B::carried_example(of).1),
                Either::Right(B::carried_example(of).2),
            ),
        }
    }

    proof fn example_is_carried(kind: Self::ExternalKind) {
        match kind {
            Either::Left(of) => {
                A::example_is_carried(of);
                let history = A::carried_example(of).0;
                let command = A::carried_example(of).2;
                assert(fit::<A, B, L>(history)) by {
                    assert forall|right: B, at: int|
                        right.sound() && right.stands() && 0 <= at
                            < history.len() implies #[trigger] L::fact(right, history[at]) by {
                        L::example_fits(right, of, at);
                    }
                }
                lemma_reached_after_stage::<A, B, L>(history);
                let both = reached::<Self>(
                    externals_right::<A, B>(B::stage()) + externals_left::<A, B>(history),
                )->Some_0;
                L::example_fits(both.right, of, history.len() as int);
                L::left_runs(both, command);
                lemma_nothing_happened::<A>(both.left, Routed::External(command));
                lemma_nothing_happened::<Self>(both, Routed::External(Either::Left(command)));
                assert(both.step(Routed::External(Either::Left(command))) == step_left(
                    both,
                    Routed::External(command),
                ));
            },
            Either::Right(of) => {
                B::example_is_carried(of);
                let history = B::carried_example(of).0;
                let command = B::carried_example(of).2;
                lemma_reached_right::<A, B, L>(history);
                let context = reached::<B>(history)->Some_0;
                lemma_carried_right::<A, B, L>(
                    put_right(Self::initial(), context),
                    Routed::External(command),
                );
            },
        }
    }
}

impl<A: Open, B: Open, L: Link<A, B>> Open for Both<A, B, L> {
    open spec fn entry(command: Self::Internal) -> bool {
        match command {
            Either::Left(of) => A::entry(of),
            Either::Right(of) => B::entry(of),
        }
    }

    open spec fn admits(&self, command: Self::Internal) -> bool {
        match command {
            Either::Left(of) => self.left.admits(of),
            Either::Right(of) => self.right.admits(of),
        }
    }

    open spec fn deepest() -> nat {
        A::deepest() + L::heaviest() + B::deepest()
    }

    open spec fn stands(&self) -> bool {
        self.left.stands() && self.right.stands()
    }

    open spec fn stage() -> Seq<Self::External> {
        externals_right::<A, B>(B::stage()) + externals_left::<A, B>(A::stage())
    }

    proof fn entries_weigh_less(command: Self::Internal) {
        match command {
            Either::Left(of) => {
                A::entries_weigh_less(of);
            },
            Either::Right(of) => {
                B::entries_weigh_less(of);
            },
        }
    }

    proof fn staged() {
        A::staged();
        assert(fit::<A, B, L>(A::stage())) by {
            assert forall|right: B, at: int|
                right.sound() && right.stands() && 0 <= at
                    < A::stage().len() implies #[trigger] L::fact(right, A::stage()[at]) by {
                L::stage_fits(right, at);
            }
        }
        lemma_reached_after_stage::<A, B, L>(A::stage());
    }

    proof fn entered(self, command: Self::Internal) {
        match command {
            Either::Left(of) => {
                L::calm_is_closed();
                L::entries_stay(of);
                lemma_carried_left_calm::<A, B, L>(self, Routed::Internal(of), L::calm());
                self.left.entered(of);
                L::left_enters(self.left, self.right, of);
                assert(routed_left::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Left(of)));
            },
            Either::Right(of) => {
                lemma_carried_right::<A, B, L>(self, Routed::Internal(of));
                self.right.entered(of);
                L::right_enters(self.left, self.right, of);
                assert(routed_right::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Right(of)));
            },
        }
    }
}

/// Two contexts side by side that nothing ties: no fact of the left reads the right, no event of
/// the left issues anything into it, and no invariant reads both.
pub struct Untied;

impl<A: BoundedContext, B: BoundedContext> Tie<A, B> for Untied {
    type Invariant = crate::aggregate::NoInvariant;

    open spec fn keeps(left: A, right: B, invariant: Self::Invariant) -> bool {
        true
    }

    open spec fn holds(left: A, right: B) -> bool {
        true
    }

    open spec fn broken(invariant: Self::Invariant) -> Option<(A, B)> {
        None
    }

    open spec fn fact(right: B, command: A::External) -> bool {
        true
    }

    open spec fn then_left(happened: A::DomainEvent) -> Seq<ThenOf<B>> {
        Seq::empty()
    }

    open spec fn heaviest() -> nat {
        0
    }

    open spec fn calm() -> spec_fn(RoutedOf<A>) -> bool {
        |routed: RoutedOf<A>| true
    }
}

impl<A: Chained, B: Chained> Joint<A, B> for Untied {
    proof fn issued_weigh_less(happened: A::DomainEvent, index: int) {
    }

    proof fn put_off_left(right: B, happened: A::DomainEvent, index: int) {
    }

    proof fn put_off_into_right(right: B, happened: A::DomainEvent, index: int) {
    }
}

impl<A: Open, B: Open> Link<A, B> for Untied {
    proof fn holds_is_every_kept(left: A, right: B) {
    }

    proof fn broken_is_broken(invariant: Self::Invariant) {
    }

    proof fn initial_holds() {
    }

    proof fn calm_is_closed() {
    }

    proof fn entries_stay(command: A::Internal) {
    }

    proof fn left_runs(both: Both<A, B, Self>, command: A::External) {
        <Untied as Link<A, B>>::calm_is_closed();
        lemma_left_runs_calm::<A, B, Untied>(both, command, <Untied as Tie<A, B>>::calm());
    }

    proof fn left_enters(left: A, right: B, command: A::Internal) {
    }

    proof fn right_keeps(left: A, right: B, routed: B::External) {
    }

    proof fn right_enters(left: A, right: B, command: B::Internal) {
    }

    proof fn stage_fits(right: B, at: int) {
    }

    proof fn example_fits(right: B, kind: A::ExternalKind, at: int) {
    }
}

/// Where a context stands in what a tie reaches: the last of all.
pub struct Last;

/// Where a context stands in what a tie reaches: the first, the left of a pair.
pub struct Here;

/// Where a context stands in what a tie reaches: in the right of a pair, at `F` there.
pub struct There<F> {
    pub inner: core::marker::PhantomData<F>,
}

/// `kept` is kept by every command and every entry of the context.
pub open spec fn kept_by_moves<C: Open>(kept: spec_fn(C) -> bool) -> bool {
    kept_by_entries::<C>(kept) && kept_by_commands::<C>(kept)
}

/// The context `C` found in `T`, which a tie reaches: read there, entered there, and what every
/// command and entry of `C` keeps, kept whatever is carried out in `T`.
pub trait Finds<C: Open, T: Open>: Sized {
    /// The context found.
    spec fn part(whole: T) -> C;

    /// The whole with another context in its place.
    spec fn with(whole: T, part: C) -> T;

    /// An internal command of the context, as one of the whole.
    spec fn internal(command: C::Internal) -> T::Internal;

    /// What the whole adds to the weight of a command of the context.
    spec fn above() -> nat;

    proof fn part_of_with(whole: T, part: C)
        ensures
            Self::part(Self::with(whole, part)) == part,
    ;

    proof fn part_of_initial()
        ensures
            Self::part(T::initial()) == C::initial(),
    ;

    proof fn with_steady(whole: T, part: C)
        requires
            whole.steady(),
            part.steady(),
        ensures
            Self::with(whole, part).steady(),
    ;

    proof fn part_sound(whole: T)
        requires
            whole.sound(),
        ensures
            Self::part(whole).sound(),
    ;

    proof fn part_stands(whole: T)
        requires
            whole.stands(),
        ensures
            Self::part(whole).stands(),
    ;

    proof fn entry_lifts(whole: T, command: C::Internal)
        ensures
            C::entry(command) ==> T::entry(Self::internal(command)),
            whole.admits(Self::internal(command)) == Self::part(whole).admits(command),
            T::weight(Routed::Internal(Self::internal(command))) == C::weight(
                Routed::Internal(command),
            ) + Self::above(),
    ;

    /// An entry of the context carried out in the whole is its chain in the context, everything
    /// else as it was.
    proof fn enters(whole: T, command: C::Internal)
        requires
            C::entry(command),
        ensures
            match carried::<C>(Self::part(whole), Routed::Internal(command)) {
                Ok(done) => carried::<T>(
                    whole,
                    Routed::Internal(Self::internal(command)),
                ) matches Ok(lifted) && lifted.context == Self::with(whole, done.context),
                Err(_) => carried::<T>(whole, Routed::Internal(Self::internal(command))) is Err,
            },
    ;

    /// What every command and entry of the context keeps, a command of the whole keeps.
    proof fn kept_by_command(whole: T, routed: T::External, kept: spec_fn(C) -> bool)
        requires
            whole.sound(),
            whole.truthful(&routed),
            kept(Self::part(whole)),
            kept_by_moves::<C>(kept),
        ensures
            carried::<T>(whole, Routed::External(routed)) matches Ok(done) ==> kept(
                Self::part(done.context),
            ),
    ;

    /// What every entry of the context keeps, an entry of the whole keeps.
    proof fn kept_by_entry(whole: T, command: T::Internal, kept: spec_fn(C) -> bool)
        requires
            whole.sound(),
            T::entry(command),
            whole.admits(command),
            kept(Self::part(whole)),
            kept_by_entries::<C>(kept),
        ensures
            carried::<T>(whole, Routed::Internal(command)) matches Ok(done) ==> kept(
                Self::part(done.context),
            ),
    ;
}

impl<C: Open> Finds<C, C> for Last {
    open spec fn part(whole: C) -> C {
        whole
    }

    open spec fn with(whole: C, part: C) -> C {
        part
    }

    open spec fn internal(command: C::Internal) -> C::Internal {
        command
    }

    open spec fn above() -> nat {
        0
    }

    proof fn part_of_with(whole: C, part: C) {
    }

    proof fn part_of_initial() {
    }

    proof fn with_steady(whole: C, part: C) {
    }

    proof fn part_sound(whole: C) {
    }

    proof fn part_stands(whole: C) {
    }

    proof fn entry_lifts(whole: C, command: C::Internal) {
    }

    proof fn enters(whole: C, command: C::Internal) {
    }

    proof fn kept_by_command(whole: C, routed: C::External, kept: spec_fn(C) -> bool) {
    }

    proof fn kept_by_entry(whole: C, command: C::Internal, kept: spec_fn(C) -> bool) {
    }
}

impl<A: Open, B: Open, L: Link<A, B>> Finds<A, Both<A, B, L>> for Here {
    open spec fn part(whole: Both<A, B, L>) -> A {
        whole.left
    }

    open spec fn with(whole: Both<A, B, L>, part: A) -> Both<A, B, L> {
        put_left(whole, part)
    }

    open spec fn internal(command: A::Internal) -> InternalOfBoth<A, B> {
        Either::Left(command)
    }

    open spec fn above() -> nat {
        L::heaviest()
    }

    proof fn part_of_with(whole: Both<A, B, L>, part: A) {
    }

    proof fn part_of_initial() {
    }

    proof fn with_steady(whole: Both<A, B, L>, part: A) {
    }

    proof fn part_sound(whole: Both<A, B, L>) {
    }

    proof fn part_stands(whole: Both<A, B, L>) {
    }

    proof fn entry_lifts(whole: Both<A, B, L>, command: A::Internal) {
    }

    proof fn enters(whole: Both<A, B, L>, command: A::Internal) {
        L::calm_is_closed();
        L::entries_stay(command);
        lemma_carried_left_calm::<A, B, L>(whole, Routed::Internal(command), L::calm());
        assert(routed_left::<A, B>(Routed::Internal(command)) == Routed::<
            ExternalOfBoth<A, B>,
            InternalOfBoth<A, B>,
        >::Internal(Either::Left(command)));
    }

    proof fn kept_by_command(
        whole: Both<A, B, L>,
        routed: ExternalOfBoth<A, B>,
        kept: spec_fn(A) -> bool,
    ) {
        match routed {
            Either::Left(command) => {
                L::left_runs(whole, command);
                assert(whole.left.truthful(&command));
            },
            Either::Right(command) => {
                lemma_carried_right::<A, B, L>(whole, Routed::External(command));
                assert(routed_right::<A, B>(Routed::External(command)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::External(Either::Right(command)));
            },
        }
    }

    proof fn kept_by_entry(
        whole: Both<A, B, L>,
        command: InternalOfBoth<A, B>,
        kept: spec_fn(A) -> bool,
    ) {
        match command {
            Either::Left(of) => {
                L::calm_is_closed();
                L::entries_stay(of);
                lemma_carried_left_calm::<A, B, L>(whole, Routed::Internal(of), L::calm());
                assert(routed_left::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Left(of)));
                assert(whole.left.admits(of));
            },
            Either::Right(of) => {
                lemma_carried_right::<A, B, L>(whole, Routed::Internal(of));
                assert(routed_right::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Right(of)));
            },
        }
    }
}

impl<A: Open, B: Open, L: Link<A, B>, C: Open, F: Finds<C, B>> Finds<C, Both<A, B, L>> for There<
    F,
> {
    open spec fn part(whole: Both<A, B, L>) -> C {
        F::part(whole.right)
    }

    open spec fn with(whole: Both<A, B, L>, part: C) -> Both<A, B, L> {
        put_right(whole, F::with(whole.right, part))
    }

    open spec fn internal(command: C::Internal) -> InternalOfBoth<A, B> {
        Either::Right(F::internal(command))
    }

    open spec fn above() -> nat {
        F::above()
    }

    proof fn part_of_with(whole: Both<A, B, L>, part: C) {
        F::part_of_with(whole.right, part);
    }

    proof fn part_of_initial() {
        F::part_of_initial();
    }

    proof fn with_steady(whole: Both<A, B, L>, part: C) {
        F::with_steady(whole.right, part);
    }

    proof fn part_sound(whole: Both<A, B, L>) {
        F::part_sound(whole.right);
    }

    proof fn part_stands(whole: Both<A, B, L>) {
        F::part_stands(whole.right);
    }

    proof fn entry_lifts(whole: Both<A, B, L>, command: C::Internal) {
        F::entry_lifts(whole.right, command);
    }

    proof fn enters(whole: Both<A, B, L>, command: C::Internal) {
        F::enters(whole.right, command);
        lemma_carried_right::<A, B, L>(whole, Routed::Internal(F::internal(command)));
        assert(routed_right::<A, B>(Routed::Internal(F::internal(command))) == Routed::<
            ExternalOfBoth<A, B>,
            InternalOfBoth<A, B>,
        >::Internal(Either::Right(F::internal(command))));
    }

    proof fn kept_by_command(
        whole: Both<A, B, L>,
        routed: ExternalOfBoth<A, B>,
        kept: spec_fn(C) -> bool,
    ) {
        match routed {
            Either::Left(command) => {
                L::left_runs(whole, command);
                let within = |right: B| kept(F::part(right));
                assert(kept_by_entries::<B>(within)) by {
                    assert forall|context: B, entry: B::Internal|
                        #![trigger context.admits(entry), within(context)]
                        context.sound() && within(context) && B::entry(entry) && context.admits(
                            entry,
                        ) implies (carried(context, Routed::Internal(entry)) matches Ok(done)
                        ==> within(done.context)) by {
                        F::kept_by_entry(context, entry, kept);
                    }
                }
                assert(within(whole.right));
                if let Ok(done) = carried::<Both<A, B, L>>(
                    whole,
                    Routed::External(Either::Left(command)),
                ) {
                    assert(within(done.context.right));
                }
            },
            Either::Right(command) => {
                lemma_carried_right::<A, B, L>(whole, Routed::External(command));
                assert(routed_right::<A, B>(Routed::External(command)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::External(Either::Right(command)));
                F::kept_by_command(whole.right, command, kept);
            },
        }
    }

    proof fn kept_by_entry(
        whole: Both<A, B, L>,
        command: InternalOfBoth<A, B>,
        kept: spec_fn(C) -> bool,
    ) {
        match command {
            Either::Left(of) => {
                L::calm_is_closed();
                L::entries_stay(of);
                lemma_carried_left_calm::<A, B, L>(whole, Routed::Internal(of), L::calm());
                assert(routed_left::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Left(of)));
            },
            Either::Right(of) => {
                lemma_carried_right::<A, B, L>(whole, Routed::Internal(of));
                assert(routed_right::<A, B>(Routed::Internal(of)) == Routed::<
                    ExternalOfBoth<A, B>,
                    InternalOfBoth<A, B>,
                >::Internal(Either::Right(of)));
                F::kept_by_entry(whole.right, of, kept);
            },
        }
    }
}

} // verus!
