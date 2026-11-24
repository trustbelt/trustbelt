//! A unit of work: one command and everything it leads to at once, carried out in memory.

use crate::context::{BoundedContext, Chained, Routed, RoutedOf};
#[cfg(verus_only)]
use crate::context::{
    Carried, after_thens, begun, carried, joined, lemma_carried_is_steady, lighter, true_of,
};
use crate::policy::{Deferral, Then};
use vstd::prelude::*;

verus! {

/// The external commands of the bounded context a working set belongs to: those that may start
/// a chain.
pub type ExternalOf<W> = <<W as Working>::Context as BoundedContext>::External;

/// The internal commands of the bounded context a working set belongs to: those only a reaction
/// issues.
pub type InternalOf<W> = <<W as Working>::Context as BoundedContext>::Internal;

/// What happens in the bounded context a working set belongs to.
pub type DomainEventOf<W> = <<W as Working>::Context as BoundedContext>::DomainEvent;

/// What the bounded context a working set belongs to asks of the outside.
pub type RequestOf<W> = <<W as Working>::Context as BoundedContext>::Request;

/// Who can act in the bounded context a working set belongs to.
pub type ActorOf<W> = <<W as Working>::Context as BoundedContext>::Actor;

/// Why the bounded context a working set belongs to rejects a command.
pub type RejectionOf<W> = <<W as Working>::Context as BoundedContext>::Rejection;

/// The aggregates of a bounded context that one unit of work holds in memory.
///
/// `view` is the context the unit of work sees. `apply` is one `step` as code, the only place
/// where a domain dispatches a command to its decider and its aggregate.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a working set, but no `bounded_context!` block writes it",
    note = "`bounded_context!` writes the working set of the bounded context it names, `<Context>Working` (the shop's `ShopWorking`), with `Working` for it; use that type"
)]
pub trait Working: Sized {
    type Context: Chained;

    /// The context this unit of work sees.
    spec fn view(&self) -> Self::Context;

    /// The context before anything happened, in memory.
    fn new() -> (working: Self)
        ensures
            working.view() == <Self::Context as BoundedContext>::initial(),
    ;

    /// One step, and its one event or nothing. A rejected step changes nothing.
    fn apply(&mut self, routed: &RoutedOf<Self::Context>) -> (applied: Result<
        Option<DomainEventOf<Self>>,
        RejectionOf<Self>,
    >)
        requires
            old(self).view().steady(),
            true_of(old(self).view(), *routed),
        ensures
            match applied {
                Ok(happened) => old(self).view().step(*routed) matches Ok(done) && done.0
                    == final(self).view() && done.1 == happened,
                Err(rejection) => old(self).view().step(*routed) matches Err(why) && why
                    == rejection && final(self).view() == old(self).view(),
            },
    ;

    /// Everything the policy of one thing that happened issues.
    fn react(happened: &DomainEventOf<Self>) -> (then: Vec<
        Then<InternalOf<Self>, ExternalOf<Self>, RequestOf<Self>>,
    >)
        ensures
            then@ =~= <Self::Context as BoundedContext>::reaction(*happened),
    ;

    /// Whether the facts an external command carries are true of the context this unit of work
    /// sees. A fact is never taken on trust: it is checked here, against what the unit of work
    /// read.
    fn checks(&self, routed: &ExternalOf<Self>) -> (truthful: bool)
        ensures
            truthful == self.view().truthful(routed),
    ;

    /// Whether this actor may send this external command at all.
    fn permits(actor: &ActorOf<Self>, routed: &ExternalOf<Self>) -> (permitted: bool)
        ensures
            permitted == <Self::Context as BoundedContext>::permitted(actor, routed),
    ;

    /// Whether this external command answers this request.
    fn answering(request: &RequestOf<Self>, routed: &ExternalOf<Self>) -> (answers: bool)
        ensures
            answers == <Self::Context as BoundedContext>::answers(*request, *routed),
    ;

    /// What the actor of an external command still waits for, in the context this unit of work
    /// now sees.
    fn awaiting(&self, routed: &ExternalOf<Self>) -> (waiting: Option<
        <Self::Context as BoundedContext>::Waiting,
    >)
        ensures
            waiting == self.view().awaited(routed),
    ;

    /// Whether two external commands are the same command with the same key. A store answers a
    /// command sent again with the reply it kept only when the command is the same.
    fn same_command(first: &ExternalOf<Self>, second: &ExternalOf<Self>) -> (same: bool)
        ensures
            same == (*first == *second),
    ;

    /// Whether two actors are the same actor. A store answers a command sent again with the
    /// reply it kept only when the actor is the same.
    fn same_actor(first: &ActorOf<Self>, second: &ActorOf<Self>) -> (same: bool)
        ensures
            same == (*first == *second),
    ;

    /// A copy to return to when an attempt is rejected.
    fn kept_aside(&self) -> (copy: Self)
        ensures
            copy.view() == self.view(),
    ;
}

/// What one command did, beside the aggregates it changed.
pub struct Work<B: BoundedContext> {
    /// Everything that happened, in order.
    pub happened: Vec<B::DomainEvent>,
    /// The requests to the outside, in order.
    pub outbox: Vec<B::Request>,
    /// The commands put off, each with its reason, in order.
    pub later: Vec<(B::External, Deferral)>,
}

/// The chain so far, as the model sees it: what the command's own step gave, then the rest.
pub open spec fn so_far<W: Working>(
    working: &W,
    own: Seq<DomainEventOf<W>>,
    rest: &Work<W::Context>,
) -> Carried<W::Context> {
    Carried {
        context: working.view(),
        happened: own + rest.happened@,
        outbox: rest.outbox@,
        later: rest.later@,
    }
}

/// Carries out a command as one unit of work, in memory: the code of `carried`.
///
/// After a rejection the working set may hold part of the chain and must be thrown away.
pub fn carry<W: Working>(working: &mut W, routed: &RoutedOf<W::Context>) -> (result: Result<
    Work<W::Context>,
    RejectionOf<W>,
>)
    requires
        old(working).view().steady(),
        true_of(old(working).view(), *routed),
    ensures
        match result {
            Ok(work) => carried(old(working).view(), *routed) matches Ok(done) && done.context
                == final(working).view() && done.happened =~= work.happened@ && done.outbox
                =~= work.outbox@ && done.later =~= work.later@,
            Err(rejection) => carried(old(working).view(), *routed) matches Err(why) && why
                == rejection,
        },
    decreases <W::Context as BoundedContext>::weight(*routed),
{
    let ghost before = working.view();
    let ghost bound = <W::Context as BoundedContext>::weight(*routed);
    let own = match working.apply(routed) {
        Ok(happened) => happened,
        Err(rejection) => {
            return Err(rejection);
        },
    };
    let ghost done = before.step(*routed)->Ok_0;
    proof {
        before.step_keeps_steady(*routed);
    }
    let mut rest = Work::<W::Context> {
        happened: Vec::new(),
        outbox: Vec::new(),
        later: Vec::new(),
    };
    let event = match own {
        None => {
            assert(rest.happened@ =~= begun(done).happened);
            return Ok(rest);
        },
        Some(event) => event,
    };
    let ghost own = begun(done).happened;
    assert(so_far(working, own, &rest) =~~= begun(done));
    let mut thens = W::react(&event);
    let ghost target = after_thens(begun(done), thens@, bound);
    proof {
        assert forall|position: int| 0 <= position < thens@.len() implies lighter::<W::Context>(
            #[trigger] thens@[position],
            bound,
        ) by {
            before.issued_commands_weigh_less(*routed, position);
        }
    }
    while !thens.is_empty()
        invariant
            before == old(working).view(),
            bound == <W::Context as BoundedContext>::weight(*routed),
            working.view().steady(),
            forall|position: int|
                0 <= position < thens@.len() ==> lighter::<W::Context>(
                    #[trigger] thens@[position],
                    bound,
                ),
            after_thens(so_far(working, own, &rest), thens@, bound) == target,
            target == carried(before, *routed),
            own == seq![event],
        decreases thens.len(),
    {
        let ghost all = thens@;
        let ghost here = so_far(working, own, &rest);
        let then = thens.remove(0);
        assert(thens@ =~= all.drop_first());
        assert(then == all.first());
        assert(lighter::<W::Context>(all[0], bound));
        proof {
            assert forall|position: int| 0 <= position < thens@.len() implies lighter::<W::Context>(
                #[trigger] thens@[position],
                bound,
            ) by {
                assert(thens@[position] == all[position + 1]);
            }
        }
        match then {
            Then::Now(next) => {
                let next = Routed::Internal(next);
                proof {
                    lemma_carried_is_steady::<W::Context>(working.view(), next);
                }
                match carry(working, &next) {
                    Ok(mut inner) => {
                        let ghost within = carried(here.context, next)->Ok_0;
                        let ghost happened_before = rest.happened@;
                        let ghost outbox_before = rest.outbox@;
                        let ghost later_before = rest.later@;
                        assert(inner.happened@ =~= within.happened);
                        assert(inner.outbox@ =~= within.outbox);
                        assert(inner.later@ =~= within.later);
                        rest.happened.append(&mut inner.happened);
                        rest.outbox.append(&mut inner.outbox);
                        rest.later.append(&mut inner.later);
                        assert(rest.happened@ =~= happened_before + within.happened);
                        assert(rest.outbox@ =~= outbox_before + within.outbox);
                        assert(rest.later@ =~= later_before + within.later);
                        assert(own + (happened_before + within.happened) =~= (own + happened_before)
                            + within.happened);
                        assert(so_far(working, own, &rest) =~~= joined(here, within));
                    },
                    Err(rejection) => {
                        assert(all.first() matches Then::Now(issued) && Routed::<
                            ExternalOf<W>,
                            InternalOf<W>,
                        >::Internal(issued) == next);
                        assert(after_thens(here, all, bound) == Err::<
                            Carried<W::Context>,
                            RejectionOf<W>,
                        >(rejection));
                        return Err(rejection);
                    },
                }
            },
            Then::Attempt(next) => {
                let next = Routed::Internal(next);
                let aside = working.kept_aside();
                proof {
                    lemma_carried_is_steady::<W::Context>(working.view(), next);
                }
                match carry(working, &next) {
                    Ok(mut inner) => {
                        let ghost within = carried(here.context, next)->Ok_0;
                        let ghost happened_before = rest.happened@;
                        let ghost outbox_before = rest.outbox@;
                        let ghost later_before = rest.later@;
                        assert(inner.happened@ =~= within.happened);
                        assert(inner.outbox@ =~= within.outbox);
                        assert(inner.later@ =~= within.later);
                        rest.happened.append(&mut inner.happened);
                        rest.outbox.append(&mut inner.outbox);
                        rest.later.append(&mut inner.later);
                        assert(rest.happened@ =~= happened_before + within.happened);
                        assert(rest.outbox@ =~= outbox_before + within.outbox);
                        assert(rest.later@ =~= later_before + within.later);
                        assert(own + (happened_before + within.happened) =~= (own + happened_before)
                            + within.happened);
                        assert(so_far(working, own, &rest) =~~= joined(here, within));
                    },
                    Err(_) => {
                        *working = aside;
                        assert(so_far(working, own, &rest) =~~= here);
                    },
                }
            },
            Then::Outside(request) => {
                rest.outbox.push(request);
                assert(so_far(working, own, &rest) =~~= Carried {
                    outbox: here.outbox.push(request),
                    ..here
                });
            },
            Then::Later(next, why) => {
                rest.later.push((next, why));
                assert(so_far(working, own, &rest) =~~= Carried {
                    later: here.later.push((next, why)),
                    ..here
                });
            },
        }
    }
    let mut happened = vec![event];
    happened.append(&mut rest.happened);
    Ok(Work { happened, outbox: rest.outbox, later: rest.later })
}

} // verus!
