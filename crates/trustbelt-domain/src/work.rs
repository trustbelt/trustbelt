//! A unit of work: one command and everything it leads to at once, carried out in memory.

use crate::context::{BoundedContext, Chained, Meets, Routed, RoutedOf};
#[cfg(verus_only)]
use crate::context::{
    Carried, after_thens, begun, carried, joined, lemma_carried_is_steady, lighter, true_of,
};
use crate::decider::FieldsFromFacts;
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

/// The aggregates of a bounded context as one unit of work sees them: what the store shows at the
/// point of the order the unit of work was opened on (`opened_on`), with what the unit of work
/// wrote over it, which it holds in memory.
///
/// `view` is the context the unit of work sees. `apply` is one `step` as code, the only place
/// where a domain dispatches a command to its decider and its aggregate. Every method leaves what
/// the store showed as it was: a unit of work reads the store and writes nothing to it, and gives
/// its writes to the store only when it is committed (`Over::written`).
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a working set, but no `bounded_context!` block writes it",
    note = "`bounded_context!` writes the working set of the bounded context it names, `<Context>Working` over the context's port (the shop's `ShopWorking<R: ShopPort>`), with `Working` for it; use that type"
)]
pub trait Working: Sized {
    type Context: Chained;

    /// What the unit of work wrote, as a value apart from it: what it keeps aside to go back to
    /// when an attempt is rejected.
    type Writes;

    /// The context this unit of work sees.
    spec fn view(&self) -> Self::Context;

    /// The context the store showed when this unit of work was opened: what the unit of work
    /// reads where it wrote nothing, and what a fact is checked against.
    spec fn opened_on(&self) -> Self::Context;

    /// The context a unit of work opened on `opened_on` sees once it holds these writes.
    spec fn written_over(opened_on: Self::Context, writes: Self::Writes) -> Self::Context;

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
            final(self).opened_on() == old(self).opened_on(),
    ;

    /// Everything the policy of one thing that happened issues.
    fn react(happened: &DomainEventOf<Self>) -> (then: Vec<
        Then<InternalOf<Self>, ExternalOf<Self>, RequestOf<Self>>,
    >)
        ensures
            then@ =~= <Self::Context as BoundedContext>::reaction(*happened),
    ;

    /// Whether the facts an external command carries are true of the context the store showed
    /// when this unit of work was opened. A fact is never taken on trust: it is checked here,
    /// against what the store shows, through the named methods of the context's port, which read
    /// one aggregate by its key or answer a question over a whole table.
    fn checks(&mut self, routed: &ExternalOf<Self>) -> (truthful: bool)
        ensures
            truthful == old(self).opened_on().truthful(routed),
            final(self).view() == old(self).view(),
            final(self).opened_on() == old(self).opened_on(),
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
    fn awaiting(&mut self, routed: &ExternalOf<Self>) -> (waiting: Option<
        <Self::Context as BoundedContext>::Waiting,
    >)
        ensures
            waiting == old(self).view().awaited(routed),
            final(self).view() == old(self).view(),
            final(self).opened_on() == old(self).opened_on(),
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

    /// A copy of what this unit of work wrote, to go back to when an attempt is rejected. What the
    /// store showed is not copied: it does not change while the unit of work is open.
    fn kept_aside(&self) -> (aside: Self::Writes)
        ensures
            Self::written_over(self.opened_on(), aside) == self.view(),
    ;

    /// Goes back to the writes kept aside, over what the store showed.
    fn back_to(&mut self, aside: Self::Writes)
        ensures
            final(self).view() == Self::written_over(old(self).opened_on(), aside),
            final(self).opened_on() == old(self).opened_on(),
    ;
}

/// How a working set reads the facts of an external command from the context: what an application
/// asks before it sends the command, so that it guesses nothing.
///
/// A field `from facts` is a claim about the context, not the sender's, and the row of its command
/// in `bounded_context!` says, after `facts:`, what each such field equals. `read_facts` computes
/// that, through the same named methods of the context's port that `checks` asks: it takes the key
/// and the command whole, whatever its fields `from facts` hold, and gives the command `sent_alike`
/// the one given, whose facts are true of the context the store showed when this unit of work was
/// opened. A command whose every field is the sender's has nothing to read, and no implementation.
/// Whoever carries the command out still checks what it is given (`checks`): where another writer
/// changed the context between the reading and the command, the command is untrue, and the
/// application reads again.
#[diagnostic::on_unimplemented(
    message = "`{Self}` reads no facts of `{D}`",
    note = "`bounded_context!` writes `ReadsFacts` for the working set of its context, `<Context>Working<R>`, for each `external` command whose row states a fact (`facts: (command.card_use == CardUse::Taken) == members.any(..)`); a command of `facts: none` has every field from its sender, and is sent as it is"
)]
pub trait ReadsFacts<D: FieldsFromFacts>: Working where Self::Context: Meets<D> {
    /// The command, with each field `from facts` read from the context the store showed when this
    /// unit of work was opened, and every other field as it came.
    fn read_facts(&mut self, key: &<Self::Context as Meets<D>>::Key, command: D) -> (read: D)
        ensures
            read.sent_alike(command),
            old(self).opened_on().truthful(&<Self::Context as Meets<D>>::routed(*key, read)),
            final(self).view() == old(self).view(),
            final(self).opened_on() == old(self).opened_on(),
    ;
}

/// A working set of a context that stands in a pair of contexts (`both::Both`): one step of an
/// external command and one of an internal command, each what `apply` does with it. The working
/// set of a pair (`pair::BothWorking`) hands each command of its own to the side it belongs to
/// through these, since an internal command need not be `Copy` and the pair cannot build a routed
/// command of one side out of its own.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is the working set of a context that does not stand in a pair",
    note = "the working set of each context of a pair (`both::Both`) implements `Joinable`; the working set of a pair, `pair::BothWorking`, is made of two such and is `Joinable` itself, so that pairs nest"
)]
pub trait Joinable: Working {
    /// One step of an external command: `apply` of `Routed::External`.
    fn apply_sent(&mut self, routed: &ExternalOf<Self>) -> (applied: Result<
        Option<DomainEventOf<Self>>,
        RejectionOf<Self>,
    >)
        requires
            old(self).view().steady(),
            old(self).view().truthful(routed),
        ensures
            match applied {
                Ok(happened) => old(self).view().step(Routed::External(*routed)) matches Ok(done)
                    && done.0 == final(self).view() && done.1 == happened,
                Err(rejection) => old(self).view().step(Routed::External(*routed)) matches Err(why)
                    && why == rejection && final(self).view() == old(self).view(),
            },
            final(self).opened_on() == old(self).opened_on(),
    ;

    /// One step of an internal command: `apply` of `Routed::Internal`.
    fn apply_issued(&mut self, routed: &InternalOf<Self>) -> (applied: Result<
        Option<DomainEventOf<Self>>,
        RejectionOf<Self>,
    >)
        requires
            old(self).view().steady(),
        ensures
            match applied {
                Ok(happened) => old(self).view().step(Routed::Internal(*routed)) matches Ok(done)
                    && done.0 == final(self).view() && done.1 == happened,
                Err(rejection) => old(self).view().step(Routed::Internal(*routed)) matches Err(why)
                    && why == rejection && final(self).view() == old(self).view(),
            },
            final(self).opened_on() == old(self).opened_on(),
    ;
}

/// How the working set of a context that stands in a pair reads the facts of any of its external
/// commands: what `ReadsFacts` does for one command, for them all at once, so that the pair, whose
/// commands are those of both sides, reads the facts of each (`pair::BothWorking`). A fact of a
/// command of the left that reads the right is read by the code of the tie (`pair::Knit`).
#[diagnostic::on_unimplemented(
    message = "`{Self}` reads no facts of the commands of its context as a pair needs them read",
    note = "the working set of each context of a pair (`both::Both`) implements `Completes`; the working set of a pair, `pair::BothWorking`, is made of two such and completes the commands of both sides, so that pairs nest"
)]
pub trait Completes: Working {
    /// Whether two external commands hold the same in every field their sender gives: the same
    /// command with the same key, and the same in every field but those a fact says
    /// (`FieldsFromFacts::sent_alike` of its decider).
    spec fn sent_alike(first: ExternalOf<Self>, second: ExternalOf<Self>) -> bool;

    /// The command, with each field a fact says read from the context the store showed when this
    /// unit of work was opened, and every other field as it came.
    fn complete(&mut self, routed: ExternalOf<Self>) -> (read: ExternalOf<Self>)
        ensures
            Self::sent_alike(read, routed),
            old(self).opened_on().truthful(&read),
            final(self).view() == old(self).view(),
            final(self).opened_on() == old(self).opened_on(),
    ;
}

/// A working set over the port of its bounded context: made over what a store shows at one point
/// of the order, and giving the store what it wrote.
///
/// The port is the trait `bounded_context!` writes for the context (`ShopPort`), a named method for
/// each read and write and for each question a fact asks of a whole table, and nothing else; a
/// store implements it. A store's `open` makes a unit of work over its port (`over`), and its
/// `commit` takes the port back with every aggregate the command wrote put through it (`written`),
/// inside the store's one atomic write: so a store never looks inside a working set.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a working set over a port, but no `bounded_context!` block writes it",
    note = "`bounded_context!` writes `<Context>Working<R>` over every implementation `R` of the context's port (`ShopWorking<R: ShopPort>`), with `Over` for it; use that type"
)]
pub trait Over: Working {
    /// The port the unit of work reads through and writes to.
    type Port;

    /// What the port shows: the context at the point of the order the unit of work was opened
    /// on.
    spec fn shows(port: &Self::Port) -> Self::Context;

    /// A unit of work over the port, that has written nothing.
    fn over(port: Self::Port) -> (working: Self)
        ensures
            working.view() == Self::shows(&port),
            working.opened_on() == Self::shows(&port),
    ;

    /// The port, with each aggregate this unit of work wrote put through it, in the order written:
    /// what a store's `commit` calls inside its atomic write.
    fn written(self) -> (port: Self::Port)
        ensures
            Self::shows(&port) == self.view(),
    ;
}

/// A working set over the port that holds its whole bounded context in memory, the port
/// `bounded_context!` writes beside the context's port (`ShopInMemory`, which answers each named
/// method from the whole context it holds, each proved against its `ensures`), with `Held` for
/// the working set over it: what a store in memory holds, and what each side of a pair holds.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a working set over the port that holds its context in memory",
    note = "`bounded_context!` writes `<Context>InMemory`, the port that holds the whole context in memory, and `Held` for `<Context>Working<<Context>InMemory>` (the shop's `ShopWorking<ShopInMemory>`); use that type"
)]
pub trait Held: Over {
    /// A port that holds the bounded context before anything happened.
    fn initial() -> (port: Self::Port)
        ensures
            Self::shows(&port) == <Self::Context as BoundedContext>::initial(),
    ;

    /// A copy of the context a port holds: what a store in memory hands a unit of work, so that
    /// it keeps its own until the unit of work is written.
    fn copied(port: &Self::Port) -> (copy: Self::Port)
        ensures
            Self::shows(&copy) == Self::shows(port),
    ;
}

/// A working set that is carried out (`carry`) and that a store drives: of a whole bounded
/// context, every fact of each command checked where it is carried out. A context with a command
/// whose fact a tie states (`facts: tied`) has no `Whole`: alone, that fact would be free, so it is
/// driven only joined with the contexts it is tied to, as the left of a pair with its own tie
/// (`pair::BothWorking`), which is `Whole` where its right is.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a whole bounded context that a store drives alone",
    note = "a context with a command whose fact a tie states (`facts: tied`) is driven only joined with the contexts it is tied to, beside them in a pair with its own tie, never `Untied` and never on the right of a pair: drive the working set the `joins` that joins it writes, `<Joined>Working` over a port of each context, in the order of `joins` (the tool hire's `HireWorking<BookingsInMemory, CoursesInMemory, RacksInMemory, MembersInMemory>`; `trustbelt docs blocks tie joins`); any other context gets `Whole` for `<Context>Working` over any port from `bounded_context!`"
)]
pub trait Whole: Working {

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
/// After a rejection the working set may hold part of the chain and must be thrown away. Nothing
/// of it changes what the store showed.
pub fn carry<W: Whole>(working: &mut W, routed: &RoutedOf<W::Context>) -> (result: Result<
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
        final(working).opened_on() == old(working).opened_on(),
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
            working.opened_on() == old(working).opened_on(),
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
                        working.back_to(aside);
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
