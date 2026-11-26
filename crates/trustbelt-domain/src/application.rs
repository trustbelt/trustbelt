//! What every application layer above a bounded context shares: a command sent by what its sender
//! said, the same for the answer to a request, and one step of delivering the outbox.
//!
//! `store::execute` takes a command whole. An application does not have it whole: a field `from
//! facts` is a claim about the context that only the unit of work can read, and fields such as the
//! day come from the world. And a command sent again under its identifier is compared whole, so a
//! repeat whose fact or day is read again would be refused (`IdentifierTaken`) instead of given the
//! reply it got the first time. This module closes both, and `store::carried_out` stays as it is.
//!
//! - **A command sent by what its sender said.** `Said` is what an actor says of an external
//!   command: the part that is the sender's (`says`), and what completes it, the fields the
//!   application read of the world and its facts, whatever they hold (`completes`). `send` opens
//!   the unit of work, reads the facts on what it was opened on (`Said::complete`, which asks
//!   `work::ReadsFacts`), and carries that command out as `execute` would; a command sent again
//!   saying the same gets the reply kept. `sent` says what it did.
//! - **The answer to a request, the same way.** `send_answer` is `store::answer` with what was said:
//!   it carries the answer out under the identifier that follows from the place of the request,
//!   once what was said answers that request, whatever its facts hold (`answered`).
//! - **One step of delivery.** `deliver_next` takes the next request not yet delivered. One whose
//!   answer was already carried out, whoever brought it, is marked delivered and not handed to the
//!   outside (`Outside`); any other is handed over, and what comes back at once is carried out
//!   before the request is marked delivered. A request is marked delivered when the outside took
//!   it or when its answer is carried out, and stays pending only on a failure that left it
//!   unanswered. An answer given at once is the answer to the request it was handed
//!   (`Outside::answers_to`), so the answer to one request is never recorded as the answer to
//!   another. `handed` says what it did.
//!
//! An application implements `Said` for what each of its senders says, and `Outside` for every
//! system outside and the clock. It proves what `Said` asks of its own methods, and of `Outside`
//! one thing: that an answer `hand` gives at once is one its table of what answers what
//! (`answers_to`) gives to the request handed. What the world answers is free.

#[cfg(verus_only)]
use crate::context::BoundedContext;
use crate::context::{Routed, Sound};
use crate::store::{CommandId, ContextOf, Opened, Reply, ReplyOf, Store, Tries, Unavailable};
#[cfg(verus_only)]
use crate::store::{
    Stored, carried_out, lemma_carried_out_from_same, lemma_moved_reflexive,
    lemma_moved_transitive, lemma_same_is_moved, lemma_same_transitive, moved, same,
};
use crate::work::{ActorOf, ExternalOf, RequestOf, Working, carry};
use vstd::prelude::*;

verus! {

/// What an actor says of an external command: the part of it that is the sender's, its key and
/// the fields it chose, and what completes it, the fields the application read of the world and
/// the facts the unit of work reads. A command sent again under its identifier is the same command
/// when it says the same, whatever its other fields hold.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not implement `Said`",
    note = "an application says what of an external command is its sender's: whether a command carries it (`says`, and `said_in` as code), whether a command is it completed with the fields read of the world and its facts whatever they hold (`completes`), that a completion says it (`completion_says`), a completion with nothing read (`unread`), the completion its facts read on the unit of work make true (`complete`, by `work::ReadsFacts` for a command with a fact), and that what a completion answers does not depend on its facts (`completions_answer_alike`)"
)]
pub trait Said<W: Working>: Sized {
    /// Whether a command carries what the sender said: its key and the fields that are the
    /// sender's, whatever its other fields hold. A command sent again is the same command when it
    /// says the same.
    spec fn says(&self, routed: ExternalOf<W>) -> bool;

    /// Whether a command is this, completed: it says what the sender said, the fields the
    /// application read of the world are the ones read when this was said, and only its facts are
    /// open.
    spec fn completes(&self, routed: ExternalOf<W>) -> bool;

    /// A completion says what the sender said.
    proof fn completion_says(&self, routed: ExternalOf<W>)
        requires
            self.completes(routed),
        ensures
            self.says(routed),
    ;

    /// `says`, as code.
    fn said_in(&self, routed: &ExternalOf<W>) -> (said: bool)
        ensures
            said == self.says(*routed),
    ;

    /// A completion with nothing read: what the sender said and the fields read of the world, its
    /// facts as they come. For an answer in which nothing is read (the identifier is taken, the
    /// actor may not send it) and to ask what a command of this kind answers.
    fn unread(&self) -> (routed: ExternalOf<W>)
        ensures
            self.completes(routed),
    ;

    /// The completion that is true of what is stored: its facts read on the context the unit of
    /// work was opened on.
    fn complete(&self, working: &mut W) -> (routed: ExternalOf<W>)
        ensures
            self.completes(routed),
            old(working).opened_on().truthful(&routed),
            final(working).view() == old(working).view(),
            final(working).opened_on() == old(working).opened_on(),
    ;

    /// What a completion answers does not depend on its facts: two completions answer the same
    /// requests.
    proof fn completions_answer_alike(
        &self,
        first: ExternalOf<W>,
        second: ExternalOf<W>,
        request: RequestOf<W>,
    )
        requires
            self.completes(first),
            self.completes(second),
        ensures
            <W::Context as BoundedContext>::answers(request, first)
                == <W::Context as BoundedContext>::answers(request, second),
    ;
}

/// What sending a command by what its sender said did to the store: a command that says what was
/// said was carried out under the identifier (`store::carried_out`), and it is the right one.
///
/// - A command sent again by the same actor saying the same is the command kept, so it gets the
///   reply kept, though a fact or a field read of the world would be read otherwise now.
/// - A new command is a completion of what was said.
/// - `Untrue` is never answered: the facts are read on the context the command is carried out on.
pub open spec fn sent<S: Store, C: Said<S::Working>>(
    before: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    said: &C,
    outcome: Result<ReplyOf<S>, Unavailable>,
) -> bool {
    exists|routed: ExternalOf<S::Working>|
        #![trigger said.says(routed)]
        {
            &&& said.says(routed)
            &&& carried_out(
                before,
                after,
                id,
                actor,
                routed,
                outcome,
            )
            // A command sent again by the same actor saying the same is the command kept, so it
            // gets the reply kept.
            &&& if before.replies().contains_key(id) {
                before.replies()[id].actor == actor && said.says(before.replies()[id].routed)
                    ==> routed == before.replies()[id].routed
            } else {
                said.completes(routed)
            }
            // `Untrue` is never answered: the facts are read on the context the command is carried
            // out on.
            &&& outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Untrue)
        }
}

/// What sending did from a store, it did from any store with nothing changed before it.
pub proof fn lemma_sent_from_same<S: Store, C: Said<S::Working>>(
    before: &S,
    at: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    said: &C,
    outcome: Result<ReplyOf<S>, Unavailable>,
)
    requires
        same(before, at),
        sent(at, after, id, actor, said, outcome),
    ensures
        sent(before, after, id, actor, said, outcome),
{
    assert forall|routed: ExternalOf<S::Working>|
        carried_out(at, after, id, actor, routed, outcome) implies #[trigger] carried_out(
        before,
        after,
        id,
        actor,
        routed,
        outcome,
    ) by {
        lemma_carried_out_from_same(before, at, after, id, actor, routed, outcome);
    }
}

/// Sends a command by what its sender said, against the store: the command kept under the
/// identifier, or the completion its facts read on the unit of work make true, carried out as
/// `store::execute` carries a command out.
///
/// An identifier kept for answers is refused (`ReservedForAnswers`): an answer is sent by
/// `send_answer`. Otherwise each attempt opens a unit of work. A command already kept under the
/// identifier, from the same actor, that says the same is the command sent again: it gets its
/// reply, if the actor may still send it. Under any other reply kept the identifier is taken
/// (`IdentifierTaken`). With no reply kept, the facts are read on what the unit of work was
/// opened on (`Said::complete`), and that command is carried out: it is true of the context it is
/// carried out on, so `Untrue` is never answered. After a conflict the command is sent again from
/// what is then stored, its facts read again, up to `tries` times.
///
/// As for `execute`, the condition speaks of the store `at` the point of the order where the
/// command was carried out or refused, and over a store that is alone `sent` holds from the store
/// at the call and the answer is never `Conflict`. It begins and ends with no unit of work open.
pub fn send<S: Store, C: Said<S::Working>>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> (outcome: Result<ReplyOf<S>, Unavailable>) where ContextOf<S>: Sound
    requires
        old(store).context().sound(),
        !old(store).busy(),
    ensures
        final(store).context().sound(),
        !final(store).busy(),
        if id is Answer {
            outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::ReservedForAnswers) && same(
                old(store),
                final(store),
            )
        } else {
            &&& exists|at: S|
                #![trigger moved(old(store), &at)]
                moved(old(store), &at) && sent(&at, final(store), id, *actor, said, outcome)
            &&& old(store).alone() ==> sent(old(store), final(store), id, *actor, said, outcome)
                && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
        },
{
    if let CommandId::Answer(_) = id {
        return Err(Unavailable::ReservedForAnswers);
    }
    send_out(store, id, actor, said, tries)
}

/// What sending the answer to the request at a place did: a place that holds no request is
/// refused (`NoRequest`), and so is what was said when some completion of it does not answer the
/// request there (`NotAnAnswer`, by `BoundedContext::answers`), each changing nothing; otherwise
/// it was sent (`sent`) under the identifier that follows from the place.
pub open spec fn answered<S: Store, C: Said<S::Working>>(
    at: &S,
    after: &S,
    place: u64,
    actor: ActorOf<S::Working>,
    said: &C,
    outcome: Result<ReplyOf<S>, Unavailable>,
) -> bool {
    if place >= at.outbox().len() {
        outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NoRequest) && same(at, after)
    } else if exists|routed: ExternalOf<S::Working>| #[trigger]
        said.completes(routed) && !<ContextOf<S> as BoundedContext>::answers(
            at.outbox()[place as int],
            routed,
        ) {
        outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NotAnAnswer) && same(at, after)
    } else {
        sent(at, after, CommandId::Answer(place), actor, said, outcome)
    }
}

/// Sends the answer to the request at a place of the outbox by what its sender said, under the
/// identifier that follows from the place (`CommandId::Answer`): `store::answer` with a command
/// said, not whole. Whether it answers the request is asked of the completion with nothing read
/// (`Said::unread`): what a completion answers does not depend on its facts
/// (`Said::completions_answer_alike`), so it speaks for every completion, the one carried out
/// among them. As there, the condition speaks of the store `at` the point of the order where the
/// answer was carried out or refused; a request, once at a place, stays there (`moved`).
pub fn send_answer<S: Store, C: Said<S::Working>>(
    store: &mut S,
    place: u64,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> (outcome: Result<ReplyOf<S>, Unavailable>) where ContextOf<S>: Sound
    requires
        old(store).context().sound(),
        !old(store).busy(),
    ensures
        final(store).context().sound(),
        !final(store).busy(),
        exists|at: S|
            #![trigger moved(old(store), &at)]
            moved(old(store), &at) && answered(&at, final(store), place, *actor, said, outcome),
        old(store).alone() ==> answered(old(store), final(store), place, *actor, said, outcome)
            && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict),
{
    let ghost called = *store;
    let unread = said.unread();
    // Whether a request stands at the place, and whether what was said answers it.
    let (held, answers) = match store.request(place) {
        None => (false, false),
        Some(request) => (true, S::Working::answering(request, &unread)),
    };
    let ghost asked = *store;
    if !held {
        proof {
            lemma_moved_reflexive(&*store);
            assert(moved(&called, &*store) && same(&*store, &*store));
        }
        return Err(Unavailable::NoRequest);
    }
    if !answers {
        proof {
            lemma_moved_reflexive(&*store);
            assert(said.completes(unread));
            assert(moved(&called, &*store) && same(&*store, &*store));
        }
        return Err(Unavailable::NotAnAnswer);
    }
    let id = CommandId::Answer(place);
    let outcome = send_out(store, id, actor, said, tries);
    proof {
        let request = asked.outbox()[place as int];
        let at = choose|at: S|
            #![trigger moved(&asked, &at)]
            moved(&asked, &at) && sent(&at, &*store, id, *actor, said, outcome);
        lemma_moved_transitive(&called, &asked, &at);
        assert(at.outbox()[place as int] == request);
        // What the completion with nothing read answers, every completion answers.
        assert forall|routed: ExternalOf<S::Working>| #[trigger]
            said.completes(routed) implies <ContextOf<S> as BoundedContext>::answers(
            request,
            routed,
        ) by {
            said.completions_answer_alike(unread, routed, request);
        }
        assert(moved(&called, &at) && place < at.outbox().len());
        if called.alone() {
            lemma_sent_from_same(&called, &asked, &*store, id, *actor, said, outcome);
        }
    }
    outcome
}

/// The body `send` and `send_answer` share, once the identifier may be used: the loop of
/// `store::carry_out`, with the facts read on each attempt.
fn send_out<S: Store, C: Said<S::Working>>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> (outcome: Result<ReplyOf<S>, Unavailable>) where ContextOf<S>: Sound
    requires
        old(store).context().sound(),
        !old(store).busy(),
    ensures
        final(store).context().sound(),
        !final(store).busy(),
        exists|at: S|
            #![trigger moved(old(store), &at)]
            moved(old(store), &at) && sent(&at, final(store), id, *actor, said, outcome),
        old(store).alone() ==> sent(old(store), final(store), id, *actor, said, outcome) && outcome
            != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict),
{
    let ghost called = *store;
    let mut left = tries.count;
    loop
        invariant
            moved(&called, store),
            called.alone() ==> same(&called, store),
            !store.busy(),
            called == *old(store),
            called.context().sound(),
        decreases left,
    {
        let ghost before = *store;
        // Each attempt begins by reading the reply and the context at one point of the order.
        let opened = store.open(id);
        let ghost at = *store;
        proof {
            lemma_moved_transitive(&called, &before, &at);
            if called.alone() {
                lemma_same_transitive(&called, &before, &at);
            }
        }
        let mut working = match opened {
            Opened::Replied(kept) => {
                // The command sent again is the command kept when the same actor says the same.
                let again = S::Working::same_actor(&kept.actor, actor) && said.said_in(
                    &kept.routed,
                );
                let routed = if again {
                    kept.routed
                } else {
                    said.unread()
                };
                proof {
                    if !again {
                        said.completion_says(routed);
                    }
                }
                let outcome = if !S::Working::permits(actor, &routed) {
                    Err(Unavailable::NotPermitted)
                } else if again {
                    Ok(kept.reply)
                } else {
                    Err(Unavailable::IdentifierTaken)
                };
                proof {
                    lemma_kept_is_sent(&at, &*store, id, *actor, said, routed, outcome);
                    if called.alone() {
                        lemma_sent_from_same(&called, &at, &*store, id, *actor, said, outcome);
                    }
                }
                return outcome;
            },
            Opened::Working(working) => working,
        };
        // The facts, read on what the unit of work was opened on: the command is true of it.
        let routed = said.complete(&mut working);
        proof {
            said.completion_says(routed);
        }
        if !S::Working::permits(actor, &routed) {
            store.abandon(working);
            proof {
                lemma_new_is_sent(
                    &at,
                    &*store,
                    id,
                    *actor,
                    said,
                    routed,
                    Err(Unavailable::NotPermitted),
                );
                if called.alone() {
                    lemma_sent_from_same(
                        &called,
                        &at,
                        &*store,
                        id,
                        *actor,
                        said,
                        Err(Unavailable::NotPermitted),
                    );
                }
            }
            return Err(Unavailable::NotPermitted);
        }
        let whole = Routed::External(routed);
        proof {
            at.context().sound_is_every_invariant_kept();
            at.context().command_keeps_sound(routed);
        }
        match carry(&mut working, &whole) {
            Ok(work) => {
                let reply = match working.awaiting(&routed) {
                    Some(waiting) => Reply::Waiting(waiting),
                    None => Reply::Done,
                };
                if store.commit(id, actor, &routed, working, work, &reply).is_ok() {
                    proof {
                        lemma_new_is_sent(&at, &*store, id, *actor, said, routed, Ok(reply));
                        if called.alone() {
                            lemma_sent_from_same(
                                &called,
                                &at,
                                &*store,
                                id,
                                *actor,
                                said,
                                Ok(reply),
                            );
                        }
                    }
                    return Ok(reply);
                }
            },
            Err(rejection) => {
                let reply = Reply::Rejected(rejection);
                if store.reject(id, actor, &routed, working, &reply).is_ok() {
                    proof {
                        lemma_new_is_sent(&at, &*store, id, *actor, said, routed, Ok(reply));
                        if called.alone() {
                            lemma_sent_from_same(
                                &called,
                                &at,
                                &*store,
                                id,
                                *actor,
                                said,
                                Ok(reply),
                            );
                        }
                    }
                    return Ok(reply);
                }
            },
        }
        if left == 0 {
            proof {
                lemma_new_is_sent(
                    &at,
                    &*store,
                    id,
                    *actor,
                    said,
                    routed,
                    Err(Unavailable::Conflict),
                );
            }
            return Err(Unavailable::Conflict);
        }
        proof {
            lemma_same_is_moved(&at, &*store);
            lemma_moved_transitive(&called, &at, &*store);
        }
        left -= 1;
    }
}

/// Under a reply kept, the command carried out says what was said and is the command kept when
/// the same actor says the same: it was sent.
proof fn lemma_kept_is_sent<S: Store, C: Said<S::Working>>(
    before: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    said: &C,
    routed: ExternalOf<S::Working>,
    outcome: Result<ReplyOf<S>, Unavailable>,
)
    requires
        before.replies().contains_key(id),
        said.says(routed),
        carried_out(before, after, id, actor, routed, outcome),
        before.replies()[id].actor == actor && said.says(before.replies()[id].routed) ==> routed
            == before.replies()[id].routed,
        outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Untrue),
    ensures
        sent(before, after, id, actor, said, outcome),
{
}

/// With no reply kept, a completion carried out, never answered `Untrue`, was sent.
proof fn lemma_new_is_sent<S: Store, C: Said<S::Working>>(
    before: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    said: &C,
    routed: ExternalOf<S::Working>,
    outcome: Result<ReplyOf<S>, Unavailable>,
)
    requires
        !before.replies().contains_key(id),
        said.completes(routed),
        said.says(routed),
        carried_out(before, after, id, actor, routed, outcome),
        outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Untrue),
    ensures
        sent(before, after, id, actor, said, outcome),
{
}

/// What the outside did with a request handed to it.
#[derive(Clone, Copy, Debug)]
pub enum Asked<Actor, Answer> {
    /// It answered at once: who answers, and what they say.
    Answered { by: Actor, said: Answer },
    /// It took the request. Nothing comes back, or the answer comes later, sent in answer to this
    /// place.
    Taken,
    /// It could not take it now. The request stays pending and is handed over again.
    NotNow,
}

/// What carries the requests of a bounded context out: the application's side of every system
/// outside, and of the clock.
///
/// The world is free in what it answers: whether it answers at once, takes the request or cannot
/// take it now, and what it says. The application answers for which request an answer is: an
/// answer `hand` gives at once is one the application's table gives to the request handed
/// (`answers_to`), who gives it and what it says, with the request's own values in it. Delivery is
/// at least once, so it may be handed a request again; the place names the request, and an answer
/// sent to the same place twice is one command, by its identifier.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not implement `Outside`",
    note = "an application's side of the systems outside a bounded context, and of the clock, says what answers each request at once (`answers_to`: who gives it and what it says, with the request's key in it), takes a request at a place of the outbox (`hand`) and says what it did: answered at once, by whom and what they said (`Answer`, which implements `Said`), an answer `answers_to` gives to that request, took it, or could not take it now"
)]
pub trait Outside<W: Working> {
    /// What an answer from the outside says.
    type Answer: Said<W>;

    /// What this application says an answer to a request is: who gives it and what it says, with
    /// the request's own values in it (its key), so that the answer to one request is never
    /// recorded as the answer to another. It is the application's table of what answers what,
    /// read by a person.
    spec fn answers_to(request: RequestOf<W>, by: ActorOf<W>, said: Self::Answer) -> bool;

    /// Hands the request at this place of the outbox to the outside. An answer at once is one the
    /// table gives to this request.
    fn hand(&mut self, place: u64, request: &RequestOf<W>) -> (asked: Asked<
        ActorOf<W>,
        Self::Answer,
    >)
        ensures
            asked matches Asked::Answered { by, said } ==> Self::answers_to(*request, by, said),
    ;
}

/// What one step of delivery did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery<Reply> {
    /// Nothing is pending.
    Idle,
    /// An answer to the request at this place was carried out already, whoever brought it: the
    /// request was marked delivered, and the outside was not handed it.
    AlreadyAnswered { place: u64 },
    /// The outside could not take the request at this place now; it stays pending.
    NotNow { place: u64 },
    /// The outside took the request at this place, and it was marked delivered.
    Taken { place: u64 },
    /// The outside answered the request at this place at once, and this is what sending the
    /// answer gave. The request was marked delivered where an answer to it was carried out: this
    /// one (`Ok`), or one that came before it (`IdentifierTaken`). It stays pending on any other
    /// failure, which left it unanswered.
    Answered { place: u64, outcome: Result<Reply, Unavailable> },
}

/// The store `after` is `before` with the request at a place marked delivered, and one write of
/// this program: what `Store::deliver` promises. A place at or past the end of the outbox marks
/// nothing.
pub open spec fn delivered_from<S: Stored>(before: &S, after: &S, place: u64) -> bool {
    &&& forall|other: int| #[trigger]
        after.delivered(other) == ((other == place && place < before.outbox().len())
            || before.delivered(other))
    &&& after.context() == before.context()
    &&& after.journal() == before.journal()
    &&& after.outbox() == before.outbox()
    &&& after.later() == before.later()
    &&& after.replies() == before.replies()
    &&& after.writes() == before.writes() + 1
    &&& after.alone() == before.alone()
}

/// What one step of delivery did to the store, from the store `before` it: what `deliver_next`
/// promises.
///
/// - `Idle`: nothing was pending at some point after `before`, and nothing was written.
/// - `AlreadyAnswered`: a reply was kept under the identifier of the answer to the request at the
///   place, and the request was marked delivered.
/// - `NotNow`: the request at the place was pending, the outside could not take it now, and
///   nothing was written.
/// - `Taken`: the request at the place was pending, the outside took it, and it was marked
///   delivered.
/// - `Answered`: the request at the place was pending, and the outside answered it at once, by an
///   answer its table gives to that request (`Outside::answers_to`); the answer was sent
///   (`answered`), and the request marked delivered where an answer to it was carried out, this
///   one (`Ok`) or one before it (`IdentifierTaken`), and left pending otherwise.
///
/// Each speaks of the store `seen` at the point of the order where the request was found pending,
/// of the store `at` where it was read again or where its answer was sent, and of the store `mid`
/// once the answer was sent: a reply is looked for between the first two, and others may act
/// there.
pub open spec fn handed<S: Store, O: Outside<S::Working>>(
    before: &S,
    after: &S,
    delivery: Delivery<ReplyOf<S>>,
) -> bool {
    match delivery {
        Delivery::Idle => {
            &&& exists|at: S| #![trigger moved(before, &at)] moved(before, &at) && same(&at, after)
            &&& forall|place: int|
                0 <= place < after.outbox().len() ==> #[trigger] after.delivered(place)
        },
        Delivery::AlreadyAnswered { place } => exists|at: S|
            #![trigger moved(before, &at)]
            {
                &&& moved(before, &at)
                &&& place < at.outbox().len()
                &&& at.replies().contains_key(CommandId::Answer(place))
                &&& delivered_from(&at, after, place)
            },
        Delivery::NotNow { place } => exists|seen: S|
            #![trigger moved(before, &seen)]
            {
                &&& moved(before, &seen)
                &&& place < seen.outbox().len()
                &&& !seen.delivered(place as int)
                &&& moved(&seen, after)
            },
        Delivery::Taken { place } => exists|seen: S, at: S|
            #![trigger moved(before, &seen), moved(&seen, &at)]
            {
                &&& moved(before, &seen)
                &&& place < seen.outbox().len()
                &&& !seen.delivered(place as int)
                &&& moved(&seen, &at)
                &&& delivered_from(&at, after, place)
            },
        Delivery::Answered { place, outcome } => exists|
            at: S,
            mid: S,
            by: ActorOf<S::Working>,
            said: O::Answer,
        |
            #![trigger answered(&at, &mid, place, by, &said, outcome)]
            {
                &&& moved(before, &at)
                &&& place < at.outbox().len()
                &&& O::answers_to(at.outbox()[place as int], by, said)
                &&& answered(&at, &mid, place, by, &said, outcome)
                &&& if outcome is Ok || outcome == Err::<ReplyOf<S>, Unavailable>(
                    Unavailable::IdentifierTaken,
                ) {
                    delivered_from(&mid, after, place)
                } else {
                    same(&mid, after)
                }
            },
    }
}

/// One step of delivering the outbox: the next request not yet delivered is taken, and what
/// follows is carried out.
///
/// - Nothing pending: `Idle`, and nothing is written.
/// - An answer to the request was carried out already, whoever brought it (a reply is kept under
///   `CommandId::Answer` of its place): the request is marked delivered, and the outside is not
///   handed it (`AlreadyAnswered`).
/// - Otherwise the request is handed to the outside. It could not take it now: nothing is
///   written, and the request stays pending. It took it: the request is marked delivered.
/// - It answered at once: the answer is sent first (`send_answer`), and the request is marked
///   delivered where an answer to it was carried out: this one (`Ok`), or one that came between
///   the reading of the reply and the answer (`IdentifierTaken`). Any other failure left the
///   request unanswered: it stays pending, and the failure is returned. Delivery is at least once,
///   and an answer carried out twice is one command, by its identifier.
///
/// So a request is marked delivered when the outside took it, or when its answer is carried out,
/// whoever brought it, and stays pending only on a failure that left it unanswered. A caller that
/// decides such a request will never pass gives it up (`give_up`).
///
/// `handed` says what it did, of the store `seen` at the point of the order where the request was
/// found pending, of the store `at` where it was read again or where its answer was sent, and of
/// the store `mid` once the answer was sent.
pub fn deliver_next<S: Store, O: Outside<S::Working>>(
    store: &mut S,
    outside: &mut O,
    tries: Tries,
) -> (delivery: Delivery<ReplyOf<S>>) where ContextOf<S>: Sound
    requires
        old(store).context().sound(),
        !old(store).busy(),
    ensures
        final(store).context().sound(),
        !final(store).busy(),
        handed::<S, O>(old(store), final(store), delivery),
{
    let ghost called = *store;
    let place = match store.pending() {
        None => {
            proof {
                lemma_moved_reflexive(&*store);
                assert(moved(&called, &*store) && same(&*store, &*store));
            }
            return Delivery::Idle;
        },
        Some((place, _)) => place,
    };
    let ghost seen = *store;
    // A request whose answer was carried out already, whoever brought it, is not handed again.
    let kept = store.replied(CommandId::Answer(place));
    let ghost checked = *store;
    proof {
        lemma_moved_transitive(&called, &seen, &checked);
    }
    if kept.is_some() {
        store.deliver(place);
        proof {
            assert(moved(&called, &checked) && place < checked.outbox().len()
                && checked.replies().contains_key(CommandId::Answer(place)) && delivered_from(
                &checked,
                &*store,
                place,
            ));
        }
        return Delivery::AlreadyAnswered { place };
    }
    // The request is read again to be handed: it stands at its place still (`moved`).

    let asked = match store.request(place) {
        None => {
            proof {
                lemma_moved_transitive(&seen, &checked, &*store);
                assert(false);
            }
            return Delivery::Idle;
        },
        Some(request) => outside.hand(place, request),
    };
    let ghost read = *store;
    proof {
        lemma_moved_transitive(&seen, &checked, &read);
        lemma_moved_transitive(&called, &checked, &read);
        assert(moved(&called, &seen) && place < seen.outbox().len() && !seen.delivered(
            place as int,
        ));
    }
    match asked {
        Asked::NotNow => {
            proof {
                assert(moved(&seen, &*store));
            }
            Delivery::NotNow { place }
        },
        Asked::Taken => {
            store.deliver(place);
            proof {
                assert(moved(&seen, &read) && delivered_from(&read, &*store, place));
            }
            Delivery::Taken { place }
        },
        Asked::Answered { by, said } => {
            let outcome = send_answer(store, place, &by, &said, tries);
            let ghost mid = *store;
            // Where an answer to the request was carried out, this one or one before it, the
            // request is delivered; any other failure left it unanswered.
            let carried = match outcome {
                Ok(_) => true,
                Err(Unavailable::IdentifierTaken) => true,
                Err(Unavailable::Conflict) => false,
                Err(Unavailable::NotPermitted) => false,
                Err(Unavailable::Untrue) => false,
                Err(Unavailable::ReservedForAnswers) => false,
                Err(Unavailable::NoRequest) => false,
                Err(Unavailable::NotAnAnswer) => false,
            };
            if carried {
                store.deliver(place);
            }
            proof {
                let at = choose|at: S|
                    #![trigger moved(&read, &at)]
                    moved(&read, &at) && answered(&at, &mid, place, by, &said, outcome);
                lemma_moved_transitive(&called, &read, &at);
                // A request, once at a place, stays there: the answer is to the request read.
                assert(at.outbox()[place as int] == read.outbox()[place as int]);
                assert(moved(&called, &at) && place < at.outbox().len());
            }
            let delivery = Delivery::Answered { place, outcome };
            // The place and the outcome the condition reads of the step are the ones here.
            assert(delivery matches Delivery::Answered { place: told, outcome: given } && told
                == place && given == outcome);
            delivery
        },
    }
}

/// Marks the request at a place delivered though nothing answered it, for a caller that decided
/// so: a request `deliver_next` leaves pending, because the outside cannot take it now or because
/// the answer it gave at once failed without being carried out (`NotPermitted`, `NotAnAnswer`, or
/// a conflict the caller will not wait out), is otherwise taken again at every step, and holds up
/// every request behind it. A system that will never take a request is the case it is for. It is
/// `Store::deliver`, and promises the same: the place is marked, a place at or past the end of the
/// outbox marks nothing, and nothing else changes.
pub fn give_up<S: Store>(store: &mut S, place: u64)
    ensures
        delivered_from(old(store), final(store), place),
        final(store).busy() == old(store).busy(),
{
    store.deliver(place);
}

} // verus!
