//! The store: the one place the proofs trust, and the command carried out against it.

use crate::context::Sound;
use crate::context::{BoundedContext, Routed};
#[cfg(verus_only)]
use crate::context::{Chained, carried};
#[cfg(verus_only)]
use crate::policy::Deferral;
use crate::table::Key;
use crate::work::{ActorOf, ExternalOf, RequestOf, Work, Working, carry};
#[cfg(verus_only)]
use crate::work::{DomainEventOf, InternalOf, RejectionOf};
use vstd::prelude::*;

verus! {

/// What the actor of a command is told. The domain decides it; a store never does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply<Rejection, Waiting> {
    /// The command was rejected, and why. Nothing changed.
    Rejected(Rejection),
    /// Everything the command asked for is done.
    Done,
    /// The command was carried out and something is still awaited.
    Waiting(Waiting),
}

/// The command could not be carried out now, for no reason of the bounded context. Nothing was
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unavailable {
    /// Other commands kept changing what this one read.
    Conflict,
    /// This actor may not send this command.
    NotPermitted,
    /// A fact the command carries is not true of what is stored.
    Untrue,
    /// The identifier already names another command, or the same command from another actor.
    IdentifierTaken,
    /// The identifier is kept for the answers to requests, and an actor may not send it.
    ReservedForAnswers,
    /// No request stands at this place of the outbox, so there is nothing to answer.
    NoRequest,
    /// The command does not answer the request at this place of the outbox: its row of
    /// `requests` names other commands after `answered by`, or `nothing`.
    NotAnAnswer,
}

/// How many times a command is carried out again after a conflict.
#[derive(Clone, Copy, Debug)]
pub struct Tries {
    pub count: u8,
}

/// What a store keeps of a command it replied to: who sent it, the routed command it brought, and
/// the reply. A command sent again under the same identifier gets the same reply only from the
/// same actor with the same routed command.
#[derive(Clone, Copy, Debug)]
pub struct Receipt<Actor, External, Rejection, Waiting> {
    pub actor: Actor,
    pub routed: External,
    pub reply: Reply<Rejection, Waiting>,
}

/// The bounded context a store holds.
pub type ContextOf<S> = <<S as Stored>::Working as Working>::Context;

/// What a store's actors are told.
pub type ReplyOf<S> = Reply<
    <ContextOf<S> as BoundedContext>::Rejection,
    <ContextOf<S> as BoundedContext>::Waiting,
>;

/// What a store keeps of each command it replied to.
pub type ReceiptOf<S> = Receipt<
    ActorOf<<S as Stored>::Working>,
    ExternalOf<<S as Stored>::Working>,
    <ContextOf<S> as BoundedContext>::Rejection,
    <ContextOf<S> as BoundedContext>::Waiting,
>;

/// What names a command, so that sending it twice gives one command and one reply: one an actor
/// sent, under a number of its choosing as wide as a UUID, or the answer to the request at a place
/// of the outbox.
///
/// It is the frame's, the same for every bounded context and every store. The answers are a kind
/// of their own: an answer's identifier follows from the request's place, so an answer delivered
/// twice is one command sent twice, and `execute` carries it out once; and it is never the
/// identifier of a command an actor sends (`lemma_answers_stand_apart`). `execute` refuses an
/// answer's identifier from an actor, and only `answer` uses them, so one cannot be taken by
/// guessing it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum CommandId {
    /// A command an actor sent, under a number of its choosing: a UUID, or any smaller number.
    Sent(u128),
    /// The answer to the request at this place of the outbox.
    Answer(u64),
}

impl Key for CommandId {
    fn same_key(&self, other: &Self) -> (same: bool) {
        *self == *other
    }
}

/// What `CommandId` promises the store's contract: the answer to a place is never a command an
/// actor sends, and the answers to two places are two identifiers.
pub proof fn lemma_answers_stand_apart(place: u64, other: u64, sent: u128)
    ensures
        CommandId::Answer(place) != CommandId::Sent(sent),
        CommandId::Answer(place) == CommandId::Answer(other) <==> place == other,
{
}

/// What a store holds, at one point of the order of the commands written to it (see `Store`). It
/// is a trait of its own so that `moved` and `same` can speak of it, and `Store` of them.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not implement `Stored`",
    note = "a store says what it holds at one point of the order of commands: its working set type, the bounded context, what happened, the outbox, the commands put off, the replies it kept and which requests were delivered; how many writes this program made (`writes`), whether a unit of work is open (`busy`) and whether it has one writer (`alone`); and it proves that only a place of the outbox is delivered"
)]
pub trait Stored: Sized {
    type Working: Working;

    spec fn context(&self) -> ContextOf<Self>;

    spec fn journal(&self) -> Seq<DomainEventOf<Self::Working>>;

    spec fn outbox(&self) -> Seq<RequestOf<Self::Working>>;

    spec fn later(&self) -> Seq<(ExternalOf<Self::Working>, Deferral)>;

    /// What the store kept of each command it replied to: the actor, the routed command and the
    /// reply.
    spec fn replies(&self) -> Map<CommandId, ReceiptOf<Self>>;

    /// Whether the request at this place of the outbox was delivered.
    spec fn delivered(&self, place: int) -> bool;

    /// How many writes this program made through this store: each `commit` and `reject` that
    /// succeeded, and each `deliver`. Other writers' commands are not counted (`moved` keeps it),
    /// so a condition can tell a write of this program from one of another writer.
    spec fn writes(&self) -> nat;

    /// Whether a unit of work this program opened is not ended yet. `open` hands one out only
    /// when none is, and `commit`, `reject` or `abandon` ends it, so every unit of work ends in
    /// exactly one of them. It is this program's own, so `moved` and `same` do not speak of it;
    /// each method says what it does to it.
    spec fn busy(&self) -> bool;

    /// Whether this store has one writer, this program. It never changes. A store that is alone
    /// promises more: every read changes nothing (`same`), `commit` and `reject` succeed exactly
    /// when the command has no reply yet, and so `execute` and `answer` keep `carried_out` from
    /// the store at the call and never answer `Conflict`. `memory::Memory` is alone. A store
    /// that other writers share says it is not, and promises only what `moved` allows.
    spec fn alone(&self) -> bool;

    /// Only a place of the outbox is delivered, at all times. With `commit` keeping `delivered`
    /// for every place, a new request is never born delivered.
    proof fn delivered_only_in_outbox(&self, place: int)
        ensures
            self.delivered(place) ==> 0 <= place < self.outbox().len(),
    ;
}

/// What a store promises. This contract is the only assumption the proofs make about storage.
///
/// A store holds the bounded context, what happened, the requests to the outside, the commands put
/// off, and what it keeps of each command it replied to. It may serve many writers at once, or say
/// that it has one (`alone`).
///
/// **The order of the commands.** The commands written to a store take effect one after another,
/// in some order, and each is carried out on everything before it in that order. Every condition
/// here speaks of the store in that order. A value of the store a program holds is the store at
/// one point of it: the point of the program's last call.
///
/// **Others act in between.** Between two calls a program makes, other writers' commands may have
/// taken their place in the order. `moved` says what a program may still rely on then. The reads
/// that begin an attempt (`open`, `replied`, `request`, `pending`) admit it: they promise
/// `moved(old(self), final(self))` and say what they read of the final store. That other writers
/// keep the context sound is an assumption of this contract: it is true when every writer goes
/// through `execute` and `answer`, and a store that lets anything else write answers for it.
///
/// **What each write may do.** `commit` and `reject` take effect right after the attempt's `open`
/// in the order, with nothing of anyone else between: a write that succeeds is carried out on the
/// context the working set was opened on, and one that cannot be (another writer came between)
/// fails and changes nothing. `deliver` marks one request and changes nothing else. Each write
/// that succeeds counts as one of this program's (`writes`), and every unit of work `open` hands
/// out ends in `commit`, `reject` or `abandon` (`busy`).
///
/// **One writer or many.** A store that is alone (`alone`) promises that every read changes
/// nothing and that `commit` and `reject` succeed exactly when the command has no reply yet; then
/// `execute` and `answer` keep `carried_out` from the store at the call and never answer
/// `Conflict`. A store that is not alone promises only what `moved` allows, and may fail any
/// write.
///
/// **The means are the adapter's.** How a store keeps others from coming between (rows locked for
/// update, unique indexes, serializable transactions, versions, one lock, another database) is its
/// own choice and is not named here. `docs/writing-a-store.md` says this for a person.
#[diagnostic::on_unimplemented(
    message = "`{Self}` does not implement `Store`",
    note = "a store gives what it kept of a command it replied to (`replied`), opens a unit of work that sees the reply already kept or the bounded context (`open`), records a rejection (`reject`), commits a command in one atomic write (`commit`), or ends an attempt that writes nothing (`abandon`), gives the request at a place (`request`) and one not yet delivered (`pending`), and marks one delivered (`deliver`); each read may see what other writers did since the last call (`moved`), and changes nothing in a store that is alone; each write takes effect right after the attempt's `open` or fails"
)]
pub trait Store: Stored {
    /// The request at this place of the outbox; none past its end. Others may have acted since
    /// the last call.
    fn request(&mut self, place: u64) -> (found: Option<&RequestOf<Self::Working>>)
        ensures
            moved(old(self), final(self)),
            final(self).busy() == old(self).busy(),
            old(self).alone() ==> same(old(self), final(self)),
            match found {
                Some(request) => place < final(self).outbox().len() && *request
                    == final(self).outbox()[place as int],
                None => place >= final(self).outbox().len(),
            },
    ;

    /// A request not yet delivered, with its place in the outbox; none when all were. Others may
    /// have acted since the last call.
    fn pending(&mut self) -> (next: Option<(u64, &RequestOf<Self::Working>)>)
        ensures
            moved(old(self), final(self)),
            final(self).busy() == old(self).busy(),
            old(self).alone() ==> same(old(self), final(self)),
            match next {
                Some(found) => found.0 < final(self).outbox().len() && !final(self).delivered(
                    found.0 as int,
                ) && *found.1 == final(self).outbox()[found.0 as int],
                None => forall|place: int|
                    0 <= place < final(self).outbox().len() ==> #[trigger] final(self).delivered(
                        place,
                    ),
            },
    ;

    /// Marks the request at this place delivered; a place at or past the end of the outbox
    /// changes nothing. Nothing else changes. Delivery is at least once: a request may be sent
    /// again before it is marked, so its answer is a command whose identifier is
    /// `CommandId::Answer` of its place.
    fn deliver(&mut self, place: u64)
        ensures
            forall|other: int| #[trigger]
                final(self).delivered(other) == ((other == place && place < old(
                    self,
                ).outbox().len()) || old(self).delivered(other)),
            final(self).context() == old(self).context(),
            final(self).journal() == old(self).journal(),
            final(self).outbox() == old(self).outbox(),
            final(self).later() == old(self).later(),
            final(self).replies() == old(self).replies(),
            final(self).writes() == old(self).writes() + 1,
            final(self).busy() == old(self).busy(),
            final(self).alone() == old(self).alone(),
    ;

    /// What the store kept of a command it replied to. Others may have acted since the last call.
    fn replied(&mut self, id: CommandId) -> (receipt: Option<ReceiptOf<Self>>)
        ensures
            moved(old(self), final(self)),
            final(self).busy() == old(self).busy(),
            old(self).alone() ==> same(old(self), final(self)),
            match receipt {
                Some(kept) => final(self).replies().contains_key(id) && kept
                    == final(self).replies()[id],
                None => !final(self).replies().contains_key(id),
            },
    ;

    /// Begins an attempt to carry out the command under this identifier: what the store kept of
    /// it if it already has a reply, or else a unit of work that sees the context and has written
    /// nothing yet, both read at one point of the order. Others may have acted since the last
    /// call. The unit of work reads the aggregates it needs through the context's port when it
    /// needs them (`work::Over`), all at that point of the order.
    fn open(&mut self, id: CommandId) -> (opened: Opened<Self::Working, ReceiptOf<Self>>)
        requires
            !old(self).busy(),
        ensures
            moved(old(self), final(self)),
            old(self).alone() ==> same(old(self), final(self)),
            match opened {
                Opened::Replied(kept) => {
                    &&& final(self).replies().contains_key(id)
                    &&& kept == final(self).replies()[id]
                    &&& !final(self).busy()
                },
                Opened::Working(working) => {
                    &&& !final(self).replies().contains_key(id)
                    &&& working.view() == final(self).context()
                    &&& working.opened_on() == final(self).context()
                    &&& final(self).busy()
                },
            },
    ;

    /// Records that a command was rejected, with its actor and the routed command, on the context
    /// the working set was opened on. Nothing else changes. It fails, and changes nothing, when it
    /// cannot take effect right after the attempt's `open`: a command that already has a reply is
    /// never given another, and a store fails it as well when another writer came between. The
    /// working set is given so that a store may check what was read.
    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<Self::Working>,
        routed: &ExternalOf<Self::Working>,
        working: Self::Working,
        reply: &ReplyOf<Self>,
    ) -> (written: Result<(), Unavailable>)
        requires
            old(self).busy(),
        ensures
            !final(self).busy(),
            final(self).alone() == old(self).alone(),
            old(self).alone() ==> (written is Ok <==> !old(self).replies().contains_key(id)),
            final(self).context() == old(self).context(),
            final(self).journal() == old(self).journal(),
            final(self).outbox() == old(self).outbox(),
            final(self).later() == old(self).later(),
            forall|place: int| #[trigger]
                final(self).delivered(place) == old(self).delivered(place),
            match written {
                Ok(()) => {
                    &&& !old(self).replies().contains_key(id)
                    &&& final(self).replies() == old(self).replies().insert(
                        id,
                        Receipt { actor: *actor, routed: *routed, reply: *reply },
                    )
                    &&& final(self).writes() == old(self).writes() + 1
                },
                Err(_) => {
                    &&& final(self).replies() == old(self).replies()
                    &&& final(self).writes() == old(self).writes()
                },
            },
    ;

    /// Ends an attempt that writes nothing: the unit of work is given back, and nothing changes.
    /// Every unit of work `open` hands out ends in exactly one of `commit`, `reject` and
    /// `abandon` (`busy`), so a store that holds a transaction or a lock for it knows when to let
    /// go. An `open` that answers `Replied` hands out no unit of work, and holds nothing once it
    /// returns.
    fn abandon(&mut self, working: Self::Working)
        requires
            old(self).busy(),
        ensures
            !final(self).busy(),
            same(old(self), final(self)),
    ;

    /// Writes a command: the aggregates it left, what happened, its requests, the commands it put
    /// off and its reply with its actor and the routed command, all at once or not at all. It
    /// fails, and changes nothing, when it cannot take effect right after the attempt's `open`: a
    /// command that already has a reply is never given another, and a store fails it as well when
    /// another writer came between.
    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<Self::Working>,
        routed: &ExternalOf<Self::Working>,
        working: Self::Working,
        work: Work<ContextOf<Self>>,
        reply: &ReplyOf<Self>,
    ) -> (written: Result<(), Unavailable>)
        requires
            old(self).busy(),
        ensures
            !final(self).busy(),
            final(self).alone() == old(self).alone(),
            old(self).alone() ==> (written is Ok <==> !old(self).replies().contains_key(id)),
            forall|place: int| #[trigger]
                final(self).delivered(place) == old(self).delivered(place),
            match written {
                Ok(()) => {
                    &&& !old(self).replies().contains_key(id)
                    &&& final(self).context() == working.view()
                    &&& final(self).journal() == old(self).journal() + work.happened@
                    &&& final(self).outbox() == old(self).outbox() + work.outbox@
                    &&& final(self).later() == old(self).later() + work.later@
                    &&& final(self).replies() == old(self).replies().insert(
                        id,
                        Receipt { actor: *actor, routed: *routed, reply: *reply },
                    )
                    &&& final(self).writes() == old(self).writes() + 1
                },
                Err(_) => {
                    &&& final(self).writes() == old(self).writes()
                    &&& final(self).context() == old(self).context()
                    &&& final(self).journal() == old(self).journal()
                    &&& final(self).outbox() == old(self).outbox()
                    &&& final(self).later() == old(self).later()
                    &&& final(self).replies() == old(self).replies()
                },
            },
    ;
}

/// What `open` read: the reply already kept under the identifier, or a unit of work.
pub enum Opened<Working, Receipt> {
    /// The command already has a reply; this is what the store kept of it.
    Replied(Receipt),
    /// The command has no reply yet; this unit of work sees the context.
    Working(Working),
}

/// Others acted in between: the store `after` may follow `before` by other writers' commands.
/// What a program may still rely on:
///
/// - a sound context stays sound (an assumption of the contract: see `Store`);
/// - every reply already stored is still stored, unchanged;
/// - the outbox, the journal and the commands put off only grew at their end: what stood at a place
///   still stands there (`grew`);
/// - what was delivered stays delivered;
/// - this program made no write: others' commands are not its writes;
/// - the store has one writer exactly when it had (`alone`).
pub open spec fn moved<S: Stored>(before: &S, after: &S) -> bool {
    &&& before.context().sound() ==> after.context().sound()
    &&& forall|id: CommandId| #[trigger]
        before.replies().contains_key(id) ==> after.replies().contains_key(id)
            && after.replies()[id] == before.replies()[id]
    &&& grew(before.outbox(), after.outbox())
    &&& grew(before.journal(), after.journal())
    &&& grew(before.later(), after.later())
    &&& forall|place: int| #[trigger] before.delivered(place) ==> after.delivered(place)
    &&& after.writes() == before.writes()
    &&& after.alone() == before.alone()
}

/// Nothing moved: a store follows itself.
pub proof fn lemma_moved_reflexive<S: Stored>(store: &S)
    ensures
        moved(store, store),
{
}

/// What others did in two stretches, they did in one.
pub proof fn lemma_moved_transitive<S: Stored>(first: &S, second: &S, third: &S)
    requires
        moved(first, second),
        moved(second, third),
    ensures
        moved(first, third),
{
    lemma_grew_transitive(first.outbox(), second.outbox(), third.outbox());
    lemma_grew_transitive(first.journal(), second.journal(), third.journal());
    lemma_grew_transitive(first.later(), second.later(), third.later());
}

/// A sequence only grew at its end: what stood at a place still stands there.
pub open spec fn grew<T>(before: Seq<T>, after: Seq<T>) -> bool {
    &&& before.len() <= after.len()
    &&& forall|place: int| 0 <= place < before.len() ==> #[trigger] after[place] == before[place]
}

/// What grew twice at its end grew at its end.
pub proof fn lemma_grew_transitive<T>(first: Seq<T>, second: Seq<T>, third: Seq<T>)
    requires
        grew(first, second),
        grew(second, third),
    ensures
        grew(first, third),
{
    assert forall|place: int| 0 <= place < first.len() implies #[trigger] third[place]
        == first[place] by {
        assert(second[place] == first[place]);
    }
}

/// Nothing changed is a case of others acting in between.
pub proof fn lemma_same_is_moved<S: Stored>(before: &S, after: &S)
    requires
        same(before, after),
    ensures
        moved(before, after),
{
}

/// Nothing changed twice is nothing changed.
pub proof fn lemma_same_transitive<S: Stored>(first: &S, second: &S, third: &S)
    requires
        same(first, second),
        same(second, third),
    ensures
        same(first, third),
{
}

/// What carrying a command out did from a store, it did from any store with nothing changed
/// before it.
pub proof fn lemma_carried_out_from_same<S: Store>(
    before: &S,
    at: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    routed: ExternalOf<S::Working>,
    outcome: Result<ReplyOf<S>, Unavailable>,
)
    requires
        same(before, at),
        carried_out(at, after, id, actor, routed, outcome),
    ensures
        carried_out(before, after, id, actor, routed, outcome),
{
    if outcome is Err || at.replies().contains_key(id) {
        lemma_same_transitive(before, at, after);
    }
}

/// Nothing of the store changed.
pub open spec fn same<S: Stored>(before: &S, after: &S) -> bool {
    &&& after.context() == before.context()
    &&& after.journal() == before.journal()
    &&& after.outbox() == before.outbox()
    &&& after.later() == before.later()
    &&& after.replies() == before.replies()
    &&& forall|place: int| #[trigger] after.delivered(place) == before.delivered(place)
    &&& after.writes() == before.writes()
    &&& after.alone() == before.alone()
}

/// The reply to a command that was carried out.
pub open spec fn reply_to<B: BoundedContext>(context: B, routed: B::External) -> Reply<
    B::Rejection,
    B::Waiting,
> {
    match context.awaited(&routed) {
        Some(waiting) => Reply::Waiting(waiting),
        None => Reply::Done,
    }
}

/// What carrying a command out under an identifier did to the store, and why each failure was
/// answered. `execute` and `answer` both keep it, once they know the identifier may be used.
///
/// - An actor without the permit is answered `NotPermitted`, and only such an actor.
/// - A command whose identifier already has a reply gets that reply when the same actor sends
///   the same routed command, and `IdentifierTaken` otherwise; nothing changes either way.
/// - A new command whose facts are not true of what is stored is answered `Untrue`, and only such
///   a command. Otherwise the whole chain is written at once with its reply, or its rejection is
///   recorded; or the store kept refusing the write and the answer is `Conflict`.
/// - A failure changes nothing.
/// - Carrying a new command out or recording its rejection costs exactly one write of this
///   program; every other case costs none (`writes`).
pub open spec fn carried_out<S: Store>(
    before: &S,
    after: &S,
    id: CommandId,
    actor: ActorOf<S::Working>,
    routed: ExternalOf<S::Working>,
    outcome: Result<ReplyOf<S>, Unavailable>,
) -> bool {
    let permitted = <ContextOf<S> as BoundedContext>::permitted(&actor, &routed);
    let earlier = before.replies().contains_key(id);
    let kept = before.replies()[id];
    let alike = kept.actor == actor && kept.routed == routed;
    match outcome {
        Err(failure) => {
            &&& same(before, after)
            &&& match failure {
                Unavailable::NotPermitted => !permitted,
                Unavailable::IdentifierTaken => permitted && earlier && !alike,
                Unavailable::Untrue => permitted && !earlier && !before.context().truthful(&routed),
                Unavailable::Conflict => permitted && !earlier && before.context().truthful(
                    &routed,
                ),
                Unavailable::ReservedForAnswers => false,
                Unavailable::NoRequest => false,
                Unavailable::NotAnAnswer => false,
            }
        },
        Ok(reply) => {
            &&& permitted
            &&& if earlier {
                alike && reply == kept.reply && same(before, after)
            } else {
                &&& before.context().truthful(&routed)
                &&& after.writes() == before.writes() + 1
                &&& after.alone() == before.alone()
                &&& forall|place: int| #[trigger] after.delivered(place) == before.delivered(place)
                &&& after.replies() == before.replies().insert(id, Receipt { actor, routed, reply })
                &&& match carried(before.context(), Routed::External(routed)) {
                    Ok(done) => {
                        &&& after.context() == done.context
                        &&& after.journal() =~= before.journal() + done.happened
                        &&& after.outbox() =~= before.outbox() + done.outbox
                        &&& after.later() =~= before.later() + done.later
                        &&& reply == reply_to(done.context, routed)
                    },
                    Err(rejection) => {
                        &&& after.context() == before.context()
                        &&& after.journal() == before.journal()
                        &&& after.outbox() == before.outbox()
                        &&& after.later() == before.later()
                        &&& reply == Reply::<
                            RejectionOf<S::Working>,
                            <ContextOf<S> as BoundedContext>::Waiting,
                        >::Rejected(rejection)
                    },
                }
            }
        },
    }
}

/// Carries a command an actor sent out against the store: the whole command in one atomic write,
/// or a recorded rejection, or nothing.
///
/// An identifier kept for answers is refused (`ReservedForAnswers`): an answer is carried out by
/// `answer`. Otherwise the actor must be permitted to send the command, and the facts the command
/// carries must be true of what is stored: both are checked here, and the facts again on every
/// repeat. A command sent again by the same actor with the same routed command gets the reply it
/// got the first time; another routed command or another actor under the same identifier is
/// refused (`IdentifierTaken`). After a conflict the command is carried out again from what is
/// then stored, up to `tries` times.
///
/// Other writers may act while it runs, so its condition speaks of the store `at` the point of the
/// order where the command was carried out or rejected: others moved the store there from where it
/// was at the call, and `carried_out` says what happened from there. A failure changed nothing of
/// this call's own doing. Over a store that is alone, `carried_out` holds from the store at the
/// call, and the answer is never `Conflict`. It begins and ends with no unit of work open.
pub fn execute<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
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
                moved(old(store), &at) && carried_out(
                    &at,
                    final(store),
                    id,
                    *actor,
                    *routed,
                    outcome,
                )
            &&& old(store).alone() ==> carried_out(
                old(store),
                final(store),
                id,
                *actor,
                *routed,
                outcome,
            ) && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
        },
{
    if let CommandId::Answer(_) = id {
        return Err(Unavailable::ReservedForAnswers);
    }
    carry_out(store, id, actor, routed, tries)
}

/// Carries out the answer to the request at a place of the outbox, under the identifier that
/// follows from the place (`CommandId::Answer`). A place that holds no request is refused
/// (`NoRequest`), and so is a command that does not answer the request there (`NotAnAnswer`,
/// by `BoundedContext::answers`), each changing nothing; otherwise it does what `execute` does.
/// As there, the condition speaks of the store `at` the point of the order where the answer was
/// carried out or rejected; a request, once at a place, stays there (`moved`), so it is the
/// request read at the call.
pub fn answer<S: Store>(
    store: &mut S,
    place: u64,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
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
            moved(old(store), &at) && if place >= at.outbox().len() {
                outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NoRequest) && same(
                    &at,
                    final(store),
                )
            } else if !<ContextOf<S> as BoundedContext>::answers(
                at.outbox()[place as int],
                *routed,
            ) {
                outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NotAnAnswer) && same(
                    &at,
                    final(store),
                )
            } else {
                carried_out(&at, final(store), CommandId::Answer(place), *actor, *routed, outcome)
            },
        old(store).alone() ==> if place < old(store).outbox().len() {
            if <ContextOf<S> as BoundedContext>::answers(
                old(store).outbox()[place as int],
                *routed,
            ) {
                carried_out(
                    old(store),
                    final(store),
                    CommandId::Answer(place),
                    *actor,
                    *routed,
                    outcome,
                ) && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
            } else {
                outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NotAnAnswer) && same(
                    old(store),
                    final(store),
                )
            }
        } else {
            outcome == Err::<ReplyOf<S>, Unavailable>(Unavailable::NoRequest) && same(
                old(store),
                final(store),
            )
        },
{
    let ghost called = *store;
    // Whether a request stands at the place, and whether the command answers it.
    let (held, answers) = match store.request(place) {
        None => (false, false),
        Some(request) => (true, S::Working::answering(request, routed)),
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
            assert(moved(&called, &*store) && same(&*store, &*store));
        }
        return Err(Unavailable::NotAnAnswer);
    }
    let id = CommandId::Answer(place);
    let outcome = carry_out(store, id, actor, routed, tries);
    proof {
        let at = choose|at: S|
            #![trigger moved(&asked, &at)]
            moved(&asked, &at) && carried_out(&at, &*store, id, *actor, *routed, outcome);
        lemma_moved_transitive(&called, &asked, &at);
        assert(at.outbox()[place as int] == asked.outbox()[place as int]);
        assert(moved(&called, &at) && place < at.outbox().len());
        if called.alone() {
            lemma_carried_out_from_same(&called, &asked, &*store, id, *actor, *routed, outcome);
        }
    }
    outcome
}

/// The body `execute` and `answer` share, once the identifier may be used.
fn carry_out<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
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
            moved(old(store), &at) && carried_out(&at, final(store), id, *actor, *routed, outcome),
        old(store).alone() ==> carried_out(old(store), final(store), id, *actor, *routed, outcome)
            && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict),
{
    let ghost called = *store;
    let whole = Routed::External(*routed);
    if !S::Working::permits(actor, routed) {
        proof {
            lemma_moved_reflexive(&*store);
            assert(moved(&called, &*store));
        }
        return Err(Unavailable::NotPermitted);
    }
    let mut left = tries.count;
    loop
        invariant
            moved(&called, store),
            called.alone() ==> same(&called, store),
            !store.busy(),
            called == *old(store),
            called.context().sound(),
            whole == Routed::<ExternalOf<S::Working>, InternalOf<S::Working>>::External(*routed),
            <ContextOf<S> as BoundedContext>::permitted(actor, routed),
        decreases left,
    {
        let ghost before = *store;
        // Each attempt begins by reading the reply and the context at one point of the order: a
        // reply stored meanwhile is answered, not a conflict, and the facts are checked on what
        // this attempt reads.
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
                let outcome = if S::Working::same_actor(&kept.actor, actor)
                    && S::Working::same_command(&kept.routed, routed) {
                    Ok(kept.reply)
                } else {
                    Err(Unavailable::IdentifierTaken)
                };
                proof {
                    if called.alone() {
                        lemma_carried_out_from_same(
                            &called,
                            &at,
                            &*store,
                            id,
                            *actor,
                            *routed,
                            outcome,
                        );
                    }
                }
                return outcome;
            },
            Opened::Working(working) => working,
        };
        if !working.checks(routed) {
            store.abandon(working);
            proof {
                if called.alone() {
                    lemma_carried_out_from_same(
                        &called,
                        &at,
                        &*store,
                        id,
                        *actor,
                        *routed,
                        Err(Unavailable::Untrue),
                    );
                }
            }
            return Err(Unavailable::Untrue);
        }
        proof {
            at.context().sound_is_every_invariant_kept();
            at.context().command_keeps_sound(*routed);
        }
        match carry(&mut working, &whole) {
            Ok(work) => {
                let reply = match working.awaiting(routed) {
                    Some(waiting) => Reply::Waiting(waiting),
                    None => Reply::Done,
                };
                if store.commit(id, actor, routed, working, work, &reply).is_ok() {
                    proof {
                        if called.alone() {
                            lemma_carried_out_from_same(
                                &called,
                                &at,
                                &*store,
                                id,
                                *actor,
                                *routed,
                                Ok(reply),
                            );
                        }
                    }
                    return Ok(reply);
                }
            },
            Err(rejection) => {
                let reply = Reply::Rejected(rejection);
                if store.reject(id, actor, routed, working, &reply).is_ok() {
                    proof {
                        if called.alone() {
                            lemma_carried_out_from_same(
                                &called,
                                &at,
                                &*store,
                                id,
                                *actor,
                                *routed,
                                Ok(reply),
                            );
                        }
                    }
                    return Ok(reply);
                }
            },
        }
        if left == 0 {
            return Err(Unavailable::Conflict);
        }
        proof {
            lemma_same_is_moved(&at, &*store);
            lemma_moved_transitive(&called, &at, &*store);
        }
        left -= 1;
    }
}

} // verus!
