//! A store, and a command carried out against it: the skeleton of a unit of work, in plain Rust.
//!
//! A store keeps the bounded context, what happened (the journal), the outbox and the reply to
//! each command it carried out. The domain reaches it through the port `bounded_context!` writes
//! (`ShopPort`), and the frame's working set over that port (`ShopWorking<R: ShopPort>`) carries a
//! chain out in memory, proved. Everything here is plain Rust: nothing is proved of a store, and a
//! store's author keeps what each method says.
//!
//! `Store` is one shape of a store, which `execute`, `answer` and `send_later` drive. A store of
//! your own need not implement it: what a command needs is the working set over your port, and
//! the crate's documentation shows the few lines that carry one out with nothing of this module.

use trustbelt_domain::context::{BoundedContext, Routed};
use trustbelt_domain::policy::Deferral;
use trustbelt_domain::reply::Reply;
use trustbelt_domain::work::{
    ActorOf, ExternalOf, RejectionOf, RequestOf, Whole, Work, Working, carry,
};

/// A working set whose context's values a plain store copies: its actors, rejections, what an
/// actor waits for and its requests are `Copy`, as every type a domain block writes is. It is
/// written for every such working set; a store's code names it as its bound.
pub trait Values:
    Working<Context: BoundedContext<Actor: Copy, Rejection: Copy, Waiting: Copy, Request: Copy>>
{
}

impl<W> Values for W where
    W: Working<Context: BoundedContext<Actor: Copy, Rejection: Copy, Waiting: Copy, Request: Copy>>
{
}

/// The bounded context of a working set.
pub type ContextOf<W> = <W as Working>::Context;

/// What an actor still waits for, in the bounded context of a working set.
pub type WaitingOf<W> = <ContextOf<W> as BoundedContext>::Waiting;

/// What the domain decided of a command of a working set's context.
pub type DecidedOf<W> = Decided<RejectionOf<W>, WaitingOf<W>>;

/// What carrying a command out gives: what the domain decided, or why the domain was not asked.
pub type Outcome<W> = Result<DecidedOf<W>, Unavailable>;

/// What a store keeps of each command it replied to, in a working set's context.
pub type ReceiptOf<W> = Receipt<ActorOf<W>, ExternalOf<W>, RejectionOf<W>, WaitingOf<W>>;

/// What the domain decided of a command it was given: one of three outcomes, each named.
///
/// - `Rejected`: the frame's `carry` gave `Err(rejection)`, passed on as it is: the command's own
///   error by its name with what it carries, or the frame's refusal (`NotFound`, `AlreadyExists`,
///   `ChainRejected`). Nothing changed.
/// - `Nothing`: `carry` gave `Ok(work)` with `work.happened` empty. The frame's
///   `lemma_nothing_happened` says that is exactly where the command's own step decided nothing,
///   and that the context is then as it was, nothing sent out and nothing put off.
/// - `Happened`: at least one event.
///
/// The last two carry what the actor still waits for in the context the chain left, as the
/// domain's `reply_to` says it; `reply` gives the domain's `Reply` back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decided<Rejection, Waiting> {
    /// The command was rejected, and why. Nothing changed.
    Rejected(Rejection),
    /// The command was carried out and nothing happened: its own step decided nothing.
    Nothing { awaited: Option<Waiting> },
    /// The command was carried out and something happened.
    Happened { awaited: Option<Waiting> },
}

impl<Rejection: Copy, Waiting: Copy> Decided<Rejection, Waiting> {
    /// The domain's reply: the rejection, or what the actor still waits for (`Waiting`), or
    /// `Done`. It does not tell `Nothing` from `Happened`.
    pub fn reply(&self) -> Reply<Rejection, Waiting> {
        match *self {
            Decided::Rejected(rejection) => Reply::Rejected(rejection),
            Decided::Nothing { awaited } | Decided::Happened { awaited } => match awaited {
                Some(waiting) => Reply::Waiting(waiting),
                None => Reply::Done,
            },
        }
    }
}

/// What stands at a place of the outbox, in a working set's context.
pub type OutgoingOf<W> = Outgoing<RequestOf<W>, ExternalOf<W>>;

/// The place of an entry of the outbox: a key the store gives when it writes the entry, unique in
/// the store and never given again. It is not a position: places need not follow one another,
/// and an entry delivered or not keeps its place. Two stores give two places to the same entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place(pub u64);

/// What names a command, so that sending it twice gives one command and one reply.
///
/// An actor sends a command under a number of its choosing, as wide as a UUID (`Sent`). A command
/// that follows from an entry of the outbox is named by the entry's place: the answer to the
/// request there (`Answer`), and the command put off there (`Later`), so that one delivered twice
/// is one command. `execute` refuses the two from an actor (`ReservedForAnswers`): `answer` and
/// `send_later` alone use them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CommandId {
    /// A command an actor sent, under a number of its choosing: a UUID, or any smaller number.
    Sent(u128),
    /// The answer to the request at this place of the outbox.
    Answer(Place),
    /// The command put off at this place of the outbox.
    Later(Place),
}

/// What stands at a place of the outbox: a request to the outside, or a command of the context put
/// off to a unit of work of its own, with its reason. Both are written with the command that
/// issued them, and delivered by the same step (`deliver_at`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outgoing<Request, External> {
    /// A request to a system outside or to the clock.
    Request(Request),
    /// A command put off, and why.
    Later(External, Deferral),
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
    /// The identifier is kept for the commands that follow from the outbox, and an actor may not
    /// send it.
    ReservedForAnswers,
    /// No request stands at this place of the outbox, so there is nothing to answer; or, for a
    /// command put off, no command put off stands there.
    NoRequest,
    /// The command does not answer the request at this place of the outbox: its row of
    /// `requests` names other commands after `answered by`, or `nothing`.
    NotAnAnswer,
}

/// A write that did not take effect: another writer came between the opening of the unit of work
/// and the write, or the command has a reply already. Nothing was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Conflict;

/// How many times a command is carried out again after a conflict.
#[derive(Clone, Copy, Debug)]
pub struct Tries {
    pub count: u8,
}

/// What a store keeps of a command it replied to: who sent it, the command it brought, and what
/// the domain decided of it. A command sent again under the same identifier gets the same outcome
/// only from the same actor with the same command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt<Actor, External, Rejection, Waiting> {
    pub actor: Actor,
    pub routed: External,
    pub decided: Decided<Rejection, Waiting>,
}

/// What `open` read: the reply already kept under the identifier, or a unit of work.
pub enum Opened<Working, Receipt> {
    /// The command already has a reply; this is what the store kept of it.
    Replied(Receipt),
    /// The command has no reply yet; this unit of work sees the context.
    Working(Working),
}

/// Whether an entry of the outbox was delivered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sent {
    Waiting,
    Delivered,
}

/// One shape of a store, which `execute`, `answer`, `send_later` and the application's `send` and
/// delivery drive. Nothing is proved of it: an implementation keeps what each method says, and
/// the conformance run (`trustbelt-conformance`) compares one with the reference in memory.
///
/// The commands written to a store take effect one after another, in some order, each on
/// everything before it: `commit` and `reject` take effect right after the `open` that handed out
/// the unit of work, or fail with `Conflict` and change nothing. How a store keeps others from
/// coming between (rows locked for update, serializable transactions, versions, one lock) is its
/// own. Every unit of work `open` hands out ends in exactly one of `commit`, `reject` and
/// `abandon`.
///
/// The reads may show what other writers did since the last call. A store that lets anything but
/// the domain's chain write its tables keeps no promise of the domain: the domain is consistent
/// given what is stored was written so.
pub trait Store {
    /// The frame's working set over this store's port: `<Context>Working<YourPort>`, of a whole
    /// bounded context (`Whole`): a context with a fact a tie states is driven only joined.
    type Working: Values + Whole;

    /// What the store kept of a command it replied to.
    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<Self::Working>>;

    /// Begins an attempt to carry out the command under this identifier: what the store kept of
    /// it if it has a reply, or else a unit of work over the store's port that has read and
    /// written nothing yet, both read at one point of the order.
    fn open(&mut self, id: CommandId) -> Opened<Self::Working, ReceiptOf<Self::Working>>;

    /// Ends an attempt that writes nothing. Nothing changes.
    fn abandon(&mut self, working: Self::Working);

    /// Keeps the outcome of a command the domain rejected (`Decided::Rejected`), with its actor and
    /// its command. Nothing else changes.
    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<Self::Working>,
        routed: &ExternalOf<Self::Working>,
        working: Self::Working,
        decided: &DecidedOf<Self::Working>,
    ) -> Result<(), Conflict>;

    /// Writes a command at once or not at all: the aggregates it left (`Over::written` of the
    /// working set puts them through the port), what happened, its requests and the commands it
    /// put off, each at a new place of the outbox, not delivered, and its outcome (`Nothing` or
    /// `Happened`) with its actor and its command.
    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<Self::Working>,
        routed: &ExternalOf<Self::Working>,
        working: Self::Working,
        work: Work<ContextOf<Self::Working>>,
        decided: &DecidedOf<Self::Working>,
    ) -> Result<(), Conflict>;

    /// What stands at this place of the outbox; none where the store gave no such place.
    fn entry(&mut self, place: Place) -> Option<OutgoingOf<Self::Working>>;

    /// The place of one entry not delivered; none when every entry was. Which one is the store's
    /// choice.
    fn undelivered(&mut self) -> Option<Place>;

    /// Marks the entry at this place delivered; a place the store gave no entry changes nothing.
    fn deliver(&mut self, place: Place);
}

/// Carries a command an actor sent out against a store: the whole chain in one write, or a
/// recorded rejection, or nothing.
///
/// An identifier kept for the outbox is refused (`ReservedForAnswers`). The actor must be
/// permitted to send the command, and the facts it carries must be true of what is stored, checked
/// on every attempt. A command sent again by the same actor with the same command gets the reply
/// it got the first time; another command or another actor under the same identifier is refused
/// (`IdentifierTaken`). After a conflict the command is carried out again from what is then
/// stored, up to `tries` times.
pub fn execute<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S::Working> {
    match id {
        CommandId::Sent(_) => carry_out(store, id, actor, routed, tries),
        CommandId::Answer(_) | CommandId::Later(_) => Err(Unavailable::ReservedForAnswers),
    }
}

/// Carries out the answer to the request at a place of the outbox, under the identifier that
/// follows from the place (`CommandId::Answer`). A place that holds no request is refused
/// (`NoRequest`), and so is a command that does not answer the request there (`NotAnAnswer`, by
/// the request's `answered by`), each changing nothing; otherwise it does what `execute` does,
/// but an answer the domain rejected or decided as nothing is told and not kept (`attempt`).
pub fn answer<S: Store>(
    store: &mut S,
    place: Place,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S::Working> {
    match store.entry(place) {
        Some(Outgoing::Request(request)) => {
            if S::Working::answering(&request, routed) {
                carry_out(store, CommandId::Answer(place), actor, routed, tries)
            } else {
                Err(Unavailable::NotAnAnswer)
            }
        }
        Some(Outgoing::Later(..)) | None => Err(Unavailable::NoRequest),
    }
}

/// Carries out the command put off at a place of the outbox, as the domain issued it, sent by
/// `actor`, under the identifier that follows from the place (`CommandId::Later`), as `execute`
/// does. A place that holds no command put off is refused (`NoRequest`).
pub fn send_later<S: Store>(
    store: &mut S,
    place: Place,
    actor: &ActorOf<S::Working>,
    tries: Tries,
) -> Outcome<S::Working> {
    match store.entry(place) {
        Some(Outgoing::Later(routed, _)) => {
            carry_out(store, CommandId::Later(place), actor, &routed, tries)
        }
        Some(Outgoing::Request(_)) | None => Err(Unavailable::NoRequest),
    }
}

/// The body `execute`, `answer` and `send_later` share, once the identifier may be used.
fn carry_out<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S::Working> {
    if !S::Working::permits(actor, routed) {
        return Err(Unavailable::NotPermitted);
    }
    let mut left = tries.count;
    loop {
        let mut working = match store.open(id) {
            Opened::Replied(kept) => {
                return if S::Working::same_actor(&kept.actor, actor)
                    && S::Working::same_command(&kept.routed, routed)
                {
                    Ok(kept.decided)
                } else {
                    Err(Unavailable::IdentifierTaken)
                };
            }
            Opened::Working(working) => working,
        };
        if !working.checks(routed) {
            store.abandon(working);
            return Err(Unavailable::Untrue);
        }
        // `checks` just found the facts true of what the unit of work was opened on: what
        // `attempt` asks of the command.
        match attempt(store, id, actor, routed, working) {
            Ok(decided) => return Ok(decided),
            Err(Conflict) if left == 0 => return Err(Unavailable::Conflict),
            Err(Conflict) => left -= 1,
        }
    }
}

/// Carries a command out on a unit of work and writes what came of it: the chain and its outcome
/// (`commit`), or the rejection (`reject`).
///
/// Under an answer's identifier only an answer that changed something is kept: one the domain
/// rejected, or decided as nothing (`Decided::Nothing`), is told to its sender and not kept, and
/// the unit of work is abandoned, so the request stays open for a later answer. A clock that wakes
/// a process before its day so spends nothing.
///
/// The caller keeps what the frame's `carry` requires, which Verus proves of the domain but not
/// of this call: the context the unit of work sees is steady, which holds of a store every writer
/// of which went through the domain's chain, and the command's facts are true of it, which the
/// caller found by `Working::checks` or made so by reading them (`ReadsFacts::read_facts`).
pub fn attempt<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    mut working: S::Working,
) -> Result<DecidedOf<S::Working>, Conflict> {
    let answer = matches!(id, CommandId::Answer(_));
    match carry(&mut working, &Routed::External(*routed)) {
        Ok(work) => {
            let awaited = working.awaiting(routed);
            let decided = if work.happened.is_empty() {
                Decided::Nothing { awaited }
            } else {
                Decided::Happened { awaited }
            };
            if answer && work.happened.is_empty() {
                store.abandon(working);
                return Ok(decided);
            }
            store
                .commit(id, actor, routed, working, work, &decided)
                .map(|()| decided)
        }
        Err(rejection) => {
            let decided = Decided::Rejected(rejection);
            if answer {
                store.abandon(working);
                return Ok(decided);
            }
            store
                .reject(id, actor, routed, working, &decided)
                .map(|()| decided)
        }
    }
}
