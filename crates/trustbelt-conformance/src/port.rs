//! Everything in this crate that touches the frame's `Stored`, `Store`, `execute` and `answer`:
//! what a program reads of a store, the store that misbehaves on purpose, the store with a planted
//! fault, and the calls the run makes. When the store's contract changes, this is the module to
//! change.

use core::fmt::Debug;
use trustbelt_domain::context::{BoundedContext, Sound};
use trustbelt_domain::memory::{Memory, Whole};
use trustbelt_domain::policy::Deferral;
use trustbelt_domain::store::{
    CommandId, ContextOf, Opened, ReceiptOf, ReplyOf, Store, Stored, Tries, Unavailable, answer,
    execute,
};
use trustbelt_domain::work::{ActorOf, DomainEventOf, ExternalOf, RequestOf, Work, Working};

/// A command put off, with its reason.
pub type PutOff<W> = (ExternalOf<W>, Deferral);

/// What a program can read of a store beyond the methods of `Store`: every aggregate it holds,
/// everything that happened and every command put off, in order. The outbox is read through
/// `Store::request`.
///
/// The frame's contract has no way to read these, and the port of a context reads one aggregate
/// at a time, as a command needs it: a store implements this trait so that the conformance run, and
/// nothing else, can compare them. Each item is handed to `visit` in turn, so a store that reads
/// its rows from a database need not keep them.
pub trait Inspect: Store {
    /// The port that holds the whole bounded context in memory, which `bounded_context!` writes
    /// (`ShopInMemory`): what the run compares of the aggregates of every store alike.
    type Whole;

    /// Every aggregate the store holds, put into the port that holds the context in memory: for
    /// the conformance run alone.
    fn whole(&self) -> Self::Whole;

    /// Everything that happened, in order.
    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<Self::Working>));

    /// Every command put off, with its reason, in order.
    fn later(&self, visit: &mut dyn FnMut(&PutOff<Self::Working>));
}

impl<W: Whole> Inspect for Memory<W>
where
    <W::Context as BoundedContext>::Rejection: Copy,
    <W::Context as BoundedContext>::Waiting: Copy,
    ActorOf<W>: Copy,
{
    type Whole = W::Port;

    fn whole(&self) -> W::Port {
        W::copied(&self.held)
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<W>)) {
        self.journal.iter().for_each(visit);
    }

    fn later(&self, visit: &mut dyn FnMut(&PutOff<W>)) {
        self.later.iter().for_each(visit);
    }
}

/// Under which identifier a command is carried out: one an actor sends (`execute`), or the answer
/// to the request at a place of the outbox (`answer`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Under {
    /// `execute` with this identifier.
    Command(CommandId),
    /// `answer` to the request at this place.
    Answer(u64),
}

impl Under {
    /// The identifier the store keeps the reply under.
    pub fn id(&self) -> CommandId {
        match *self {
            Under::Command(id) => id,
            Under::Answer(place) => CommandId::Answer(place),
        }
    }
}

/// A command another writer carries out between the opening of a unit of work and its write. Its
/// identifier may be the one the unit of work was opened for: then a reply is stored for it
/// between two attempts.
pub struct Between<S: Stored> {
    pub under: Under,
    pub actor: ActorOf<S::Working>,
    pub routed: ExternalOf<S::Working>,
    pub tries: Tries,
}

/// The outcome of `execute` or `answer`: a reply, or a failure that is no decision of the
/// bounded context.
pub type Outcome<S> = Result<ReplyOf<S>, Unavailable>;

/// A store that misbehaves on purpose, wrapping any store. It proves nothing and exists so that
/// a test reaches what `execute` does after a conflict and when others act in between, and it
/// counts the units of work it hands out and how each ends.
///
/// Armed with `conflicting(n)`, it fails the next `n` writes (`commit` or `reject`) with
/// `Unavailable::Conflict` and writes nothing. Armed with `between(..)`, at the next write it
/// first carries another command out on the wrapped store, as another writer would, and then fails
/// that write with a conflict, as a store that checks what the unit of work read would: the
/// repeat then sees a bounded context that changed, or a reply stored under its own identifier.
///
/// Each method, under today's contract:
///
/// | Method | What it does |
/// |---|---|
/// | `request`, `pending`, `replied`, `deliver` | passes the call to the wrapped store; never misbehaves |
/// | `open` | passes it on; counts an attempt, and a unit of work when it hands one out (`Opened::Working`), none when it answers `Replied` |
/// | `abandon` | passes it on; counts the unit of work ended |
/// | `commit`, `reject` | counts a write and the unit of work ended; when armed, gives the unit of work back to the wrapped store (`abandon`), so that its own unit ends too, then carries out the command armed to happen in between, if any, with no unit of work open, and fails with `Conflict`; otherwise passes the call on |
pub struct Misbehaving<S: Store> {
    pub store: S,
    conflicts: u8,
    between: Option<Between<S>>,
    interfered: Option<Outcome<S>>,
    writes: u32,
    attempts: u32,
    opened: u32,
    ended: u32,
}

impl<S: Store> Misbehaving<S>
where
    ContextOf<S>: Sound,
{
    /// The store, behaving well until it is armed.
    pub fn new(store: S) -> Self {
        Misbehaving {
            store,
            conflicts: 0,
            between: None,
            interfered: None,
            writes: 0,
            attempts: 0,
            opened: 0,
            ended: 0,
        }
    }

    /// Fails the next `times` writes with a conflict.
    pub fn conflicting(&mut self, times: u8) {
        self.conflicts = times;
    }

    /// Carries `between` out on the wrapped store at the next write, and fails that write.
    pub fn between(&mut self, between: Between<S>) {
        self.between = Some(between);
    }

    /// Disarms the store and forgets how many writes and attempts it counted; gives what the
    /// command carried out in between was answered, if it was carried out.
    pub fn calm(&mut self) -> Option<Outcome<S>> {
        self.conflicts = 0;
        self.between = None;
        self.writes = 0;
        self.attempts = 0;
        self.interfered.take()
    }

    /// How many writes were asked for since the store was last calmed.
    pub fn writes(&self) -> u32 {
        self.writes
    }

    /// How many times `open` was called since the store was last calmed: each begins an attempt.
    pub fn attempts(&self) -> u32 {
        self.attempts
    }

    /// How many units of work `open` handed out, ever.
    pub fn opened(&self) -> u32 {
        self.opened
    }

    /// How many units of work handed out did not end in `commit`, `reject` or `abandon`.
    pub fn left_open(&self) -> u32 {
        self.opened - self.ended
    }

    /// Whether this write fails: the unit of work back when it goes through, none when it fails.
    /// A write that fails first gives the unit of work back to the wrapped store (`abandon`), so
    /// that the command armed to happen in between is carried out with no unit of work open, as
    /// another writer's would be.
    fn fails(&mut self, working: S::Working) -> Option<S::Working> {
        self.writes += 1;
        self.ended += 1;
        if self.between.is_none() && self.conflicts == 0 {
            return Some(working);
        }
        self.store.abandon(working);
        if let Some(other) = self.between.take() {
            let outcome = match other.under {
                Under::Command(id) => execute(
                    &mut self.store,
                    id,
                    &other.actor,
                    &other.routed,
                    other.tries,
                ),
                Under::Answer(place) => answer(
                    &mut self.store,
                    place,
                    &other.actor,
                    &other.routed,
                    other.tries,
                ),
            };
            self.interfered = Some(outcome);
            return None;
        }
        self.conflicts -= 1;
        None
    }
}

impl<S: Store> Stored for Misbehaving<S>
where
    ContextOf<S>: Sound,
{
    type Working = S::Working;
}

impl<S: Store> Store for Misbehaving<S>
where
    ContextOf<S>: Sound,
{
    fn request(&mut self, place: u64) -> Option<&RequestOf<S::Working>> {
        self.store.request(place)
    }

    fn pending(&mut self) -> Option<(u64, &RequestOf<S::Working>)> {
        self.store.pending()
    }

    fn deliver(&mut self, place: u64) {
        self.store.deliver(place);
    }

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<S>> {
        self.store.replied(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<S::Working, ReceiptOf<S>> {
        self.attempts += 1;
        let opened = self.store.open(id);
        match opened {
            Opened::Working(_) => self.opened += 1,
            Opened::Replied(_) => {}
        }
        opened
    }

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        reply: &ReplyOf<S>,
    ) -> Result<(), Unavailable> {
        match self.fails(working) {
            Some(working) => self.store.reject(id, actor, routed, working, reply),
            None => Err(Unavailable::Conflict),
        }
    }

    fn abandon(&mut self, working: S::Working) {
        self.ended += 1;
        self.store.abandon(working);
    }

    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        work: Work<ContextOf<S>>,
        reply: &ReplyOf<S>,
    ) -> Result<(), Unavailable> {
        match self.fails(working) {
            Some(working) => self.store.commit(id, actor, routed, working, work, reply),
            None => Err(Unavailable::Conflict),
        }
    }
}

impl<S: Inspect> Inspect for Misbehaving<S>
where
    ContextOf<S>: Sound,
{
    type Whole = S::Whole;

    fn whole(&self) -> S::Whole {
        self.store.whole()
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<S::Working>)) {
        self.store.journal(visit);
    }

    fn later(&self, visit: &mut dyn FnMut(&PutOff<S::Working>)) {
        self.store.later(visit);
    }
}

/// The kind of write a planted fault drops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Write {
    /// The aggregates a command left: the commit keeps the aggregates as they were.
    Aggregate,
    /// The last thing that happened in a command.
    Event,
    /// The last request a command sent out.
    Request,
    /// The reply to a rejected command: the rejection is not recorded.
    Reply,
}

/// Whether the planted fault has fired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fault {
    Armed,
    Spent,
}

/// A store with a planted fault: it silently drops one write of one kind, the first time a
/// command gives one, and reports success. The conformance run must catch it; a run that does not
/// compares nothing.
///
/// Each method, under today's contract:
///
/// | Method | What it does |
/// |---|---|
/// | `request`, `pending`, `replied`, `deliver`, `open`, `abandon` | passes the call to the wrapped store |
/// | `reject` | for `Write::Reply`, the first time: gives the unit of work back to the wrapped store (`abandon`) and answers `Ok` with nothing recorded; otherwise passes the call on |
/// | `commit` | for `Write::Aggregate`, the first command in which something happened: gives the unit of work back (`abandon`), opens a fresh one on the wrapped store and commits that, so the aggregates stay as they were; for `Write::Event` and `Write::Request`, drops the last one of the command; otherwise passes the call on |
pub struct Dropping<S: Store> {
    pub store: S,
    write: Write,
    fault: Fault,
}

impl<S: Store> Dropping<S> {
    pub fn new(store: S, write: Write) -> Self {
        Dropping {
            store,
            write,
            fault: Fault::Armed,
        }
    }
}

impl<S: Store> Stored for Dropping<S> {
    type Working = S::Working;
}

impl<S: Store> Store for Dropping<S> {
    fn request(&mut self, place: u64) -> Option<&RequestOf<S::Working>> {
        self.store.request(place)
    }

    fn pending(&mut self) -> Option<(u64, &RequestOf<S::Working>)> {
        self.store.pending()
    }

    fn deliver(&mut self, place: u64) {
        self.store.deliver(place);
    }

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<S>> {
        self.store.replied(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<S::Working, ReceiptOf<S>> {
        self.store.open(id)
    }

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        reply: &ReplyOf<S>,
    ) -> Result<(), Unavailable> {
        match (self.write, self.fault) {
            (Write::Reply, Fault::Armed) => {
                self.fault = Fault::Spent;
                self.store.abandon(working);
                Ok(())
            }
            (Write::Reply, Fault::Spent)
            | (Write::Aggregate | Write::Event | Write::Request, Fault::Armed | Fault::Spent) => {
                self.store.reject(id, actor, routed, working, reply)
            }
        }
    }

    fn abandon(&mut self, working: S::Working) {
        self.store.abandon(working);
    }

    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        work: Work<ContextOf<S>>,
        reply: &ReplyOf<S>,
    ) -> Result<(), Unavailable> {
        let mut work = work;
        let mut working = working;
        match (self.write, self.fault) {
            (Write::Aggregate, Fault::Armed) if !work.happened.is_empty() => {
                self.fault = Fault::Spent;
                self.store.abandon(working);
                working = match self.store.open(id) {
                    Opened::Working(fresh) => fresh,
                    Opened::Replied(_) => {
                        panic!("the identifier has a reply although `open` just handed out work")
                    }
                };
            }
            (Write::Event, Fault::Armed) if !work.happened.is_empty() => {
                self.fault = Fault::Spent;
                work.happened.pop();
            }
            (Write::Request, Fault::Armed) if !work.outbox.is_empty() => {
                self.fault = Fault::Spent;
                work.outbox.pop();
            }
            (Write::Aggregate | Write::Event | Write::Request | Write::Reply, Fault::Armed)
            | (Write::Aggregate | Write::Event | Write::Request | Write::Reply, Fault::Spent) => {}
        }
        self.store.commit(id, actor, routed, working, work, reply)
    }
}

impl<S: Inspect> Inspect for Dropping<S> {
    type Whole = S::Whole;

    fn whole(&self) -> S::Whole {
        self.store.whole()
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<S::Working>)) {
        self.store.journal(visit);
    }

    fn later(&self, visit: &mut dyn FnMut(&PutOff<S::Working>)) {
        self.store.later(visit);
    }
}

/// Carries a command an actor sent out: the frame's `execute`.
pub fn send<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S>
where
    ContextOf<S>: Sound,
{
    execute(store, id, actor, routed, tries)
}

/// Carries out the answer to the request at `place`: the frame's `answer`.
pub fn answer_at<S: Store>(
    store: &mut S,
    place: u64,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S>
where
    ContextOf<S>: Sound,
{
    answer(store, place, actor, routed, tries)
}

/// Whether the command answers the request at `place` (`BoundedContext::answers`, through
/// `Working::answering`); `None` where no request stands there. Read through `request`.
pub fn answers_at<S: Store>(
    store: &mut S,
    place: u64,
    routed: &ExternalOf<S::Working>,
) -> Option<bool> {
    store
        .request(place)
        .map(|request| S::Working::answering(request, routed))
}

/// Carries a command out under `under`: `execute` or `answer`.
pub fn carry_out<S: Store>(
    store: &mut S,
    under: Under,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S>
where
    ContextOf<S>: Sound,
{
    match under {
        Under::Command(id) => send(store, id, actor, routed, tries),
        Under::Answer(place) => answer_at(store, place, actor, routed, tries),
    }
}

/// What the store kept of a command it replied to: its actor, its command and the reply.
pub fn replied<S: Store>(store: &mut S, id: CommandId) -> Option<ReceiptOf<S>> {
    store.replied(id)
}

/// The reply a store kept for a command, without its actor and command.
pub fn reply<S: Store>(store: &mut S, id: CommandId) -> Option<ReplyOf<S>> {
    store.replied(id).map(|receipt| receipt.reply)
}

/// Every request in the outbox, in order, written with `Debug`, read through `request`.
pub fn outbox<S: Store>(store: &mut S) -> Vec<String>
where
    RequestOf<S::Working>: Debug,
{
    let mut listed = Vec::new();
    let mut place = 0_u64;
    while let Some(request) = store.request(place) {
        listed.push(format!("{request:?}"));
        place += 1;
    }
    listed
}

/// How many requests the outbox holds, read through `request`.
pub fn sent<S: Store>(store: &mut S) -> u64 {
    let mut place = 0_u64;
    while store.request(place).is_some() {
        place += 1;
    }
    place
}

/// The first request not delivered, with its place, written with `Debug`.
pub fn pending<S: Store>(store: &mut S) -> Option<(u64, String)>
where
    RequestOf<S::Working>: Debug,
{
    store
        .pending()
        .map(|(place, request)| (place, format!("{request:?}")))
}

/// Delivers the first request not delivered: gives its place and what `answers` makes of it.
pub fn deliver_next<S: Store, A>(
    store: &mut S,
    answers: impl FnOnce(&RequestOf<S::Working>) -> A,
) -> Option<(u64, A)> {
    let (place, made) = match store.pending() {
        Some((place, request)) => (place, answers(request)),
        None => return None,
    };
    store.deliver(place);
    Some((place, made))
}

/// Marks the request at `place` delivered, whatever `place` is: a place at or past the end of the
/// outbox changes nothing.
pub fn deliver<S: Store>(store: &mut S, place: u64) {
    store.deliver(place);
}
