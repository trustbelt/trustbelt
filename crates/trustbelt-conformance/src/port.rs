//! Everything in this crate that touches `trustbelt-application`'s `Store`, `execute` and
//! `answer`: what a program reads of a store, the store that misbehaves on purpose, the store with
//! a planted fault, and the calls the run makes. When the store's shape changes, this is the
//! module to change.

use core::fmt::Debug;
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{
    CommandId, Conflict, ContextOf, DecidedOf, Opened, Outcome as Outcomes, OutgoingOf, Place,
    ReceiptOf, Sent, Store, Tries, Values, answer, execute,
};
use trustbelt_domain::work::{ActorOf, DomainEventOf, ExternalOf, Held, Whole, Work, Working};

/// What is handed each entry of an outbox: its place, the entry, and whether it was delivered.
pub type Entries<'a, W> = dyn FnMut(Place, &OutgoingOf<W>, Sent) + 'a;

/// What a program can read of a store beyond the methods of `Store`: every aggregate it holds,
/// everything that happened, in order, and every entry of the outbox with its place and whether it
/// was delivered.
///
/// The port of a context reads one aggregate at a time, as a command needs it: a store implements
/// this trait so that the conformance run, and nothing else, can compare them. Each item is handed
/// to `visit` in turn, so a store that reads its rows from a database need not keep them.
pub trait Inspect: Store {
    /// The port that holds the whole bounded context in memory, which `bounded_context!` writes
    /// (`ShopInMemory`): what the run compares of the aggregates of every store alike.
    type Whole;

    /// Every aggregate the store holds, put into the port that holds the context in memory: for
    /// the conformance run alone.
    fn whole(&self) -> Self::Whole;

    /// Everything that happened, in order.
    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<Self::Working>));

    /// Every entry of the outbox, with its place and whether it was delivered, in any order.
    fn outbox(&self, visit: &mut Entries<Self::Working>);
}

impl<W: Whole + Held + Values> Inspect for Memory<W> {
    type Whole = W::Port;

    fn whole(&self) -> W::Port {
        W::copied(&self.held)
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<W>)) {
        self.journal.iter().for_each(visit);
    }

    fn outbox(&self, visit: &mut Entries<W>) {
        for (index, entry) in self.outbox.iter().enumerate() {
            let place = Place(u64::try_from(index).expect("fewer than 2^64 entries"));
            visit(place, &entry.outgoing, entry.sent);
        }
    }
}

/// Under which identifier a command is carried out: one an actor sends (`execute`), or the answer
/// to the request at a place of the outbox (`answer`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Under {
    /// `execute` with this identifier.
    Command(CommandId),
    /// `answer` to the request at this place.
    Answer(Place),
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
pub struct Between<S: Store> {
    pub under: Under,
    pub actor: ActorOf<S::Working>,
    pub routed: ExternalOf<S::Working>,
    pub tries: Tries,
}

/// The outcome of `execute` or `answer`: a reply, or a failure that is no decision of the
/// bounded context.
pub type Outcome<S> = Outcomes<<S as Store>::Working>;

/// A store that misbehaves on purpose, wrapping any store. It exists so that a test reaches what
/// `execute` does after a conflict and when others act in between, and it counts the units of
/// work it hands out and how each ends.
///
/// Armed with `conflicting(n)`, it fails the next `n` writes (`commit` or `reject`) with a
/// conflict and writes nothing. Armed with `between(..)`, at the next write it first carries
/// another command out on the wrapped store, as another writer would, and then fails that write
/// with a conflict, as a store that checks what the unit of work read would: the repeat then sees
/// a bounded context that changed, or a reply stored under its own identifier.
///
/// | Method | What it does |
/// |---|---|
/// | `entry`, `undelivered`, `replied`, `deliver` | passes the call to the wrapped store; never misbehaves |
/// | `open` | passes it on; counts an attempt, and a unit of work when it hands one out (`Opened::Working`), none when it answers `Replied` |
/// | `abandon` | passes it on; counts the unit of work ended |
/// | `commit`, `reject` | counts a write and the unit of work ended; when armed, gives the unit of work back to the wrapped store (`abandon`), then carries out the command armed to happen in between, if any, with no unit of work open, and fails with `Conflict`; otherwise passes the call on |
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

impl<S: Store> Misbehaving<S> {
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
    fn fails(&mut self, working: S::Working) -> Option<S::Working> {
        self.writes += 1;
        self.ended += 1;
        if self.between.is_none() && self.conflicts == 0 {
            return Some(working);
        }
        self.store.abandon(working);
        if let Some(other) = self.between.take() {
            let outcome = carry_out(
                &mut self.store,
                other.under,
                &other.actor,
                &other.routed,
                other.tries,
            );
            self.interfered = Some(outcome);
            return None;
        }
        self.conflicts -= 1;
        None
    }
}

impl<S: Store> Store for Misbehaving<S> {
    type Working = S::Working;

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<S::Working>> {
        self.store.replied(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<S::Working, ReceiptOf<S::Working>> {
        self.attempts += 1;
        let opened = self.store.open(id);
        match opened {
            Opened::Working(_) => self.opened += 1,
            Opened::Replied(_) => {}
        }
        opened
    }

    fn abandon(&mut self, working: S::Working) {
        self.ended += 1;
        self.store.abandon(working);
    }

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        decided: &DecidedOf<S::Working>,
    ) -> Result<(), Conflict> {
        match self.fails(working) {
            Some(working) => self.store.reject(id, actor, routed, working, decided),
            None => Err(Conflict),
        }
    }

    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        work: Work<ContextOf<S::Working>>,
        decided: &DecidedOf<S::Working>,
    ) -> Result<(), Conflict> {
        match self.fails(working) {
            Some(working) => self.store.commit(id, actor, routed, working, work, decided),
            None => Err(Conflict),
        }
    }

    fn entry(&mut self, place: Place) -> Option<OutgoingOf<S::Working>> {
        self.store.entry(place)
    }

    fn undelivered(&mut self) -> Option<Place> {
        self.store.undelivered()
    }

    fn deliver(&mut self, place: Place) {
        self.store.deliver(place);
    }
}

impl<S: Inspect> Inspect for Misbehaving<S> {
    type Whole = S::Whole;

    fn whole(&self) -> S::Whole {
        self.store.whole()
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<S::Working>)) {
        self.store.journal(visit);
    }

    fn outbox(&self, visit: &mut Entries<S::Working>) {
        self.store.outbox(visit);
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
/// | Method | What it does |
/// |---|---|
/// | `entry`, `undelivered`, `replied`, `deliver`, `open`, `abandon` | passes the call to the wrapped store |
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

impl<S: Store> Store for Dropping<S> {
    type Working = S::Working;

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<S::Working>> {
        self.store.replied(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<S::Working, ReceiptOf<S::Working>> {
        self.store.open(id)
    }

    fn abandon(&mut self, working: S::Working) {
        self.store.abandon(working);
    }

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        decided: &DecidedOf<S::Working>,
    ) -> Result<(), Conflict> {
        match (self.write, self.fault) {
            (Write::Reply, Fault::Armed) => {
                self.fault = Fault::Spent;
                self.store.abandon(working);
                Ok(())
            }
            (Write::Reply, Fault::Spent)
            | (Write::Aggregate | Write::Event | Write::Request, Fault::Armed | Fault::Spent) => {
                self.store.reject(id, actor, routed, working, decided)
            }
        }
    }

    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<S::Working>,
        routed: &ExternalOf<S::Working>,
        working: S::Working,
        work: Work<ContextOf<S::Working>>,
        decided: &DecidedOf<S::Working>,
    ) -> Result<(), Conflict> {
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
        self.store.commit(id, actor, routed, working, work, decided)
    }

    fn entry(&mut self, place: Place) -> Option<OutgoingOf<S::Working>> {
        self.store.entry(place)
    }

    fn undelivered(&mut self) -> Option<Place> {
        self.store.undelivered()
    }

    fn deliver(&mut self, place: Place) {
        self.store.deliver(place);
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

    fn outbox(&self, visit: &mut Entries<S::Working>) {
        self.store.outbox(visit);
    }
}

/// Carries a command an actor sent out: `execute`.
pub fn send<S: Store>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S> {
    execute(store, id, actor, routed, tries)
}

/// Carries out the answer to the request at `place`: `answer`.
pub fn answer_at<S: Store>(
    store: &mut S,
    place: Place,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S> {
    answer(store, place, actor, routed, tries)
}

/// Whether the command answers the request at `place` (`Working::answering`); `None` where no
/// request stands there. Read through `entry`.
pub fn answers_at<S: Store>(
    store: &mut S,
    place: Place,
    routed: &ExternalOf<S::Working>,
) -> Option<bool> {
    match store.entry(place) {
        Some(trustbelt_application::store::Outgoing::Request(request)) => {
            Some(S::Working::answering(&request, routed))
        }
        Some(trustbelt_application::store::Outgoing::Later(..)) | None => None,
    }
}

/// Carries a command out under `under`: `execute` or `answer`.
pub fn carry_out<S: Store>(
    store: &mut S,
    under: Under,
    actor: &ActorOf<S::Working>,
    routed: &ExternalOf<S::Working>,
    tries: Tries,
) -> Outcome<S> {
    match under {
        Under::Command(id) => send(store, id, actor, routed, tries),
        Under::Answer(place) => answer_at(store, place, actor, routed, tries),
    }
}

/// What the store kept of a command it replied to: its actor, its command and the reply.
pub fn replied<S: Store>(store: &mut S, id: CommandId) -> Option<ReceiptOf<S::Working>> {
    store.replied(id)
}

/// What a store kept of what the domain decided of a command, without its actor and command.
pub fn decided<S: Store>(store: &mut S, id: CommandId) -> Option<DecidedOf<S::Working>> {
    store.replied(id).map(|receipt| receipt.decided)
}

/// Every entry of the outbox, with its place and whether it was delivered, its entry written with
/// `Debug`, sorted by place.
pub fn outbox<S: Inspect>(store: &S) -> Vec<(Place, String, Sent)>
where
    OutgoingOf<S::Working>: Debug,
{
    let mut listed = Vec::new();
    store.outbox(&mut |place, outgoing, sent| listed.push((place, format!("{outgoing:?}"), sent)));
    listed.sort_by_key(|(place, _, _)| *place);
    listed
}

/// How many entries the outbox holds.
pub fn sent<S: Inspect>(store: &S) -> usize {
    let mut count = 0;
    store.outbox(&mut |_, _, _| count += 1);
    count
}

/// A place the store gave no entry: past the greatest it gave, by `past` more.
pub fn beyond<S: Inspect>(store: &S, past: u8) -> Place {
    let mut greatest = None;
    store.outbox(&mut |place, _, _| greatest = greatest.max(Some(place.0)));
    Place(greatest.map_or(0, |greatest| greatest + 1) + u64::from(past))
}

/// The entries not delivered, written with `Debug`, sorted.
pub fn undelivered<S: Inspect>(store: &S) -> Vec<String>
where
    OutgoingOf<S::Working>: Debug,
{
    let mut listed: Vec<String> = outbox(store)
        .into_iter()
        .filter(|(_, _, sent)| *sent == Sent::Waiting)
        .map(|(_, written, _)| written)
        .collect();
    listed.sort();
    listed
}

/// Marks the entry at `place` delivered, whatever `place` is: a place the store gave no entry
/// changes nothing.
pub fn deliver<S: Store>(store: &mut S, place: Place) {
    store.deliver(place);
}
