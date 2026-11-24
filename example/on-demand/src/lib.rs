//! A store that loads each aggregate on demand, written as the author of an adapter writes one:
//! plain Rust, not proved, with no database. It shows the path a real store takes.
//!
//! The rows of each table live in a map of their own, and a unit of work reaches them only
//! through the named methods of its context's port (`ShopPort`, `HirePort`), which `bounded_context!`
//! writes and this crate implements, one body for each: a read by key, a write, and each question
//! a fact asks of a whole table, answered the best way the store has (the tool hire's cards are
//! answered from an index, a map from the card to the member, with no member read). Every call is
//! counted, so that a test can say what a command asked the store for.
//!
//! - `OnDemand`: the store, generic over the context and its rows: everything of the contract
//!   (`trustbelt_domain::store::Store`) beside the aggregates (the journal, the outbox, the
//!   commands put off, the replies, what was delivered), and the rows behind the port;
//! - `shop`: the rows of the shop, and its port;
//! - `hire`: the rows of the tool hire, its port with the index of cards, and the model of the
//!   tool hire for the conformance run.
//!
//! The store has one writer and a unit of work at a time, as `memory::Memory` has; its commit
//! puts each aggregate the command wrote through the port (`Over::written`), then the rest, and
//! cannot fail half-way. The conformance run holds it to `Memory` (`tests/`).

pub mod hire;
pub mod shop;

use trustbelt_conformance::port::{Inspect, PutOff};
use trustbelt_domain::context::BoundedContext;
use trustbelt_domain::store::{
    CommandId, Opened, Receipt, ReceiptOf, ReplyOf, Store, Stored, Unavailable,
};
use trustbelt_domain::work::{ActorOf, DomainEventOf, ExternalOf, Over, RequestOf, Work};

/// The rows of a context's tables behind its port: the store's own, shared by every unit of work
/// it opens, one at a time. What a database would be.
pub trait Rows: Clone {
    /// The port that holds the context in memory, which the conformance run compares
    /// (`ShopInMemory`).
    type Whole;

    /// Every aggregate held, put into the port that holds the context in memory: for the
    /// conformance run alone, never for a unit of work.
    fn whole(&self) -> Self::Whole;
}

/// A store that loads on demand: a unit of work reads each aggregate through the port when it
/// first needs it, and the store's commit puts each aggregate the unit of work wrote through the
/// port.
pub struct OnDemand<W: Over>
where
    W::Port: Rows,
{
    /// The rows behind the port, which every unit of work reads.
    pub rows: W::Port,
    journal: Vec<DomainEventOf<W>>,
    outbox: Vec<RequestOf<W>>,
    later: Vec<PutOff<W>>,
    replies: Vec<(CommandId, ReceiptOf<Self>)>,
    delivered: Vec<bool>,
}

impl<W: Over> OnDemand<W>
where
    W::Port: Rows,
{
    /// A store over these rows, with nothing else held.
    pub fn new(rows: W::Port) -> Self {
        OnDemand {
            rows,
            journal: Vec::new(),
            outbox: Vec::new(),
            later: Vec::new(),
            replies: Vec::new(),
            delivered: Vec::new(),
        }
    }

    fn kept(&self, id: CommandId) -> Option<ReceiptOf<Self>>
    where
        ReceiptOf<Self>: Copy,
    {
        self.replies
            .iter()
            .find(|(kept, _)| *kept == id)
            .map(|(_, receipt)| *receipt)
    }
}

impl<W: Over> Stored for OnDemand<W>
where
    W::Port: Rows,
{
    type Working = W;
}

impl<W: Over> Store for OnDemand<W>
where
    W::Port: Rows,
    <W::Context as BoundedContext>::Rejection: Copy,
    <W::Context as BoundedContext>::Waiting: Copy,
    ActorOf<W>: Copy,
{
    fn request(&mut self, place: u64) -> Option<&RequestOf<W>> {
        self.outbox.get(usize::try_from(place).ok()?)
    }

    fn pending(&mut self) -> Option<(u64, &RequestOf<W>)> {
        let place = (0..self.outbox.len()).find(|place| !self.delivered[*place])?;
        Some((place as u64, &self.outbox[place]))
    }

    fn deliver(&mut self, place: u64) {
        if let Some(marked) = usize::try_from(place)
            .ok()
            .and_then(|place| self.delivered.get_mut(place))
        {
            *marked = true;
        }
    }

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<Self>> {
        self.kept(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<W, ReceiptOf<Self>> {
        match self.kept(id) {
            Some(kept) => Opened::Replied(kept),
            // The unit of work reads the rows through the port as it needs them: nothing is
            // loaded here.
            None => Opened::Working(W::over(self.rows.clone())),
        }
    }

    fn abandon(&mut self, _working: W) {}

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<W>,
        routed: &ExternalOf<W>,
        _working: W,
        reply: &ReplyOf<Self>,
    ) -> Result<(), Unavailable> {
        if self.kept(id).is_some() {
            return Err(Unavailable::Conflict);
        }
        self.replies.push((
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                reply: *reply,
            },
        ));
        Ok(())
    }

    fn commit(
        &mut self,
        id: CommandId,
        actor: &ActorOf<W>,
        routed: &ExternalOf<W>,
        working: W,
        work: Work<W::Context>,
        reply: &ReplyOf<Self>,
    ) -> Result<(), Unavailable> {
        if self.kept(id).is_some() {
            return Err(Unavailable::Conflict);
        }
        // The one atomic write: each aggregate the command wrote, through the port, then what
        // happened, the requests, the commands put off and the reply. A database would do it in
        // one transaction; here nothing after this point fails.
        let _rows = working.written();
        let mut work = work;
        self.journal.append(&mut work.happened);
        self.delivered.extend(work.outbox.iter().map(|_| false));
        self.outbox.append(&mut work.outbox);
        self.later.append(&mut work.later);
        self.replies.push((
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                reply: *reply,
            },
        ));
        Ok(())
    }
}

impl<W: Over> Inspect for OnDemand<W>
where
    W::Port: Rows,
    <W::Context as BoundedContext>::Rejection: Copy,
    <W::Context as BoundedContext>::Waiting: Copy,
    ActorOf<W>: Copy,
{
    type Whole = <W::Port as Rows>::Whole;

    fn whole(&self) -> Self::Whole {
        self.rows.whole()
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<W>)) {
        self.journal.iter().for_each(visit);
    }

    fn later(&self, visit: &mut dyn FnMut(&PutOff<W>)) {
        self.later.iter().for_each(visit);
    }
}
