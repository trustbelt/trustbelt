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
//! - `OnDemand`: the store, generic over the context and its rows: everything of a store
//!   (`trustbelt_application::store::Store`) beside the aggregates (the journal, the outbox with
//!   what was delivered, the replies), and the rows behind the port;
//! - `shop`: the rows of the shop, and its port;
//! - `hire`: the rows of the tool hire, its port with the index of cards, and the model of the
//!   tool hire for the conformance run.
//!
//! The store has one writer and a unit of work at a time, as `memory::Memory` has; its commit
//! puts each aggregate the command wrote through the port (`Over::written`), then the rest, and
//! cannot fail half-way. It gives its own places to the outbox, as a database would give keys
//! (from 1000, seven apart), and gives the latest entry not delivered as the one to deliver next,
//! where `Memory` gives the first. The conformance run holds it to `Memory` (`tests/`).

pub mod hire;
pub mod shop;

use std::collections::BTreeMap;
use trustbelt_application::store::{
    CommandId, Conflict, ContextOf, DecidedOf, Opened, Outgoing, OutgoingOf, Place, Receipt,
    ReceiptOf, Sent, Store, Values,
};
use trustbelt_conformance::port::{Entries, Inspect};
use trustbelt_domain::work::{ActorOf, DomainEventOf, ExternalOf, Over, Whole, Work};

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

/// The place the store gives its first entry, and how far apart it gives the next.
const FIRST: u64 = 1000;
const APART: u64 = 7;

/// A store that loads on demand: a unit of work reads each aggregate through the port when it
/// first needs it, and the store's commit puts each aggregate the unit of work wrote through the
/// port.
pub struct OnDemand<W: Over + Values>
where
    W::Port: Rows,
{
    /// The rows behind the port, which every unit of work reads.
    pub rows: W::Port,
    journal: Vec<DomainEventOf<W>>,
    outbox: BTreeMap<Place, (OutgoingOf<W>, Sent)>,
    next: u64,
    replies: Vec<(CommandId, ReceiptOf<W>)>,
}

impl<W: Over + Values> OnDemand<W>
where
    W::Port: Rows,
{
    /// A store over these rows, with nothing else held.
    pub fn new(rows: W::Port) -> Self {
        OnDemand {
            rows,
            journal: Vec::new(),
            outbox: BTreeMap::new(),
            next: FIRST,
            replies: Vec::new(),
        }
    }

    fn kept(&self, id: CommandId) -> Option<ReceiptOf<W>> {
        self.replies
            .iter()
            .find(|(kept, _)| *kept == id)
            .map(|(_, receipt)| *receipt)
    }

    /// Writes an entry at a place of its own, never given before.
    fn put(&mut self, outgoing: OutgoingOf<W>) {
        let place = Place(self.next);
        self.next += APART;
        self.outbox.insert(place, (outgoing, Sent::Waiting));
    }
}

impl<W: Over + Values + Whole> Store for OnDemand<W>
where
    W::Port: Rows,
{
    type Working = W;

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<W>> {
        self.kept(id)
    }

    fn open(&mut self, id: CommandId) -> Opened<W, ReceiptOf<W>> {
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
        decided: &DecidedOf<W>,
    ) -> Result<(), Conflict> {
        if self.kept(id).is_some() {
            return Err(Conflict);
        }
        self.replies.push((
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                decided: *decided,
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
        work: Work<ContextOf<W>>,
        decided: &DecidedOf<W>,
    ) -> Result<(), Conflict> {
        if self.kept(id).is_some() {
            return Err(Conflict);
        }
        // The one atomic write: each aggregate the command wrote, through the port, then what
        // happened, the requests, the commands put off and the reply. A database would do it in
        // one transaction; here nothing after this point fails.
        let _rows = working.written();
        self.journal.extend(work.happened);
        for request in work.outbox {
            self.put(Outgoing::Request(request));
        }
        for (command, why) in work.later {
            self.put(Outgoing::Later(command, why));
        }
        self.replies.push((
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                decided: *decided,
            },
        ));
        Ok(())
    }

    fn entry(&mut self, place: Place) -> Option<OutgoingOf<W>> {
        self.outbox.get(&place).map(|(outgoing, _)| *outgoing)
    }

    fn undelivered(&mut self) -> Option<Place> {
        self.outbox
            .iter()
            .rev()
            .find(|(_, (_, sent))| *sent == Sent::Waiting)
            .map(|(place, _)| *place)
    }

    fn deliver(&mut self, place: Place) {
        if let Some((_, sent)) = self.outbox.get_mut(&place) {
            *sent = Sent::Delivered;
        }
    }
}

impl<W: Over + Values + Whole> Inspect for OnDemand<W>
where
    W::Port: Rows,
{
    type Whole = <W::Port as Rows>::Whole;

    fn whole(&self) -> Self::Whole {
        self.rows.whole()
    }

    fn journal(&self, visit: &mut dyn FnMut(&DomainEventOf<W>)) {
        self.journal.iter().for_each(visit);
    }

    fn outbox(&self, visit: &mut Entries<W>) {
        for (place, (outgoing, sent)) in &self.outbox {
            visit(*place, outgoing, *sent);
        }
    }
}
