//! The reference store: everything in memory, with one writer.
//!
//! It holds the whole bounded context in the port `bounded_context!` writes for holding it in
//! memory (`ShopInMemory`), which answers each named method of the context's port by reading every
//! aggregate it holds, proved against the port's conditions in the domain crate: that is what makes
//! it the reference a store that reads its own way is compared with. The store around it is plain
//! Rust. Use it in tests and simulations, and as the model a real store is compared with.

use crate::store::{
    CommandId, Conflict, ContextOf, DecidedOf, Opened, Outgoing, OutgoingOf, Place, Receipt,
    ReceiptOf, Sent, Store, Values,
};
use std::collections::BTreeMap;
use trustbelt_domain::work::{ActorOf, DomainEventOf, ExternalOf, Held, Whole, Work};

/// An entry of the outbox, and whether it was delivered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry<Outgoing> {
    pub outgoing: Outgoing,
    pub sent: Sent,
}

/// A store that holds everything in memory, and has one writer: a write fails only when the
/// command already has a reply. Its places are the positions of its entries, each given once.
pub struct Memory<W: Whole + Held> {
    /// The bounded context, whole, in the port of the context that holds it in memory.
    pub held: W::Port,
    /// Everything that happened, in order.
    pub journal: Vec<DomainEventOf<W>>,
    /// The outbox: the entry at each place, the place its position.
    pub outbox: Vec<Entry<OutgoingOf<W>>>,
    /// What was kept of each command replied to.
    pub replies: BTreeMap<CommandId, ReceiptOf<W>>,
}

impl<W: Whole + Held> Memory<W> {
    /// A store that holds the bounded context before anything happened.
    pub fn new() -> Self {
        Memory {
            held: W::initial(),
            journal: Vec::new(),
            outbox: Vec::new(),
            replies: BTreeMap::new(),
        }
    }

    /// The entry at a place.
    pub fn at(&self, place: Place) -> Option<&Entry<OutgoingOf<W>>> {
        usize::try_from(place.0)
            .ok()
            .and_then(|index| self.outbox.get(index))
    }

    /// Whether the entry at a place was delivered; `false` where there is none.
    pub fn delivered(&self, place: Place) -> bool {
        self.at(place)
            .is_some_and(|entry| entry.sent == Sent::Delivered)
    }

    /// The place of the entry written at a position: the position itself.
    fn place(index: usize) -> Place {
        Place(u64::try_from(index).expect("an outbox in memory holds fewer than 2^64 entries"))
    }
}

impl<W: Whole + Held + Values> Store for Memory<W> {
    type Working = W;

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<W>> {
        self.replies.get(&id).copied()
    }

    fn open(&mut self, id: CommandId) -> Opened<W, ReceiptOf<W>> {
        match self.replies.get(&id) {
            Some(kept) => Opened::Replied(*kept),
            None => Opened::Working(W::over(W::copied(&self.held))),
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
        // One writer: nothing came between the attempt's `open` and this write.
        if self.replies.contains_key(&id) {
            return Err(Conflict);
        }
        self.replies.insert(
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                decided: *decided,
            },
        );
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
        if self.replies.contains_key(&id) {
            return Err(Conflict);
        }
        self.held = working.written();
        self.journal.extend(work.happened);
        let waiting = |outgoing| Entry {
            outgoing,
            sent: Sent::Waiting,
        };
        self.outbox
            .extend(work.outbox.into_iter().map(Outgoing::Request).map(waiting));
        self.outbox.extend(
            work.later
                .into_iter()
                .map(|(command, why)| Outgoing::Later(command, why))
                .map(waiting),
        );
        self.replies.insert(
            id,
            Receipt {
                actor: *actor,
                routed: *routed,
                decided: *decided,
            },
        );
        Ok(())
    }

    fn entry(&mut self, place: Place) -> Option<OutgoingOf<W>> {
        self.at(place).map(|entry| entry.outgoing)
    }

    fn undelivered(&mut self) -> Option<Place> {
        self.outbox
            .iter()
            .position(|entry| entry.sent == Sent::Waiting)
            .map(Self::place)
    }

    fn deliver(&mut self, place: Place) {
        if let Some(entry) = usize::try_from(place.0)
            .ok()
            .and_then(|index| self.outbox.get_mut(index))
        {
            entry.sent = Sent::Delivered;
        }
    }
}
