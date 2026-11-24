//! The reference store: everything in memory, proved to keep the store's contract.
//!
//! It holds the whole bounded context in the port `bounded_context!` writes for holding it in
//! memory, which answers each named method of the context's port by reading every aggregate it
//! holds: that is what makes it the reference a store that reads its own way is compared with.
//!
//! It has one writer and says so (`Stored::alone` is `true`), so it is
//! held to what a store that is alone promises: every read changes nothing, `commit` and `reject`
//! succeed exactly when the command has no reply yet, and `execute` over it never answers
//! `Conflict`. Use it in tests and simulations, and as the model a real store is compared with.

use crate::context::BoundedContext;
use crate::policy::Deferral;
use crate::store::{CommandId, Opened, Receipt, ReceiptOf, ReplyOf, Store, Stored, Unavailable};
use crate::table::Table;
use crate::work::{ActorOf, DomainEventOf, ExternalOf, Over, RequestOf, Work, Working};
use vstd::prelude::*;

verus! {

/// What a store over a working set keeps of each command it replied to.
pub type ReceiptTo<W> = Receipt<
    ActorOf<W>,
    ExternalOf<W>,
    <<W as Working>::Context as BoundedContext>::Rejection,
    <<W as Working>::Context as BoundedContext>::Waiting,
>;

/// A working set over the port that holds its whole bounded context in memory: the reference
/// store's. `bounded_context!` writes that port beside the context's port (`ShopInMemory`, which
/// answers each named method from the whole context it holds, each proved against its `ensures`)
/// and `Whole` for the working set over it.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a working set over the port that holds its context in memory",
    note = "`bounded_context!` writes `<Context>InMemory`, the port that holds the whole context in memory, and `Whole` for `<Context>Working<<Context>InMemory>` (the shop's `ShopWorking<ShopInMemory>`); give `Memory` that type"
)]
pub trait Whole: Over {
    /// A port that holds the bounded context before anything happened.
    fn initial() -> (port: Self::Port)
        ensures
            Self::shows(&port) == <Self::Context as BoundedContext>::initial(),
    ;

    /// A copy of the context a port holds: what the store hands a unit of work, so that it keeps
    /// its own until the unit of work is committed.
    fn copied(port: &Self::Port) -> (copy: Self::Port)
        ensures
            Self::shows(&copy) == Self::shows(port),
    ;
}

/// A store that holds everything in memory.
pub struct Memory<W: Whole> {
    /// The bounded context, whole, in the port of the context that holds it in memory.
    pub held: W::Port,
    pub journal: Vec<DomainEventOf<W>>,
    pub outbox: Vec<RequestOf<W>>,
    pub later: Vec<(ExternalOf<W>, Deferral)>,
    pub replies: Table<CommandId, ReceiptTo<W>>,
    /// Whether the request at each place of the outbox was delivered. A place beyond the end of
    /// `sent`, or of the outbox, was not.
    pub sent: Vec<Sent>,
    /// How many writes were made through this store (`Stored::writes`).
    pub writes: Ghost<nat>,
    /// Whether a unit of work handed out by `open` is not ended yet (`Stored::busy`).
    pub busy: Ghost<bool>,
}

/// Whether a request was delivered.
#[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
pub enum Sent {
    Waiting,
    Delivered,
}

impl<W: Whole> Memory<W> {
    /// A store that holds the bounded context before anything happened. A store that starts here
    /// and changes only through `execute` holds a sound context, which is what `execute` requires.
    pub fn new() -> (store: Self)
        ensures
            W::shows(&store.held) == <W::Context as BoundedContext>::initial(),
            store.journal@.len() == 0,
            store.outbox@.len() == 0,
            store.later@.len() == 0,
            store.replies@ == Map::<CommandId, ReceiptTo<W>>::empty(),
            !store.busy@,
    {
        Memory {
            held: W::initial(),
            journal: Vec::new(),
            outbox: Vec::new(),
            later: Vec::new(),
            replies: Table::new(),
            sent: Vec::new(),
            writes: Ghost(0),
            busy: Ghost(false),
        }
    }
}

/// Whether the request at a place was marked delivered.
pub open spec fn marked(sent: Seq<Sent>, place: int) -> bool {
    0 <= place < sent.len() && sent[place] is Delivered
}

impl<W: Whole> Stored for Memory<W> where
    <W::Context as BoundedContext>::Rejection: Copy,
    <W::Context as BoundedContext>::Waiting: Copy,
    ActorOf<W>: Copy,
 {
    type Working = W;

    open spec fn context(&self) -> W::Context {
        W::shows(&self.held)
    }

    open spec fn journal(&self) -> Seq<DomainEventOf<W>> {
        self.journal@
    }

    open spec fn outbox(&self) -> Seq<RequestOf<W>> {
        self.outbox@
    }

    open spec fn later(&self) -> Seq<(ExternalOf<W>, Deferral)> {
        self.later@
    }

    open spec fn replies(&self) -> Map<CommandId, ReceiptOf<Self>> {
        self.replies@
    }

    open spec fn delivered(&self, place: int) -> bool {
        marked(self.sent@, place) && place < self.outbox@.len()
    }

    open spec fn writes(&self) -> nat {
        self.writes@
    }

    open spec fn busy(&self) -> bool {
        self.busy@
    }

    open spec fn alone(&self) -> bool {
        true
    }

    proof fn delivered_only_in_outbox(&self, place: int) {
    }
}

impl<W: Whole> Store for Memory<W> where
    <W::Context as BoundedContext>::Rejection: Copy,
    <W::Context as BoundedContext>::Waiting: Copy,
    ActorOf<W>: Copy,
 {
    fn request(&mut self, place: u64) -> (found: Option<&RequestOf<W>>) {
        if place >= self.outbox.len() as u64 {
            return None;
        }
        Some(&self.outbox[place as usize])
    }

    fn pending(&mut self) -> (next: Option<(u64, &RequestOf<W>)>) {
        let mut place: usize = 0;
        while place < self.outbox.len()
            invariant
                place <= self.outbox@.len(),
                forall|earlier: int|
                    0 <= earlier < place ==> #[trigger] marked(self.sent@, earlier),
            decreases self.outbox@.len() - place,
        {
            if place >= self.sent.len() || self.sent[place] == Sent::Waiting {
                return Some((place as u64, &self.outbox[place]));
            }
            place += 1;
        }
        None
    }

    fn deliver(&mut self, place: u64) {
        self.writes = Ghost(self.writes@ + 1);
        if place >= self.outbox.len() as u64 {
            return;
        }
        let ghost at_first = self.sent@;
        let ghost asked = place as int;
        proof {
            vstd::std_specs::vec::axiom_spec_len(&self.outbox);
        }
        let place = place as usize;
        assert(place == asked);
        while self.sent.len() <= place
            invariant
                forall|other: int| #[trigger] marked(self.sent@, other) == marked(at_first, other),
                W::shows(&self.held) == W::shows(&old(self).held),
                self.journal@ == old(self).journal@,
                self.outbox@ == old(self).outbox@,
                self.later@ == old(self).later@,
                self.replies@ == old(self).replies@,
                self.writes@ == old(self).writes@ + 1,
                self.busy@ == old(self).busy@,
            decreases place + 1 - self.sent@.len(),
        {
            let ghost before = self.sent@;
            self.sent.push(Sent::Waiting);
            assert forall|other: int| #[trigger]
                marked(self.sent@, other) == marked(at_first, other) by {
                assert(marked(before, other) == marked(at_first, other));
                if 0 <= other < before.len() {
                    assert(self.sent@[other] == before[other]);
                }
            }
        }
        let ghost before = self.sent@;
        self.sent.set(place, Sent::Delivered);
        assert forall|other: int| #[trigger]
            marked(self.sent@, other) == (other == asked || marked(at_first, other)) by {
            assert(marked(before, other) == marked(at_first, other));
            if 0 <= other < before.len() && other != place {
                assert(self.sent@[other] == before[other]);
            }
        }
        assert forall|other: int| #[trigger]
            self.delivered(other) == (other == asked || old(self).delivered(other)) by {
            assert(marked(self.sent@, other) == (other == asked || marked(at_first, other)));
        }
    }

    fn replied(&mut self, id: CommandId) -> (receipt: Option<ReceiptOf<Self>>) {
        self.replies.get(&id).copied()
    }

    fn open(&mut self, id: CommandId) -> (opened: Opened<W, ReceiptOf<Self>>) {
        match self.replies.get(&id) {
            Some(kept) => Opened::Replied(*kept),
            None => {
                self.busy = Ghost(true);
                Opened::Working(W::over(W::copied(&self.held)))
            },
        }
    }

    fn abandon(&mut self, _working: W) {
        self.busy = Ghost(false);
    }

    fn reject(
        &mut self,
        id: CommandId,
        actor: &ActorOf<W>,
        routed: &ExternalOf<W>,
        _working: W,
        reply: &ReplyOf<Self>,
    ) -> (written: Result<(), Unavailable>) {
        self.busy = Ghost(false);
        // One writer: nothing came between the attempt's `open` and this write, so the working
        // set needs no check.
        if self.replies.get(&id).is_some() {
            return Err(Unavailable::Conflict);
        }
        self.replies.put(id, Receipt { actor: *actor, routed: *routed, reply: *reply });
        self.writes = Ghost(self.writes@ + 1);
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
    ) -> (written: Result<(), Unavailable>) {
        self.busy = Ghost(false);
        if self.replies.get(&id).is_some() {
            return Err(Unavailable::Conflict);
        }
        // A mark past the end of the outbox would mark a new request delivered before anyone
        // delivered it: drop such marks before the outbox grows.

        if self.sent.len() > self.outbox.len() {
            let ghost before = self.sent@;
            self.sent.truncate(self.outbox.len());
            assert forall|place: int| #[trigger]
                marked(self.sent@, place) == (marked(before, place) && place
                    < self.outbox@.len()) by {
                if 0 <= place < self.sent@.len() {
                    assert(self.sent@[place] == before[place]);
                }
            }
        }
        let ghost marks = self.sent@;
        let ghost waiting = self.outbox@.len();
        assert forall|place: int| #[trigger] marked(marks, place) implies place < waiting by {}
        let mut work = work;
        self.held = working.written();
        self.journal.append(&mut work.happened);
        self.outbox.append(&mut work.outbox);
        self.later.append(&mut work.later);
        self.replies.put(id, Receipt { actor: *actor, routed: *routed, reply: *reply });
        self.writes = Ghost(self.writes@ + 1);
        Ok(())
    }
}

} // verus!
