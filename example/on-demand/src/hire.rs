//! The tool hire's rows, behind its port: each table in a map by its number, an index from each
//! card to the members who hold it, and the log of what the store was asked; and the model of the
//! tool hire for the conformance run, which draws the four commands that carry a fact.
//!
//! The fact of `Join` says whether some member holds the card, which the domain writes as a walk
//! of every member (`members.any(..)`). The port asks it as a question that takes the command
//! (`join_any_member`), and this store answers it from its index, reading no member: what a
//! database answers with `SELECT EXISTS (SELECT 1 FROM members WHERE card = $1)` on an index of
//! the cards.
//!
//! The fact of `Accredit` says whether each member of a group joined, a read by key for each
//! (`accredit_all_members`), which this store answers as one query, the members of the group read
//! from their map; and the fact of `Enrol` asks a question written by hand in the domain
//! (`enrol_joined`, the helper `spec_joined`), which it answers by reading the one member.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use grammar_domain::book::{Daybook, Voucher};
use grammar_domain::booking::{Ask, Booking};
use grammar_domain::context::{
    Actor, Awaited, DomainEvent, External, Hire, HireInMemory, HirePort, HireWorking, Rejection,
    Request,
};
use grammar_domain::course::{Accredit, Course, Enrol};
use grammar_domain::member::{Join, Member};
use grammar_domain::rack::Rack;
use grammar_domain::till::{Payment, Till};
use grammar_domain::values::{
    Attendees, BayId, BookingId, Card, CardUse, Day, MemberId, Membership, RackId, TillId,
    VoucherId,
};
use grammar_domain::yard::Bay;
use proptest::prelude::Just;
use proptest::prop_oneof;
use proptest::strategy::{BoxedStrategy, Strategy};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::Tries;
use trustbelt_conformance::model::{Call, Model, Unreachable};
use trustbelt_domain::work::Whole;

use crate::{OnDemand, Rows};

/// What the store was asked, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
    /// The member under this number.
    Member(u64),
    /// The booking under this number.
    Booking(u64),
    /// The payment of the booking under this number.
    Payment(u64),
    /// The till under this number.
    Till(u64),
    /// The rack under this number.
    Rack(u64),
    /// The safety course, which the shop has one of.
    Course,
    /// The bay of the yard under this number.
    Bay(u64),
    /// The voucher under this number.
    Voucher(u64),
    /// The day book, which the shop has one of.
    Daybook,
    /// Whether some member holds the card of this number, the question of `Join`.
    JoinAnyMember(u64),
    /// Whether each member of a group of this many joined, the question of `Accredit`.
    AccreditAllMembers(usize),
    /// Whether the member of this number joined, the question of `Enrol`.
    EnrolJoined(u64),
    /// A member written.
    PutMember(u64),
    /// A booking written.
    PutBooking(u64),
    /// A payment written.
    PutPayment(u64),
    /// A till written.
    PutTill(u64),
    /// A rack written.
    PutRack(u64),
    /// The safety course written.
    PutCourse,
    /// A bay of the yard written.
    PutBay(u64),
    /// A voucher written.
    PutVoucher(u64),
    /// The day book written.
    PutDaybook,
}

/// The tables, as a database would hold them, with an index of the cards.
pub struct Tables {
    pub members: BTreeMap<u64, Member>,
    pub bookings: BTreeMap<u64, Booking>,
    pub payments: BTreeMap<u64, Payment>,
    pub tills: BTreeMap<u64, Till>,
    pub racks: BTreeMap<u64, Rack>,
    /// The safety course: one row, there from the start.
    pub course: Course,
    pub bays: BTreeMap<u64, Bay>,
    pub vouchers: BTreeMap<u64, Voucher>,
    /// The day book: one row, there from the start.
    pub daybook: Daybook,
    /// For each card, the members who joined with it and hold it still.
    pub cards: BTreeMap<u64, BTreeSet<u64>>,
    pub asked: Vec<Asked>,
}

/// The card a member holds, if they joined.
fn card_of(member: &Member) -> Option<Card> {
    match member {
        Member::NotJoined => None,
        Member::Joined(joined) => Some(joined.card),
        Member::Rewarded(rewarded) => Some(rewarded.card),
    }
}

/// The tool hire's rows: a handle on the tables, which every unit of work the store opens shares.
#[derive(Clone)]
pub struct HireRows {
    pub tables: Rc<RefCell<Tables>>,
}

impl HireRows {
    /// Tables that hold nothing.
    pub fn new() -> Self {
        // The course as the domain says it starts, read from the reference's own beginning.
        let mut start = <HireWorking<HireInMemory> as Whole>::initial();
        let course = start.course();
        let daybook = start.daybook();
        HireRows {
            tables: Rc::new(RefCell::new(Tables {
                members: BTreeMap::new(),
                bookings: BTreeMap::new(),
                payments: BTreeMap::new(),
                tills: BTreeMap::new(),
                racks: BTreeMap::new(),
                course,
                bays: BTreeMap::new(),
                vouchers: BTreeMap::new(),
                daybook,
                cards: BTreeMap::new(),
                asked: Vec::new(),
            })),
        }
    }

    /// What the store was asked since the last call, which it forgets.
    pub fn asked(&self) -> Vec<Asked> {
        std::mem::take(&mut self.tables.borrow_mut().asked)
    }
}

/// The body of each named method of the tool hire's port: what an adapter's author writes, and
/// nothing else.
impl HirePort for HireRows {
    fn member(&mut self, key: MemberId) -> Option<Member> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Member(key.0));
        tables.members.get(&key.0).copied()
    }

    fn booking(&mut self, key: BookingId) -> Option<Booking> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Booking(key.0));
        tables.bookings.get(&key.0).copied()
    }

    fn payment(&mut self, key: BookingId) -> Option<Payment> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Payment(key.0));
        tables.payments.get(&key.0).copied()
    }

    fn till(&mut self, key: TillId) -> Option<Till> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Till(key.0));
        tables.tills.get(&key.0).copied()
    }

    fn rack(&mut self, key: RackId) -> Option<Rack> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Rack(key.0));
        tables.racks.get(&key.0).copied()
    }

    fn bay(&mut self, key: BayId) -> Option<Bay> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Bay(key.0));
        tables.bays.get(&key.0).copied()
    }

    fn course(&mut self) -> Course {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Course);
        tables.course
    }

    fn voucher(&mut self, key: VoucherId) -> Option<Voucher> {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Voucher(key.0));
        tables.vouchers.get(&key.0).copied()
    }

    fn daybook(&mut self) -> Daybook {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::Daybook);
        tables.daybook
    }

    /// From the index of the cards, with no member read.
    fn join_any_member(&mut self, command: Join) -> bool {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::JoinAnyMember(command.card.0));
        tables
            .cards
            .get(&command.card.0)
            .is_some_and(|holders| !holders.is_empty())
    }

    /// Every member of the group read in one query, as `WHERE id = ANY($1)` would. The domain
    /// reads the first 8 places of the list, its bound, and a gap among them holds no member.
    fn accredit_all_members(&mut self, command: Accredit) -> bool {
        let mut tables = self.tables.borrow_mut();
        let group = command.members.0;
        let places = [
            group.at0, group.at1, group.at2, group.at3, group.at4, group.at5, group.at6, group.at7,
        ];
        let read = &places[..group.len.min(places.len())];
        tables.asked.push(Asked::AccreditAllMembers(read.len()));
        read.iter().all(|place| {
            place.is_some_and(|id| {
                tables
                    .members
                    .get(&id.0)
                    .is_some_and(|member| !matches!(member, Member::NotJoined))
            })
        })
    }

    /// The one member, by their number.
    fn enrol_joined(&mut self, command: Enrol) -> bool {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::EnrolJoined(command.attendee.0));
        tables
            .members
            .get(&command.attendee.0)
            .is_some_and(|member| !matches!(member, Member::NotJoined))
    }

    /// The member, and the index of the cards kept with it.
    fn put_member(&mut self, key: MemberId, member: Member) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutMember(key.0));
        if let Some(held) = tables.members.get(&key.0).and_then(card_of)
            && let Some(holders) = tables.cards.get_mut(&held.0)
        {
            holders.remove(&key.0);
        }
        if let Some(held) = card_of(&member) {
            tables.cards.entry(held.0).or_default().insert(key.0);
        }
        tables.members.insert(key.0, member);
    }

    fn put_booking(&mut self, key: BookingId, booking: Booking) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutBooking(key.0));
        tables.bookings.insert(key.0, booking);
    }

    fn put_payment(&mut self, key: BookingId, payment: Payment) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutPayment(key.0));
        tables.payments.insert(key.0, payment);
    }

    fn put_till(&mut self, key: TillId, till: Till) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutTill(key.0));
        tables.tills.insert(key.0, till);
    }

    fn put_rack(&mut self, key: RackId, rack: Rack) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutRack(key.0));
        tables.racks.insert(key.0, rack);
    }

    fn put_course(&mut self, course: Course) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutCourse);
        tables.course = course;
    }

    fn put_bay(&mut self, key: BayId, bay: Bay) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutBay(key.0));
        tables.bays.insert(key.0, bay);
    }

    fn put_voucher(&mut self, key: VoucherId, voucher: Voucher) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutVoucher(key.0));
        tables.vouchers.insert(key.0, voucher);
    }

    fn put_daybook(&mut self, daybook: Daybook) {
        let mut tables = self.tables.borrow_mut();
        tables.asked.push(Asked::PutDaybook);
        tables.daybook = daybook;
    }
}

impl Rows for HireRows {
    type Whole = HireInMemory;

    fn whole(&self) -> HireInMemory {
        let tables = self.tables.borrow();
        let mut whole = <HireWorking<HireInMemory> as Whole>::initial();
        for (number, member) in &tables.members {
            whole.put_member(MemberId(*number), *member);
        }
        for (number, booking) in &tables.bookings {
            whole.put_booking(BookingId(*number), *booking);
        }
        for (number, payment) in &tables.payments {
            whole.put_payment(BookingId(*number), *payment);
        }
        for (number, till) in &tables.tills {
            whole.put_till(TillId(*number), *till);
        }
        for (number, rack) in &tables.racks {
            whole.put_rack(RackId(*number), *rack);
        }
        whole.put_course(tables.course);
        for (number, bay) in &tables.bays {
            whole.put_bay(BayId(*number), *bay);
        }
        for (number, voucher) in &tables.vouchers {
            whole.put_voucher(VoucherId(*number), *voucher);
        }
        whole.put_daybook(tables.daybook);
        whole
    }
}

/// The tool hire's store that loads on demand.
pub type HireStore = OnDemand<HireWorking<HireRows>>;

/// A store of the tool hire with nothing in it, as the reference starts.
pub fn store() -> HireStore {
    OnDemand::new(HireRows::new())
}

/// The reference store of the tool hire, before anything happened.
pub fn reference() -> Memory<HireWorking<HireInMemory>> {
    Memory::new()
}

/// The tool hire's model for the conformance run: staff join members 1 to 3 with cards 10 and
/// 11, saying whether the card is taken, true or not, and members ask for a tool, saying whether
/// they are members. It draws the two commands that carry a fact, one that walks a whole table
/// (`Join`) and one that reads an aggregate by its key (`Ask`), and no other: it is not the tool
/// hire's whole model, and its coverage is not checked.
pub struct HireModel;

/// One of the three members.
fn member() -> impl Strategy<Value = MemberId> {
    (1_u64..=3).prop_map(MemberId)
}

/// Whether a member is said to be one.
fn standing() -> impl Strategy<Value = Membership> {
    prop_oneof![Just(Membership::Member), Just(Membership::NotMember)]
}

/// Mostly the actor who holds the permit for the command, sometimes another.
fn actor(right: Actor) -> impl Strategy<Value = Actor> {
    prop_oneof![
        8 => Just(right),
        1 => member().prop_map(Actor::Customer),
        1 => Just(Actor::Staff),
    ]
}

impl Model for HireModel {
    type Context = Hire;
    type Working = HireWorking<HireInMemory>;
    type External = External;
    type Actor = Actor;
    type DomainEvent = DomainEvent;
    type Request = Request;
    type Rejection = Rejection;
    type Waiting = Awaited;
    type Seen = Vec<String>;
    type Plan = ();

    const TRIES: Tries = Tries { count: 2 };

    const ACTORS: &'static [Actor] = &[
        Actor::Customer(MemberId(1)),
        Actor::Customer(MemberId(2)),
        Actor::Staff,
        Actor::System,
    ];

    const KINDS: &'static [&'static str] = &["Join", "Ask", "Accredit", "Enrol"];

    const UNREACHABLE: &'static [Unreachable] = &[];

    fn reference() -> Memory<HireWorking<HireInMemory>> {
        reference()
    }

    fn seen(held: &HireInMemory) -> Vec<String> {
        let mut seen = Vec::new();
        let mut members = held.members.keys();
        members.sort_by_key(|id| id.0);
        for id in members {
            seen.push(format!("member {}: {:?}", id.0, held.members.get(&id)));
        }
        let mut bookings = held.bookings.keys();
        bookings.sort_by_key(|id| id.0);
        for id in bookings {
            seen.push(format!("booking {}: {:?}", id.0, held.bookings.get(&id)));
        }
        seen.push(format!(
            "payments {}, tills {}, racks {}, bays {}",
            held.payments.keys().len(),
            held.tills.keys().len(),
            held.racks.keys().len(),
            held.bays.keys().len()
        ));
        seen.push(format!("course: {:?}", held.course));
        seen.push(format!(
            "vouchers {}, daybook: {:?}",
            held.vouchers.keys().len(),
            held.daybook
        ));
        seen
    }

    fn plan() {}

    fn draw((): &()) -> BoxedStrategy<Call<Actor, External>> {
        prop_oneof![
            1 => (member(), 10_u64..=11, prop_oneof![Just(CardUse::Free), Just(CardUse::Taken)])
                .prop_flat_map(|(id, card, card_use)| {
                    actor(Actor::Staff).prop_map(move |actor| Call {
                        actor,
                        routed: External::Join(id, Join { card: Card(card), card_use }),
                    })
                }),
            1 => (1_u64..=3, member(), prop_oneof![Just(Membership::Member), Just(Membership::NotMember)])
                .prop_flat_map(|(number, member, membership)| {
                    actor(Actor::Customer(member)).prop_map(move |actor| Call {
                        actor,
                        routed: External::Ask(
                            BookingId(number),
                            Ask { member, today: Day(1), membership },
                        ),
                    })
                }),
            1 => (proptest::collection::vec(member(), 1..=2), standing())
                .prop_flat_map(|(group, standing)| {
                    let members = group.into_iter().fold(Attendees::EMPTY, Attendees::with);
                    actor(Actor::Staff).prop_map(move |actor| Call {
                        actor,
                        routed: External::Accredit(Accredit { members, standing }),
                    })
                }),
            1 => (member(), standing()).prop_flat_map(|(attendee, standing)| {
                actor(Actor::Staff).prop_map(move |actor| Call {
                    actor,
                    routed: External::Enrol(Enrol { attendee, standing }),
                })
            }),
        ]
        .boxed()
    }

    fn planned((): &mut (), _: &Call<Actor, External>) {}

    fn answers(request: &Request) -> Vec<Call<Actor, External>> {
        match *request {
            Request::WakeOn(_, _)
            | Request::HandOver(_)
            | Request::TellExpired(_)
            | Request::PrintCertificates(_) => Vec::new(),
        }
    }

    /// The name of each kind; the model draws only `Join`, `Ask`, `Accredit` and `Enrol`.
    fn kind(routed: &External) -> &'static str {
        match routed {
            External::Join(_, _) => "Join",
            External::Ask(_, _) => "Ask",
            External::Review(_, _) => "Review",
            External::Accept(_, _) => "Accept",
            External::Collect(_, _) => "Collect",
            External::Expire(_, _) => "Expire",
            External::Open(_, _) => "Open",
            External::Settle(_, _) => "Settle",
            External::Stock(_, _) => "Stock",
            External::Withdraw(_, _) => "Withdraw",
            External::Reprice(_, _) => "Reprice",
            External::Enrol(_) => "Enrol",
            External::Hold(_) => "Hold",
            External::Accredit(_) => "Accredit",
            External::Rent(_, _) => "Rent",
            External::Narrow(_, _) => "Narrow",
            External::Vacate(_, _) => "Vacate",
            External::Raise(_, _) => "Raise",
            External::Bill(_) => "Bill",
        }
    }
}
