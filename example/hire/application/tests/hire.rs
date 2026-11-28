//! The tool hire carried out in memory, as an adapter drives it: a command of the bookings that
//! rewards its member in the members in the same unit of work, a fact about the members turned
//! away as untrue, and the conformance run of the reference store against itself.

use bookings::{Ask, Collect};
use courses::{Enrol, Finish};
use hire::{HireActor, HireEvent, HireExternal, HireRejection};
use hire_application::InMemory;
use hire_values::{BookingId, MemberId, Membership, Rate, SeatId, StaffId, ToolId};
use members::Join;
use proptest::prelude::Just;
use proptest::prop_oneof;
use proptest::strategy::{BoxedStrategy, Strategy};
use racks::Stock;
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Tries, Unavailable, execute};
use trustbelt_conformance::model::{Call, Model, Unreachable, WholeOf};
use trustbelt_conformance::run::{Settings, run};
use trustbelt_domain::both::Either;
use trustbelt_domain::context::BoundedContext;

type Hire = hire::Hire;
type External = <Hire as BoundedContext>::External;
type Actor = <Hire as BoundedContext>::Actor;

const TRIES: Tries = Tries { count: 2 };

fn staff_of_members() -> Actor {
    HireActor::Members(members::Actor::Staff(StaffId(2))).into_joined()
}

fn staff_of_bookings() -> Actor {
    HireActor::Bookings(bookings::Actor::Staff(StaffId(2))).into_joined()
}

fn customer(member: u64) -> Actor {
    HireActor::Bookings(bookings::Actor::Customer(MemberId(member))).into_joined()
}

fn join(member: u64) -> External {
    HireExternal::Members(members::External::Join(
        MemberId(member),
        Join { by: StaffId(2) },
    ))
    .into_joined()
}

fn ask(booking: u64, member: u64, membership: Membership) -> External {
    HireExternal::Bookings(bookings::External::Ask(
        BookingId(booking),
        Ask {
            member: MemberId(member),
            membership,
        },
    ))
    .into_joined()
}

fn collect(booking: u64) -> External {
    HireExternal::Bookings(bookings::External::Collect(
        BookingId(booking),
        Collect { by: StaffId(2) },
    ))
    .into_joined()
}

#[test]
fn collecting_a_booking_rewards_its_member_in_the_same_unit_of_work() {
    let mut store: Memory<InMemory> = Memory::new();
    let joined = execute(
        &mut store,
        CommandId::Sent(1),
        &staff_of_members(),
        &join(1),
        TRIES,
    );
    assert_eq!(joined, Ok(Decided::Happened { awaited: None }));
    let asked = execute(
        &mut store,
        CommandId::Sent(2),
        &customer(1),
        &ask(1, 1, Membership::Member),
        TRIES,
    );
    assert_eq!(asked, Ok(Decided::Happened { awaited: None }));
    let collected = execute(
        &mut store,
        CommandId::Sent(3),
        &staff_of_bookings(),
        &collect(1),
        TRIES,
    );
    assert_eq!(collected, Ok(Decided::Happened { awaited: None }));
    let last: Vec<HireEvent> = store
        .journal
        .split_off(2)
        .into_iter()
        .map(HireEvent::from_joined)
        .collect();
    assert!(
        matches!(
            last.as_slice(),
            [
                HireEvent::Bookings(bookings::DomainEvent::Booking(BookingId(1), _)),
                HireEvent::Members(members::DomainEvent::Member(MemberId(1), _)),
            ]
        ),
        "{last:?}"
    );
}

#[test]
fn a_fact_about_the_members_is_checked_against_their_store() {
    // Member one has not joined: an `Ask` that says they did is untrue, and nothing is written.
    let mut store: Memory<InMemory> = Memory::new();
    let untrue = execute(
        &mut store,
        CommandId::Sent(1),
        &customer(1),
        &ask(1, 1, Membership::Member),
        TRIES,
    );
    assert_eq!(untrue, Err(Unavailable::Untrue));
    // One that says they did not is true, and the bookings reject it by their own rule.
    let rejected = execute(
        &mut store,
        CommandId::Sent(2),
        &customer(1),
        &ask(1, 1, Membership::NotMember),
        TRIES,
    );
    let Ok(Decided::Rejected(why)) = rejected else {
        panic!("{rejected:?}");
    };
    assert!(matches!(
        HireRejection::from_joined(why),
        HireRejection::Bookings(bookings::Rejection::Ask(_))
    ));
    assert!(store.journal.is_empty());
}

/// The tool hire's model for the conformance run: staff join members one and two, who ask for
/// bookings and are put on seats, which staff collect and finish; tools are stocked.
struct HireModel;

fn member() -> impl Strategy<Value = u64> {
    prop_oneof![Just(1u64), Just(2u64)]
}

fn membership() -> impl Strategy<Value = Membership> {
    prop_oneof![3 => Just(Membership::Member), 1 => Just(Membership::NotMember)]
}

impl Model for HireModel {
    type Context = Hire;
    type Working = InMemory;
    type External = External;
    type Actor = Actor;
    type DomainEvent = <Hire as BoundedContext>::DomainEvent;
    type Request = <Hire as BoundedContext>::Request;
    type Rejection = <Hire as BoundedContext>::Rejection;
    type Waiting = <Hire as BoundedContext>::Waiting;
    type Seen = Vec<String>;
    type Plan = ();

    const TRIES: Tries = TRIES;

    const ACTORS: &'static [Actor] = &[
        Either::Left(bookings::Actor::Customer(MemberId(1))),
        Either::Left(bookings::Actor::Customer(MemberId(2))),
        Either::Left(bookings::Actor::Staff(StaffId(2))),
        Either::Right(Either::Left(courses::Actor::Staff)),
        Either::Right(Either::Right(Either::Left(racks::Actor::Staff))),
        Either::Right(Either::Right(Either::Right(members::Actor::Staff(
            StaffId(2),
        )))),
    ];

    const KINDS: &'static [&'static str] = &["Ask", "Collect", "Enrol", "Finish", "Stock", "Join"];

    const UNREACHABLE: &'static [Unreachable] = &[];

    fn reference() -> Memory<InMemory> {
        Memory::new()
    }

    fn seen(whole: &WholeOf<Self>) -> Vec<String> {
        whole_parts(whole)
    }

    fn plan() {}

    fn draw((): &()) -> BoxedStrategy<Call<Actor, External>> {
        prop_oneof![
            2 => member().prop_map(|m| Call { actor: staff_of_members(), routed: join(m) }),
            3 => (member(), member(), membership()).prop_map(|(b, m, s)| Call { actor: customer(m), routed: ask(b, m, s) }),
            2 => member().prop_map(|b| Call { actor: staff_of_bookings(), routed: collect(b) }),
            2 => (member(), member(), membership()).prop_map(|(seat, m, s)| Call {
                actor: HireActor::Courses(courses::Actor::Staff).into_joined(),
                routed: HireExternal::Courses(courses::External::Enrol(SeatId(seat), Enrol { member: MemberId(m), standing: s })).into_joined(),
            }),
            2 => member().prop_map(|seat| Call {
                actor: HireActor::Courses(courses::Actor::Staff).into_joined(),
                routed: HireExternal::Courses(courses::External::Finish(SeatId(seat), Finish)).into_joined(),
            }),
            1 => member().prop_map(|tool| Call {
                actor: HireActor::Racks(racks::Actor::Staff).into_joined(),
                routed: HireExternal::Racks(racks::External::Stock(ToolId(tool), Stock { rate: Rate(5) })).into_joined(),
            }),
        ]
        .boxed()
    }

    fn planned((): &mut (), _: &Call<Actor, External>) {}

    fn answers(_: &Self::Request) -> Vec<Call<Actor, External>> {
        Vec::new()
    }

    fn kind(routed: &External) -> &'static str {
        match HireExternal::from_joined(*routed) {
            HireExternal::Bookings(bookings::External::Ask(..)) => "Ask",
            HireExternal::Bookings(bookings::External::Collect(..)) => "Collect",
            HireExternal::Courses(courses::External::Enrol(..)) => "Enrol",
            HireExternal::Courses(courses::External::Finish(..)) => "Finish",
            HireExternal::Racks(racks::External::Stock(..)) => "Stock",
            HireExternal::Members(members::External::Join(..)) => "Join",
        }
    }
}

/// What each context's port holds, as text, by key in order.
fn whole_parts(whole: &WholeOf<HireModel>) -> Vec<String> {
    let (bookings, courses, racks, members) =
        hire::hire_ports_apart(<InMemory as trustbelt_domain::work::Whole>::copied(whole));
    let mut seen = Vec::new();
    let mut keys = bookings.bookings.keys();
    keys.sort_by_key(|id| id.0);
    for id in keys {
        seen.push(format!(
            "booking {}: {:?}",
            id.0,
            bookings.bookings.get(&id)
        ));
    }
    let mut keys = courses.seats.keys();
    keys.sort_by_key(|id| id.0);
    for id in keys {
        seen.push(format!("seat {}: {:?}", id.0, courses.seats.get(&id)));
    }
    let mut keys = racks.tools.keys();
    keys.sort_by_key(|id| id.0);
    for id in keys {
        seen.push(format!("tool {}: {:?}", id.0, racks.tools.get(&id)));
    }
    let mut keys = members.members.keys();
    keys.sort_by_key(|id| id.0);
    for id in keys {
        seen.push(format!("member {}: {:?}", id.0, members.members.get(&id)));
    }
    seen
}

#[test]
fn memory_conforms_to_itself() {
    let settings = Settings {
        seeds: 0..2,
        cases: 32,
        length: 1..=16,
    };
    if let Err(failure) = run::<HireModel, _>(&settings, HireModel::reference) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}
