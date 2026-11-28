//! Two bounded contexts joined into one, carried out by the skeleton and the reference store as
//! one context is: the frame's smallest pair (`trustbelt_domain::example`), whose `Collect` in the
//! bookings rewards the member in the members in the same unit of work.

use trustbelt_application::application::{Said, send};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Tries, Unavailable, execute};
use trustbelt_domain::both::Either;
use trustbelt_domain::context::Routed;
use trustbelt_domain::example::{
    Ask, Booking, BookingsEvent, BookingsExternal, BookingsRejection, Member, MembersEvent,
    MembersExternal, Membership, ShopWorking, Someone,
};
use trustbelt_domain::work::{Completes, ExternalOf, Over, Whole, carry};

type Shop = Memory<ShopWorking>;

const TRIES: Tries = Tries { count: 2 };

const CUSTOMER: Either<Someone, Someone> = Either::Left(Someone::Customer);
const BOOKING_STAFF: Either<Someone, Someone> = Either::Left(Someone::Staff);
const MEMBER_STAFF: Either<Someone, Someone> = Either::Right(Someone::Staff);

const JOIN: Either<BookingsExternal, MembersExternal> = Either::Right(MembersExternal::Join);
const COLLECT: Either<BookingsExternal, MembersExternal> = Either::Left(BookingsExternal::Collect);

fn asking(membership: Membership) -> Either<BookingsExternal, MembersExternal> {
    Either::Left(BookingsExternal::Ask(Ask { membership }))
}

/// The shop where staff enrolled the member and the member asked for the booking.
fn asked() -> Shop {
    let mut store = Shop::new();
    let joined = execute(&mut store, CommandId::Sent(1), &MEMBER_STAFF, &JOIN, TRIES);
    assert_eq!(joined, Ok(Decided::Happened { awaited: None }));
    let asked = execute(
        &mut store,
        CommandId::Sent(2),
        &CUSTOMER,
        &asking(Membership::Member),
        TRIES,
    );
    assert_eq!(asked, Ok(Decided::Happened { awaited: None }));
    store
}

#[test]
fn a_crossing_command_writes_both_contexts_in_one_unit_of_work() {
    let mut store = asked();
    let collected = execute(
        &mut store,
        CommandId::Sent(3),
        &BOOKING_STAFF,
        &COLLECT,
        TRIES,
    );
    assert_eq!(collected, Ok(Decided::Happened { awaited: None }));
    assert_eq!(store.held.left.booking, Booking::Collected);
    assert_eq!(store.held.right.member, Member::Rewarded);
    assert_eq!(
        store.journal,
        vec![
            Either::Right(MembersEvent::Joined),
            Either::Left(BookingsEvent::Asked),
            Either::Left(BookingsEvent::Collected),
            Either::Right(MembersEvent::Rewarded),
        ]
    );
}

#[test]
fn carry_gives_out_the_events_of_both_contexts() {
    let store = asked();
    let mut working = ShopWorking::over(ShopWorking::copied(&store.held));
    let work = carry(&mut working, &Routed::External(COLLECT)).expect("the booking is open");
    assert_eq!(
        work.happened,
        vec![
            Either::Left(BookingsEvent::Collected),
            Either::Right(MembersEvent::Rewarded),
        ]
    );
    assert!(work.outbox.is_empty());
    assert!(work.later.is_empty());
    let port = working.written();
    assert_eq!(port.left.booking, Booking::Collected);
    assert_eq!(port.right.member, Member::Rewarded);
}

#[test]
fn a_fact_about_the_other_context_is_checked_against_its_store() {
    // The member has not joined: an `Ask` that says they did is untrue, and nothing is written.
    let mut store = Shop::new();
    let untrue = execute(
        &mut store,
        CommandId::Sent(1),
        &CUSTOMER,
        &asking(Membership::Member),
        TRIES,
    );
    assert_eq!(untrue, Err(Unavailable::Untrue));
    // One that says they did not is true, and the bookings reject it by their own rule.
    let rejected = execute(
        &mut store,
        CommandId::Sent(2),
        &CUSTOMER,
        &asking(Membership::NotMember),
        TRIES,
    );
    assert_eq!(
        rejected,
        Ok(Decided::Rejected(Either::Left(
            BookingsRejection::NotAMember
        )))
    );
    assert!(store.journal.is_empty());
}

#[test]
fn a_command_of_one_context_is_not_sent_by_an_actor_of_the_other() {
    let mut store = Shop::new();
    let refused = execute(&mut store, CommandId::Sent(1), &BOOKING_STAFF, &JOIN, TRIES);
    assert_eq!(refused, Err(Unavailable::NotPermitted));
}

/// What a customer says when they ask: nothing; whether they joined is read in the members.
struct Asking;

impl Said<ShopWorking> for Asking {
    fn says(&self, routed: &ExternalOf<ShopWorking>) -> bool {
        matches!(routed, Either::Left(BookingsExternal::Ask(_)))
    }

    fn unread(&self) -> ExternalOf<ShopWorking> {
        asking(Membership::NotMember)
    }

    fn complete(&self, working: &mut ShopWorking) -> ExternalOf<ShopWorking> {
        working.complete(self.unread())
    }
}

#[test]
fn the_fact_about_the_other_context_is_read_there() {
    let mut store = Shop::new();
    let joined = execute(&mut store, CommandId::Sent(1), &MEMBER_STAFF, &JOIN, TRIES);
    assert_eq!(joined, Ok(Decided::Happened { awaited: None }));
    // Said unread as a customer who did not join, the command is completed in the members, where
    // the member joined, and the booking is asked for.
    let asked = send(&mut store, CommandId::Sent(2), &CUSTOMER, &Asking, TRIES);
    assert_eq!(asked, Ok(Decided::Happened { awaited: None }));
    assert_eq!(store.held.left.booking, Booking::Asked);
}
