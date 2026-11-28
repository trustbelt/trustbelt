//! A booking asked for, quoted, accepted and collected, or expired; the collection and the till.

#[cfg(verus_only)]
use crate::booking::{
    Accept, AcceptError, AcceptEvent, AcceptedBooking, Ask, AskEvent, Booking, BookingEvent,
    Collect, CollectEvent, CollectedBooking, Expire, ExpireEvent, ExpiredBooking, QuotedBooking,
    RequestedBooking, Review, ReviewEvent,
};
#[cfg(verus_only)]
use crate::context::{
    Actor, Awaited, DomainEvent, External, Hire, Rejection, Request, group_context,
};
#[cfg(verus_only)]
use crate::member::{JoinedMember, Member, MemberEvent, RewardEvent, RewardedMember};
#[cfg(verus_only)]
use crate::scenarios::joining::a_member_joins_with_a_card_nobody_holds;
#[cfg(verus_only)]
use crate::till::{
    Open, OpenEvent, Payment, PaymentEvent, Settle, SettleEvent, TakeEvent, Till, TillEvent,
};
#[cfg(verus_only)]
use crate::values::{BookingId, Card, Day, MemberId, Membership, Money, TillId, Verdict};
use trustbelt_macros::scenario;

scenario! {
    /// A member asks for a tool; the fact reads them by their key. The event carries the due
    /// day, which the reaction reads, and the actor waits for a review.
    a_member_asks_and_a_review_is_awaited {
        given:   after a_member_joins_with_a_card_nobody_holds,
        when:    Customer(MemberId(1)) sends Ask(BookingId(1)) { member: MemberId(1), today: Day(1), membership: Membership::Member },
        then:    Hire { bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Ask::Requested { member: MemberId(1), due: Day(8) }],
        outside: [WakeOn(BookingId(1), Day(8))],
        reply:   Waiting(Review(BookingId(1))),
    }
}

scenario! {
    /// A reviewer quotes a price; the arrow takes it from the event. The booking now waits for
    /// the member to accept, and nothing is sent: the clock asked when it was requested still
    /// wakes it on the same due day.
    a_reviewer_quotes_a_price {
        given:   after a_member_asks_and_a_review_is_awaited,
        when:    Staff sends Review(BookingId(1)) { verdict: Verdict::Quote, price: Money(5) },
        then:    Hire { bookings: { BookingId(1) => Booking::Quoted { member: MemberId(1), price: Money(5), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Review::Quoted { price: Money(5) }],
        outside: [],
        reply:   Waiting(Accept(BookingId(1))),
    }
}

scenario! {
    /// The member who asked accepts the price before its due day.
    the_member_accepts_the_price {
        given:   after a_reviewer_quotes_a_price,
        when:    Customer(MemberId(1)) sends Accept(BookingId(1)) { member: MemberId(1), today: Day(2) },
        then:    Hire { bookings: { BookingId(1) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } } },
        events:  [Booking(BookingId(1)): Accept::Accepted],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Someone else, and too late: the first error decides, and the decision rejects the command
    /// as not theirs.
    someone_else_accepting_late_is_rejected {
        given:    after a_reviewer_quotes_a_price,
        when:     Customer(MemberId(2)) sends Accept(BookingId(1)) { member: MemberId(2), today: Day(9) },
        rejected: Accept::NotTheirs,
    }
}

scenario! {
    /// A collection: the payment is taken at once at the price the event carries, the member's
    /// reward is attempted and given, and the till's settlement is put off because the till is hot.
    a_collection_is_paid_rewarded_and_settled_later {
        given:   after the_member_accepts_the_price,
        when:    Staff sends Collect(BookingId(1)),
        then:    Hire {
            members: { MemberId(1) => Member::Rewarded { card: Card(10) } },
            bookings: { BookingId(1) => Booking::Collected { member: MemberId(1), price: Money(5) } },
            payments: { BookingId(1) => Payment { amount: Money(5) } },
        },
        events:  [
            Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) },
            Payment(BookingId(1)): Take::Taken { amount: Money(5) },
            Member(MemberId(1)): Reward::Rewarded,
        ],
        outside: [HandOver(BookingId(1))],
        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
        reply:   Done,
    }
}

scenario! {
    /// A member rewarded before: the attempted reward is rejected, leaves no trace, and the
    /// collection goes on. The context is supposed: the history to a second accepted booking would
    /// ask, review and accept it again and show nothing more.
    a_second_collection_attempts_the_reward_and_goes_on {
        given:   supposing Hire {
            members: { MemberId(1) => Member::Rewarded { card: Card(10) } },
            bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } },
            rest: empty,
        },
        when:    Staff sends Collect(BookingId(2)),
        then:    Hire {
            bookings: { BookingId(2) => Booking::Collected { member: MemberId(1), price: Money(5) } },
            payments: { BookingId(2) => Payment { amount: Money(5) } },
        },
        events:  [
            Booking(BookingId(2)): Collect::Collected { member: MemberId(1), price: Money(5) },
            Payment(BookingId(2)): Take::Taken { amount: Money(5) },
        ],
        outside: [HandOver(BookingId(2))],
        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
        reply:   Done,
    }
}

scenario! {
    /// A booking already paid for: the payment taken at once is rejected, among the things the
    /// collection issues, and the whole collection with it. No command reaches this context, which
    /// breaks the invariant that a payment is only of a booking collected: it is supposed, to show
    /// the rejection.
    a_collection_already_paid_for_is_rejected_whole {
        given:    supposing Hire {
            members: { MemberId(1) => Member::Joined { card: Card(10) } },
            bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } },
            payments: { BookingId(2) => Payment { amount: Money(5) } },
            rest: empty,
        },
        when:     Staff sends Collect(BookingId(2)),
        rejected: ChainRejected,
    }
}

scenario! {
    /// A quote past its due day expires, and the member is told.
    a_quote_past_its_day_expires {
        given:   after a_reviewer_quotes_a_price,
        when:    System sends Expire(BookingId(1)) { today: Day(9) },
        then:    Hire { bookings: { BookingId(1) => Booking::Expired { member: MemberId(1) } } },
        events:  [Booking(BookingId(1)): Expire::Expired],
        outside: [TellExpired(BookingId(1))],
        reply:   Done,
    }
}

scenario! {
    /// Staff open the till at the counter, which the collection put its settlement off to.
    the_counter_till_is_opened {
        given:   after a_collection_is_paid_rewarded_and_settled_later,
        when:    Staff sends Open(TillId(1)),
        then:    Hire { tills: { TillId(1) => Till { takings: Money::ZERO } } },
        events:  [Till(TillId(1)): Open::Opened],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The settlement put off by the collection, carried out in a command of its own.
    a_collection_is_settled_into_the_till {
        given:   after the_counter_till_is_opened,
        when:    System sends Settle(TillId(1)) { amount: Money(5) },
        then:    Hire { tills: { TillId(1) => Till { takings: Money(5) } } },
        events:  [Till(TillId(1)): Settle::Settled { amount: Money(5) }],
        outside: [],
        reply:   Done,
    }
}
