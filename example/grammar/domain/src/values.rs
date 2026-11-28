//! The values of the tool hire: numbers, choices, records and lists, and the argument the code
//! of `times` needs.

use trustbelt_macros::value_objects;
use vstd::prelude::*;

value_objects! {
    /// The number of a member.
    MemberId(u64);

    /// The number of a booking.
    BookingId(u64);

    /// The number of a till.
    TillId(u64) {
        /// The till at the counter, which every collection settles into.
        const COUNTER = 1;
    }

    /// The number on a member's card.
    Card(u64);

    /// A day, numbered.
    Day(u32) {
        /// The day a week later, or this day at the end of the calendar.
        fn week_later(self) -> Day { if self <= 4000000000 { self + 7 } else { self } }
    }

    /// An amount of money, in pence.
    Money(u32) {
        const ZERO = 0;
        /// The most a till holds, and the most a tool is hired for.
        const LIMIT = 1000000;
        /// Whether the till can take `other` and stay within the limit.
        fn can_take(self, other: Money) -> bool { other <= LIMIT && self <= LIMIT - other }
        fn plus(self, other: Money) -> Money {
            if self <= LIMIT && other <= LIMIT { self + other } else { self }
        }
        /// The price of `length` metres at this rate a metre, or the limit where it would pass it.
        fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {
            if length >= 1 && self <= LIMIT / length { self * length } else { LIMIT }
        }
    }

    /// Fact: whether a card is already held by a member.
    CardUse { Free, Taken }

    /// Fact: whether the one asking is a member.
    Membership { Member, NotMember }

    /// What a reviewer decides.
    Verdict { Quote, Refer }

    /// The number of a rack of tools.
    RackId(u64);

    /// The number of a tool.
    ToolId(u64);

    /// A tool on a rack, hired out at its rate.
    Tool { id: ToolId, rate: Money }

    /// The tools on a rack.
    Tools(List<Tool>, at most 8);

    /// The members on the safety course, in the order they enrolled.
    Attendees(List<MemberId>, at most 8);

    /// The number of a bay of the yard.
    BayId(u64);

    /// A length, in metres.
    Metres(u32) {
        const NONE = 0;
        /// The longest side of a bay, the side of the yard.
        const LONGEST = 100;
        fn at_least_one(self) -> bool { self >= 1 }
        /// The area of a bay this wide and `other` deep, in square metres.
        fn area(self, other: Metres) -> nat { self * other }
        /// The shorter of the two.
        fn shorter_of(self, other: Metres) -> Metres { if other < self { other } else { self } }
    }

    /// The number of a voucher.
    VoucherId(u64);

    /// One line of a voucher: what the hire of a tool brought in, for the day book.
    Posting { tool: ToolId, amount: Money }

    /// The lines of a voucher, in order.
    Postings(List<Posting>, at most 8);

    /// The fees of the day, in the order they were taken.
    Fees(List<Money>, at most 8);
}

verus! {

/// A rate times a length, where the rate is at most the limit over the length, is at most the
/// limit: the argument of the code of `times`, which counts in a `u32`.
proof fn lemma_a_rate_times_a_length_stays_within(rate: int, length: int)
    ensures
        0 <= rate && 1 <= length && rate <= Money::LIMIT.0 as int / length ==> rate * length
            <= Money::LIMIT.0 as int,
{
    let most = Money::LIMIT.0 as int;
    if 0 <= rate && 1 <= length && rate <= most / length {
        assert(rate * length <= most) by (nonlinear_arith)
            requires
                0 <= rate,
                1 <= length,
                rate <= most / length,
                0 <= most,
        ;
    }
}

} // verus!
