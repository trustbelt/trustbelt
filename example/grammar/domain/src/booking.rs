//! A booking of a tool, from its request to its collection or expiry, and the proof of the
//! collection, which takes the payment and attempts the reward at once.

#[cfg(verus_only)]
use crate::context::{DomainEvent, External, Hire, Internal, belongs_and_is_paid, group_context};
#[cfg(verus_only)]
use crate::course::lemma_course_stays;
#[cfg(verus_only)]
use crate::member::{Reward, is_rewarded, lemma_members_stay};
#[cfg(verus_only)]
use crate::till::Take;
#[cfg(verus_only)]
use crate::values::BookingId;
use crate::values::{Day, MemberId, Membership, Money, Verdict};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, begun, carried, lemma_carried_reacts, lemma_created_in,
    lemma_handled_in, lemma_link, lemma_quiet_command, link, linked_at,
};
use trustbelt_macros::{aggregate, command};
use vstd::prelude::*;

aggregate! {
    /// A booking of a tool: requested, reviewed, accepted and collected, or expired. Every state
    /// past the first holds the member, though an expired booking does not need them: a state may
    /// hold more than its own decisions read, so that an invariant can still be said of it.
    Booking {
        /// Nobody asked for the tool yet: the booking before its first event.
        NotRequested,
        /// Waits for a review until its due day.
        Requested { member: MemberId, due: Day },
        /// Waits for the member to accept the price until its due day.
        Quoted { member: MemberId, price: Money, due: Day }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },
        /// Waits for someone senior until its due day.
        Referred { member: MemberId, due: Day },
        /// Waits for the member to collect the tool until its due day.
        Accepted { member: MemberId, price: Money, due: Day }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },
        /// The member collected the tool, at its price. Nothing more happens to it.
        Collected { member: MemberId, price: Money }
            invariant price <= Money::LIMIT
            refuses { member: MemberId(1), price: Money(2000000) },
        /// The due day passed with nothing done. Nothing more happens to it.
        Expired { member: MemberId },
    }
    handles: Ask, Review, Accept, Collect, Expire,
    initial: NotRequested,
    terminal: Collected | Expired,
    steps left {
        NotRequested => 4,
        Requested => 3,
        Quoted | Referred => 2,
        Accepted => 1,
    }
    may become {
        NotRequested => itself | Requested | Quoted | Referred | Accepted | Collected | Expired,
        // A booking that waits stays as it is or expires, and otherwise only moves on.
        Requested | Quoted | Referred | Accepted => itself | Expired,
        Requested => Quoted | Referred,
        Requested | Quoted => Accepted,
        Requested | Quoted | Accepted => Collected,
    }
}

command! {
    /// A member asks for a tool, carrying whether they are a member.
    Ask { member: MemberId, today: Day, membership: Membership from facts } creates Booking;

    events {
        /// The booking waits for a review until a week from today.
        Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },
    }
    errors {
        /// Only a member asks for a tool.
        NotAMember,
    }

    decide {
        NotRequested =>
            if command.membership == Membership::NotMember { reject NotAMember }
            else { Requested { member: command.member, due: command.today.week_later() } },
    }

    examples {
        Requested:         given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::Member };
        reject NotAMember: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember };
    }
}

command! {
    /// A reviewer quotes a price or refers the booking.
    Review { verdict: Verdict, price: Money } changes Booking;

    events {
        /// The price is quoted; the arrow reads it from the event and the rest from the state.
        Quoted { price: Money }: Requested(booking) => Quoted { member: booking.member, price, due: booking.due },
        /// The booking is referred to someone senior, and waits for them until its due day.
        Referred:                Requested(booking) => Referred { member: booking.member, due: booking.due },
    }
    errors {
        /// The price quoted is over the most a tool is hired for.
        TooDear,
    }

    decide {
        Requested =>
            if command.verdict == Verdict::Refer { Referred }
            else if command.price <= Money::LIMIT { Quoted { price: command.price } }
            else { reject TooDear },
        Quoted | Referred | Accepted | Collected | Expired => nothing,
    }

    examples {
        let requested = Requested { member: MemberId(1), due: Day(8) };

        Quoted:         given requested, when Review { verdict: Verdict::Quote, price: Money(5) };
        Referred:       given requested, when Review { verdict: Verdict::Refer, price: Money(5) };
        reject TooDear: given requested, when Review { verdict: Verdict::Quote, price: Money(2000000) };
    }
}

command! {
    /// The member accepts the price.
    Accept { member: MemberId, today: Day } changes Booking;

    events {
        /// The member accepted the price; the booking waits for them to collect the tool.
        Accepted: Quoted(booking) => Accepted { member: booking.member, price: booking.price, due: booking.due },
    }
    errors {
        /// Only the member who asked accepts; this is decided first.
        NotTheirs,
        /// The due day has passed; decided only for the member who asked.
        TooLate,
        /// Only a quoted price is accepted.
        NotQuoted,
    }

    decide {
        Quoted(booking) =>
            if command.member != booking.member { reject NotTheirs }
            else if command.today > booking.due { reject TooLate }
            else { Accepted },
        Requested | Referred => reject NotQuoted,
        Accepted | Collected | Expired => nothing,
    }

    examples {
        let quoted = Quoted { member: MemberId(1), price: Money(5), due: Day(8) };

        Accepted:         given quoted, when Accept { member: MemberId(1), today: Day(2) };
        // Both checks fail here; the order says it is `NotTheirs`.
        reject NotTheirs: given quoted, when Accept { member: MemberId(2), today: Day(9) };
        reject TooLate:   given quoted, when Accept { member: MemberId(1), today: Day(9) };
        reject NotQuoted: given Requested { member: MemberId(1), due: Day(8) }, when Accept { member: MemberId(1), today: Day(2) };
    }
}

command! {
    /// The member collects the tool.
    Collect changes Booking;

    events {
        /// Collected; the event carries the member and the price for its policy.
        Collected { member: MemberId, price: Money }: Accepted => Collected { member, price },
    }
    errors {
        /// Only an accepted booking is collected.
        NotAccepted,
    }

    decide {
        Accepted(booking) => Collected { member: booking.member, price: booking.price },
        Collected => nothing,
        Requested | Quoted | Referred | Expired => reject NotAccepted,
    }

    examples {
        Collected:          given Accepted { member: MemberId(1), price: Money(5), due: Day(8) }, when Collect;
        reject NotAccepted: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when Collect;
    }
}

command! {
    /// The clock: a booking past its due day expires, from any of the four states that wait.
    Expire { today: Day } changes Booking;

    events {
        /// The due day passed with nothing done.
        Expired: Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) => Expired { member: booking.member },
    }
    errors: none,

    decide {
        Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) =>
            if command.today > booking.due { Expired } else { nothing },
        Collected | Expired => nothing,
    }

    examples {
        let expire = Expire { today: Day(9) };

        Expired: given Requested { member: MemberId(1), due: Day(8) }, when expire;
        Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;
        Expired: given Referred { member: MemberId(1), due: Day(8) }, when expire;
        Expired: given Accepted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;
    }
}

verus! {

/// A collection: the booking is collected, its payment taken at once at its price, its member's
/// reward attempted, and the till's settlement put off. The invariant is broken after the first
/// step and holds again once the payment is taken. The chain is walked one link at a time: the
/// collection's one event issues the payment, the reward, the settlement and the hand-over, in
/// that order, and the payment and the reward lead to nothing at once. The payment is never
/// rejected, since no payment stands under a booking not yet collected; the reward may be, and is
/// then skipped.
pub proof fn lemma_collecting_keeps_the_invariants(hire: Hire, id: BookingId, command: Collect)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Collect(id, command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Collect(id, command))) is Ok ==> carried(
            hire,
            Routed::External(External::Collect(id, command)),
        ) is Ok,
{
    // The context has grown past what a proof that reads every arm of `step` takes: the arms of
    // the commands of this chain alone are read.
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Collect(id, command));
    lemma_handled_in::<BookingId, Collect, DomainEvent>(hire.bookings, id, command);
    lemma_carried_reacts::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        if hire.bookings[id] is Accepted {
            let booking = hire.bookings[id]->Accepted_0;
            let (member, price) = (booking.member, booking.price);
            let collected = first.0;
            let thens = Hire::reaction(first.1->Some_0);
            // The payment, taken at once; nothing follows it.
            let take = Routed::<External, Internal>::Internal(
                Internal::Take(id, Take { amount: price }),
            );
            lemma_created_in::<BookingId, Take, DomainEvent>(
                collected.payments,
                id,
                Take { amount: price },
            );
            lemma_quiet_command::<Hire>(collected, take);
            // No payment stands under a booking that is not collected: the payment is taken.
            assert(!hire.payments.contains_key(id));
            lemma_link::<Hire>(begun(first), thens, 0);
            if let Ok(taken) = collected.step(take) {
                // The reward, attempted; nothing follows it either, and its rejection leaves no
                // trace.
                let paid = taken.0;
                let reward = Routed::<External, Internal>::Internal(
                    Internal::Reward(member, Reward),
                );
                lemma_handled_in::<MemberId, Reward, DomainEvent>(paid.members, member, Reward);
                lemma_quiet_command::<Hire>(paid, reward);
                let after_take = linked_at(begun(first), thens, 0);
                lemma_link::<Hire>(after_take, thens, 1);
                let after_reward = linked_at(after_take, thens, 1);
                // The settlement put off, and the hand-over sent: the context stays.
                lemma_link::<Hire>(after_reward, thens, 2);
                lemma_link::<Hire>(linked_at(after_reward, thens, 2), thens, 3);
                let last = match paid.step(reward) {
                    Ok(rewarded) => rewarded.0,
                    Err(_) => paid,
                };
                assert(carried(hire, routed) matches Ok(done) && done.context == last);
                // The member who collected was one, and stays one; the booking is paid; a member
                // rewarded stays so, and the course keeps its members.
                assert(hire.bookings.contains_key(id));
                lemma_members_stay(hire.members, last.members);
                assert forall|m: MemberId|
                    is_rewarded(hire.members, m) implies #[trigger] is_rewarded(
                    last.members,
                    m,
                ) by {}
                lemma_course_stays(hire.members, last.members, hire.course);
                assert forall|b: BookingId| #[trigger]
                    last.bookings.contains_key(b) implies belongs_and_is_paid(
                    last.members,
                    last.payments,
                    b,
                    last.bookings[b],
                ) by {
                    assert(hire.bookings.contains_key(b));
                }
            }
        } else {
            // Nothing happens to a booking already collected.
            lemma_quiet_command::<Hire>(hire, routed);
        }
    }
}

} // verus!
