//! The bounded context of the tool hire, and the helper formula of the invariant across its
//! bookings, members and payments.

use crate::book::{
    Bill, BillEvent, Charge, ChargeEvent, Daybook, DaybookEvent, Post, PostEvent, Raise,
    RaiseEvent, Voucher, VoucherEvent, Write, WriteEvent,
};
#[cfg(verus_only)]
use crate::book::{
    lemma_billing_keeps_the_invariants, lemma_raising_a_voucher_keeps_the_invariants,
};
use crate::booking::{
    Accept, AcceptEvent, Ask, AskEvent, Booking, BookingEvent, Collect, CollectEvent, Expire,
    ExpireEvent, Review, ReviewEvent,
};
#[cfg(verus_only)]
use crate::booking::{RequestedBooking, lemma_collecting_keeps_the_invariants};
use crate::course::{
    Accredit, AccreditEvent, Course, CourseEvent, Enrol, EnrolEvent, Hold, HoldEvent, joined,
};
#[cfg(verus_only)]
use crate::course::{
    HeldCourse, lemma_accrediting_keeps_the_invariants,
    lemma_holding_the_course_keeps_the_invariants, on_the_course, spec_joined,
};
#[cfg(verus_only)]
use crate::member::is_member;
use crate::member::{
    Certify, CertifyEvent, Join, JoinEvent, Member, MemberEvent, Reward, RewardEvent,
};
use crate::rack::{
    Rack, RackEvent, Reprice, RepriceEvent, Stock, StockEvent, Withdraw, WithdrawEvent,
};
#[cfg(verus_only)]
use crate::scenarios::book::{
    a_voucher_is_raised_written_and_each_posting_posted,
    the_fees_of_the_day_are_billed_each_charged_and_posted,
};
#[cfg(verus_only)]
use crate::scenarios::booking::{
    a_collection_is_paid_rewarded_and_settled_later, a_collection_is_settled_into_the_till,
    a_member_asks_and_a_review_is_awaited, a_quote_past_its_day_expires, a_reviewer_quotes_a_price,
    the_counter_till_is_opened, the_member_accepts_the_price,
};
#[cfg(verus_only)]
use crate::scenarios::course::{
    a_group_trained_elsewhere_is_accredited, a_member_is_put_on_the_course,
    the_course_is_held_and_each_member_on_it_certified,
};
#[cfg(verus_only)]
use crate::scenarios::joining::a_member_joins_with_a_card_nobody_holds;
#[cfg(verus_only)]
use crate::scenarios::rack::{
    a_rack_is_stocked, a_tool_is_taken_off_its_rack, a_tool_on_a_rack_is_repriced,
};
#[cfg(verus_only)]
use crate::scenarios::yard::{
    a_bay_of_the_yard_is_rented, a_rented_bay_is_made_narrower, a_rented_bay_is_vacated,
};
use crate::till::{
    Open, OpenEvent, Payment, PaymentEvent, Settle, SettleEvent, Take, TakeEvent, Till, TillEvent,
};
use crate::values::{
    Attendees, BayId, BookingId, CardUse, Day, MemberId, Membership, Money, Posting, RackId,
    TillId, VoucherId,
};
use crate::yard::{Bay, BayEvent, Narrow, NarrowEvent, Rent, RentEvent, Vacate, VacateEvent};
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

bounded_context! {
    /// The hire shop: its members, their bookings, the payment of each collected booking, its
    /// tills and its racks of tools.
    Hire {
        members:  Member by MemberId,
        bookings: Booking by BookingId,
        payments: Payment by BookingId,
        tills:    Till by TillId,
        racks:    Rack by RackId,
        course:   Course,
        bays:     Bay by BayId,
        vouchers: Voucher by VoucherId,
        daybook:  Daybook,
    }

    actors {
        /// A member of the hire shop, asking for a tool and accepting its price: the member they
        /// are signed in as.
        Customer(MemberId),
        /// The hire shop's staff: they join members, review bookings, record collections and
        /// keep the racks.
        Staff,
        /// The shop's own system: the clock, and what it put off.
        System,
    }

    commands {
        /// Whether a member who joined holds the card already, as the command says: the fact
        /// walks every member.
        external Join(id) creates members, sent by Staff,
            facts: (command.card_use == CardUse::Taken) == members.any(|member| match member {
                Joined(held) | Rewarded(held) => held.card == command.card,
                NotJoined => false,
            }),
            shown by a_member_joins_with_a_card_nobody_holds;
        /// Whether the member asking joined, as the command says: the fact reads one member by
        /// their key.
        external Ask(id) creates bookings, sent by Customer(command.member),
            facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            },
            shown by a_member_asks_and_a_review_is_awaited;
        external Review(id) on bookings, sent by Staff, facts: none,
            shown by a_reviewer_quotes_a_price;
        external Accept(id) on bookings, sent by Customer(command.member), facts: none,
            shown by the_member_accepts_the_price;
        external Collect(id) on bookings, sent by Staff, facts: none,
            proved by lemma_collecting_keeps_the_invariants,
            shown by a_collection_is_paid_rewarded_and_settled_later;
        external Expire(id) on bookings, sent by System, facts: none,
            shown by a_quote_past_its_day_expires;
        external Open(id) creates tills, sent by Staff, facts: none,
            shown by the_counter_till_is_opened;
        external Settle(id) on tills, sent by System, facts: none,
            shown by a_collection_is_settled_into_the_till;
        external Stock(id) creates racks, sent by Staff, facts: none,
            shown by a_rack_is_stocked;
        external Withdraw(id) on racks, sent by Staff, facts: none,
            shown by a_tool_is_taken_off_its_rack;
        external Reprice(id) on racks, sent by Staff, facts: none,
            shown by a_tool_on_a_rack_is_repriced;
        /// Whether the member put on the course joined, as the command says: the fact asks the
        /// store a question written by hand, the helper `spec_joined` and its code `joined`.
        external Enrol on course, sent by Staff,
            facts: (command.standing == Membership::Member) == spec_joined(members, command),
            shown by a_member_is_put_on_the_course;
        external Hold on course, sent by Staff, facts: none,
            proved by lemma_holding_the_course_keeps_the_invariants,
            shown by the_course_is_held_and_each_member_on_it_certified;
        /// Whether each member of the group joined, as the command says: the fact reads each by
        /// their key.
        external Accredit on course, sent by Staff,
            facts: (command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            }),
            proved by lemma_accrediting_keeps_the_invariants,
            shown by a_group_trained_elsewhere_is_accredited;
        external Rent(id) creates bays, sent by Staff, facts: none,
            shown by a_bay_of_the_yard_is_rented;
        external Narrow(id) on bays, sent by Staff, facts: none,
            shown by a_rented_bay_is_made_narrower;
        external Vacate(id) on bays, sent by Staff, facts: none,
            shown by a_rented_bay_is_vacated;
        external Raise(id) creates vouchers, sent by Staff, facts: none,
            proved by lemma_raising_a_voucher_keeps_the_invariants,
            shown by a_voucher_is_raised_written_and_each_posting_posted;
        external Bill on daybook, sent by Staff, facts: none,
            proved by lemma_billing_keeps_the_invariants,
            shown by the_fees_of_the_day_are_billed_each_charged_and_posted;
        internal Take(id) creates payments;
        internal Reward(id) on members;
        internal Certify(id) on members;
        internal Write(id) on vouchers;
        internal Post on daybook;
        internal Charge on daybook;
    }

    requests {
        /// Wake the booking on this day, to expire it if it still waits.
        WakeOn(BookingId, Day), answered by Expire;
        /// Hand the tool over to the member.
        HandOver(BookingId), answered by nothing;
        /// Tell the member the booking expired.
        TellExpired(BookingId), answered by nothing;
        /// Print the certificates of the members who took the safety course.
        PrintCertificates(Attendees), answered by nothing;
    }

    waiting {
        Member(id) {
            Joined | Rewarded => nothing;
        }
        Booking(id) {
            /// A requested booking waits for a reviewer until its due day. Staff review it
            /// unasked; what is asked is the clock, to wake the booking on that day.
            Requested(booking) => Review(id: BookingId), asked by WakeOn(id, booking.due);
            /// A quoted booking waits for the member to accept the price until the same due day,
            /// and the clock asked when the booking was requested still wakes it on that day: the
            /// review that quotes does not answer that request, so it sends nothing.
            Quoted(booking) => Accept(id: BookingId), asked by WakeOn(id, booking.due);
            // The member collects a booking unasked: nothing is sent for it.
            Referred | Accepted => nothing;
        }
        Bay(id) {
            Rented => nothing;
        }
        Voucher(id) {
            // A raised voucher is written at once, in the same unit of work.
            Raised => nothing;
        }
    }

    policies {
        Member(id) {
            Join::Joined       => nothing;
            Reward::Rewarded   => nothing;
            Certify::Certified => nothing;
        }
        Booking(id) {
            Ask::Requested { due }               => outside WakeOn(id, due);
            Review::Quoted                       => nothing;
            Review::Referred                     => nothing;
            Accept::Accepted                     => nothing;
            Collect::Collected { member, price } =>
                now Take(id) { amount: price },
                attempt Reward(member),
                later Settle(TillId::COUNTER) { amount: price } because HotAggregate,
                outside HandOver(id);
            Expire::Expired                      => outside TellExpired(id);
        }
        Payment(id) {
            Take::Taken => nothing;
        }
        Till(id) {
            Open::Opened    => nothing;
            Settle::Settled => nothing;
        }
        Rack(id) {
            Stock::Stocked       => nothing;
            Withdraw::Withdrawn  => nothing;
            Reprice::Repriced    => nothing;
        }
        Course {
            Enrol::Enrolled             => nothing;
            Hold::Given { attendees }   =>
                each attendees, |attendee: MemberId| now Certify(attendee),
                outside PrintCertificates(attendees);
            Accredit::Accredited { members } => each members, |member: MemberId| now Certify(member);
        }
        Bay(id) {
            Rent::Rented     => nothing;
            Narrow::Narrowed => nothing;
            Vacate::Vacated  => nothing;
        }
        Voucher(id) {
            Raise::Raised                => now Write(id);
            Raise::RaisedWithFee { fee } => now Write(id), now Charge { amount: fee };
            Write::Written { postings }  => each postings, |posting: Posting| now Post { amount: posting.amount };
        }
        Daybook {
            Post::Posted               => nothing;
            Charge::Charged { amount } => now Post { amount };
            Bill::Billed { fees }      => each fees, |fee: Money| now Charge { amount: fee };
        }
    }

    invariants {
        /// Every booking belongs to a member who joined, and a collected one is paid for, at its
        /// price. Between the steps of a collection this is broken; after the command it holds
        /// again.
        bookings_belong_to_members_and_are_paid: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> belongs_and_is_paid(members, payments, id, bookings.at(id))
            refuses {
                bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } },
                rest: empty,
            },
        /// A payment is taken only for a booking collected, so a collection never meets a payment
        /// taken before it, and its payment taken at once is never rejected.
        payments_are_of_collected_bookings: forall |id: BookingId| #![trigger payments.has(id)]
            payments.has(id) ==> bookings.has(id) && bookings.at(id) is Collected
            refuses { payments: { BookingId(1) => Payment { amount: Money(5) } }, rest: empty },
        /// Everyone on the safety course is a member who joined, and once the course is held each
        /// of them is rewarded. Between the steps of the course held this is broken; after the
        /// command it holds again.
        everyone_on_the_course_is_a_member: on_the_course(members, course)
            refuses { course: Course::Held { attendees: Attendees([MemberId(1)]) }, rest: empty },
    }
}

verus! {

/// The invariant's condition on one booking: its member joined, and once it is collected, a
/// payment of its price is stored under its identifier. A booking not requested meets it.
pub open spec fn belongs_and_is_paid(
    members: Map<MemberId, Member>,
    payments: Map<BookingId, Payment>,
    id: BookingId,
    booking: Booking,
) -> bool {
    match booking {
        Booking::NotRequested => true,
        Booking::Requested(b) => is_member(members, b.member),
        Booking::Quoted(b) => is_member(members, b.member),
        Booking::Referred(b) => is_member(members, b.member),
        Booking::Accepted(b) => is_member(members, b.member),
        Booking::Collected(b) => is_member(members, b.member) && payments.contains_key(id)
            && payments[id].amount == b.price,
        Booking::Expired(b) => is_member(members, b.member),
    }
}

} // verus!
