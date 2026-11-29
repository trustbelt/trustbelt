//! The tool hire as one bounded context: its bookings, its safety course, its racks and its
//! members, each a crate proved alone, joined in this order, each tied only to contexts after it.
//! The block proves what the frame proves of every whole, for these four; the theorems below,
//! written by hand, say what the invariants across give of the whole.

use bookings::Bookings;
use bookings_tie::BookingsTie;
use courses::Courses;
use courses_tie::CoursesTie;
#[cfg(verus_only)]
use hire_values::{BookingId, SeatId};
use members::Members;
#[cfg(verus_only)]
use members::spec_has_joined;
use racks::Racks;
#[cfg(verus_only)]
use trustbelt_domain::context::{BoundedContext, reached};
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

bounded_context! {
    /// The tool hire: its bookings, its safety course, its racks and its members as one bounded
    /// context.
    Hire joins {
        Bookings tied by BookingsTie,
        Courses tied by CoursesTie,
        Racks untied,
        Members,
    }
    theorems {
        lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined,
        lemma_every_history_rewards_whoever_collected,
    }
}

verus! {

/// What the two ties say together of the whole: a member whose booking was collected and who
/// holds a seat is rewarded, as the tie of the bookings says, and joined, as the tie of the safety
/// course says.
pub proof fn lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined(
    whole: Hire,
    booking: BookingId,
    seat: SeatId,
)
    requires
        whole.sound(),
        whole.left.bookings.contains_key(booking),
        whole.left.bookings[booking] is Collected,
        whole.right.left.seats.contains_key(seat),
        whole.right.left.seats[seat] is Taken,
        whole.right.left.seats[seat]->Taken_0.member
            == whole.left.bookings[booking]->Collected_0.member,
    ensures
        whole.right.right.right.members.contains_key(
            whole.left.bookings[booking]->Collected_0.member,
        ),
        whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
        spec_has_joined(
            whole.right.right.right.members,
            whole.left.bookings[booking]->Collected_0.member,
        ),
{
}

/// A history of the whole that leaves a booking collected reaches a whole where its member is
/// rewarded: every history reaches a sound whole, whose invariants across hold.
pub proof fn lemma_every_history_rewards_whoever_collected(
    history: Seq<<Hire as BoundedContext>::External>,
    booking: BookingId,
)
    requires
        reached::<Hire>(history) matches Some(whole) && whole.left.bookings.contains_key(booking)
            && whole.left.bookings[booking] is Collected,
    ensures
        reached::<Hire>(history) matches Some(whole)
            && whole.right.right.right.members.contains_key(
            whole.left.bookings[booking]->Collected_0.member,
        )
            && whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
{
    hire_every_history_reaches_a_sound_context(history);
}

} // verus!
