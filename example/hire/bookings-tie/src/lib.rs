//! What ties the bookings of the tool hire to its members: whoever asks for a tool says whether
//! they joined, a fact the members hold; a booking collected rewards its member at once, in the
//! same unit of work; and the members of the bookings stay members, rewarded once collected.

use bookings::Bookings;
use hire_values::Membership;
#[cfg(verus_only)]
use hire_values::{BookingId, MemberId};
use members::Members;
use trustbelt_macros::bounded_context;

bounded_context! {
    /// What ties the bookings to the members.
    tie of Bookings to Members;

    facts {
        /// Whether the member asking joined, as the command says: the fact reads one member by
        /// their key.
        Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {
            Some(Joined) | Some(Rewarded) => true,
            Some(NotJoined) | None => false,
        };
    }

    policies {
        Booking(id) {
            Collect::Collected { member } => now Reward(member);
        }
    }

    invariants {
        /// Whoever asked for a booking joined.
        asked_by_members: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> match bookings.at(id) {
                Asked(booking) => spec_has_joined(members, booking.member),
                Collected(booking) => spec_has_joined(members, booking.member),
                NotAsked => true,
            }
            refuses { bookings: { BookingId(1) => Booking::Asked { member: MemberId(1) } }, rest: empty },
        /// The member of a booking collected is rewarded.
        collected_are_rewarded: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> match bookings.at(id) {
                Collected(booking) => members.has(booking.member) && match members.at(booking.member) {
                    Rewarded => true,
                    NotJoined | Joined => false,
                },
                NotAsked | Asked => true,
            }
            refuses { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } }, rest: empty },
    }

    proofs: none,
}
