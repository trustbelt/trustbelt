//! What ties the safety course of the tool hire to its members: whoever is put on a seat is said
//! to have joined, a question the members open; a seat awarded certifies its member at once, at
//! the end of the chain of finishing; and every member on a seat joined.

use courses::Courses;
use hire_values::Membership;
#[cfg(verus_only)]
use hire_values::{MemberId, SeatId};
use members::Members;
use trustbelt_macros::bounded_context;

bounded_context! {
    /// What ties the safety course to the members.
    tie of Courses to Members;

    facts {
        /// Whether the member put on the seat joined, as the command says: the fact asks the
        /// question the members open.
        Enrol(id): (command.standing == Membership::Member) == spec_has_joined(members, command.member);
    }

    policies {
        Seat(id) {
            Award::Awarded { member } => now Certify(member);
        }
    }

    invariants {
        /// Every member on a seat joined.
        seats_are_taken_by_members: forall |id: SeatId| #![trigger seats.has(id)]
            seats.has(id) ==> match seats.at(id) {
                Taken(seat) => spec_has_joined(members, seat.member),
                Finished(seat) => spec_has_joined(members, seat.member),
                Awarded(seat) => spec_has_joined(members, seat.member),
                NotTaken => true,
            }
            refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, rest: empty },
    }

    proofs: none,
}
