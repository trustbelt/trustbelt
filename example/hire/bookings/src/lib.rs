//! The bookings of the tool hire: a member asks for a tool, and a member of staff collects the
//! booking. Whether whoever asks joined is a fact of the members, and collecting rewards the
//! member there at once: both are written in the tie of the bookings to the members, a crate of
//! its own; here the bookings hold their commands alone.

use hire_values::{BookingId, MemberId, Membership, StaffId};
use trustbelt_macros::{aggregate, bounded_context, command, scenario};

aggregate! {
    /// A booking of a tool.
    Booking {
        /// Not asked for yet.
        NotAsked,
        /// Asked for by a member.
        Asked { member: MemberId },
        /// Collected by staff; its member is rewarded.
        Collected { member: MemberId },
    }
    handles: Ask, Collect,
    initial: NotAsked,
    terminal: none,
    may become {
        NotAsked => itself | Asked | Collected,
        Asked(before) => Collected(after): after.member == before.member,
        Asked(before) | Collected(before) => itself(after): after.member == before.member,
    }
}

command! {
    /// A member asks for a tool. `membership` says whether they joined, as the members say.
    Ask { member: MemberId, membership: Membership from facts } creates Booking;

    events {
        /// The tool is asked for.
        Asked { member: MemberId }: NotAsked => Asked { member },
    }
    errors {
        /// Only a member asks.
        NotAMember,
    }

    decide {
        NotAsked =>
            if command.membership == Membership::NotMember { reject NotAMember }
            else { Asked { member: command.member } },
    }

    examples {
        Asked:             given NotAsked, when Ask { member: MemberId(1), membership: Membership::Member };
        reject NotAMember: given NotAsked, when Ask { member: MemberId(1), membership: Membership::NotMember };
    }
}

command! {
    /// A member of staff hands the tool over. `by` is who collects it.
    Collect { by: StaffId } changes Booking;

    events {
        /// The booking is collected.
        Collected { by: StaffId, member: MemberId }: Asked(open) => Collected { member: open.member },
    }
    errors {
        /// Only what was asked for and not collected is collected.
        NotOpen,
    }

    decide {
        Asked(open) => Collected { by: command.by, member: open.member },
        Collected => reject NotOpen,
    }

    examples {
        Collected:      given Asked { member: MemberId(1) }, when Collect { by: StaffId(2) };
        reject NotOpen: given Collected { member: MemberId(1) }, when Collect { by: StaffId(2) };
    }
}

bounded_context! {
    /// The bookings of the tool hire, by their number.
    Bookings {
        bookings: Booking by BookingId,
    }

    actors {
        /// A member, signed in: the number they signed in under.
        Customer(MemberId),
        /// A member of staff, signed in: the number they signed in under.
        Staff(StaffId),
    }

    commands {
        external Ask(id) creates bookings, sent by Customer(command.member), facts: tied,
            shown by a_member_asks;
        external Collect(id) on bookings, sent by Staff(command.by), facts: none,
            shown by a_booking_is_collected;
    }

    requests {
        /// Tell staff a tool is asked for, or was collected.
        TellStaff(BookingId), answered by nothing;
    }

    waiting {
        Booking(id) {
            Asked | Collected => nothing;
        }
    }

    policies {
        Booking(id) {
            Ask::Asked => outside TellStaff(id);
            Collect::Collected => outside TellStaff(id);
        }
    }

    invariants: none,

    open: nothing,
}

scenario! {
    /// Member one asks for a tool, as a member, and staff are told.
    a_member_asks {
        given:   initial,
        when:    Customer(MemberId(1)) sends Ask(BookingId(1)) { member: MemberId(1), membership: Membership::Member },
        then:    Bookings { bookings: { BookingId(1) => Booking::Asked { member: MemberId(1) } } },
        events:  [Booking(BookingId(1)): Ask::Asked { member: MemberId(1) }],
        outside: [TellStaff(BookingId(1))],
        reply:   Done,
    }
}

scenario! {
    /// Staff hand over what member one asked for.
    a_booking_is_collected {
        given:   after a_member_asks,
        when:    Staff(StaffId(2)) sends Collect(BookingId(1)) { by: StaffId(2) },
        then:    Bookings { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } } },
        events:  [Booking(BookingId(1)): Collect::Collected { by: StaffId(2), member: MemberId(1) }],
        outside: [TellStaff(BookingId(1))],
        reply:   Done,
    }
}
