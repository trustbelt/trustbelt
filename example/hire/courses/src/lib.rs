//! The safety course of the tool hire: staff put a member on a seat, and once the member finishes
//! the seat is awarded in the same unit of work. Whether the member joined is a fact of the
//! members, and the award certifies the member there at once: both are written in the tie of the
//! course to the members, a crate of its own; here the course holds its commands alone.

use hire_values::{MemberId, Membership, SeatId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, Sound, carried, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command, scenario};
use vstd::prelude::*;

aggregate! {
    /// A seat on the safety course.
    Seat {
        /// Nobody on it yet.
        NotTaken,
        /// A member is on it.
        Taken { member: MemberId },
        /// The member finished the course.
        Finished { member: MemberId },
        /// The seat is awarded: its member is certified.
        Awarded { member: MemberId },
    }
    handles: Enrol, Finish, Award,
    initial: NotTaken,
    terminal: none,
    may become {
        NotTaken => itself | Taken | Finished | Awarded,
        Taken(before) => Finished(after): after.member == before.member,
        Taken(before) => Awarded(after): after.member == before.member,
        Finished(before) => Awarded(after): after.member == before.member,
        Taken(before) | Finished(before) | Awarded(before) => itself(after): after.member == before.member,
    }
}

command! {
    /// Staff put a member on a seat. `standing` says whether the member joined, as the members say.
    Enrol { member: MemberId, standing: Membership from facts } creates Seat;

    events {
        /// The member is on the seat.
        Taken { member: MemberId }: NotTaken => Taken { member },
    }
    errors {
        /// Only a member takes a seat.
        NotAMember,
    }

    decide {
        NotTaken =>
            if command.standing == Membership::NotMember { reject NotAMember }
            else { Taken { member: command.member } },
    }

    examples {
        Taken:             given NotTaken, when Enrol { member: MemberId(1), standing: Membership::Member };
        reject NotAMember: given NotTaken, when Enrol { member: MemberId(1), standing: Membership::NotMember };
    }
}

command! {
    /// Staff mark that the member on a seat finished the course.
    Finish changes Seat;

    events {
        /// The member finished.
        Finished { member: MemberId }: Taken(seat) => Finished { member: seat.member },
    }
    errors {
        /// Only a seat taken and not finished is finished.
        NotOpen,
    }

    decide {
        Taken(seat) => Finished { member: seat.member },
        Finished => reject NotOpen,
        Awarded => reject NotOpen,
    }

    examples {
        Finished:       given Taken { member: MemberId(1) }, when Finish;
        reject NotOpen: given Finished { member: MemberId(1) }, when Finish;
    }
}

command! {
    /// Awards a seat finished: its member is certified, and the certificate printed.
    Award changes Seat;

    events {
        /// The seat is awarded.
        Awarded { member: MemberId }: Finished(seat) => Awarded { member: seat.member },
    }
    errors: none,

    decide {
        Finished(seat) => Awarded { member: seat.member },
        Taken | Awarded => nothing,
    }

    examples {
        Awarded: given Finished { member: MemberId(1) }, when Award;
    }
}

bounded_context! {
    /// The seats of the safety course, by their number.
    Courses {
        seats: Seat by SeatId,
    }

    actors {
        /// A member of staff, signed in.
        Staff,
    }

    commands {
        external Enrol(id) creates seats, sent by Staff, facts: tied,
            shown by a_member_is_put_on_the_course;
        external Finish(id) on seats, sent by Staff, facts: none,
            proved by lemma_finishing_awards_the_seat,
            shown by a_member_finishes_the_course;
        internal Award(id) on seats;
    }

    requests {
        /// Print the certificate of the seat's member.
        PrintCertificate(SeatId), answered by nothing;
    }

    waiting {
        Seat(id) {
            Taken | Finished | Awarded => nothing;
        }
    }

    policies {
        Seat(id) {
            Enrol::Taken => nothing;
            Finish::Finished => now Award(id);
            Award::Awarded => outside PrintCertificate(id);
        }
    }

    invariants: none,

    open: nothing,
}

scenario! {
    /// Staff put member one on the first seat, as a member.
    a_member_is_put_on_the_course {
        given:   initial,
        when:    Staff sends Enrol(SeatId(1)) { member: MemberId(1), standing: Membership::Member },
        then:    Courses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } } },
        events:  [Seat(SeatId(1)): Enrol::Taken { member: MemberId(1) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Member one finishes the course: the seat is awarded in the same unit of work, and the
    /// certificate printed.
    a_member_finishes_the_course {
        given:   after a_member_is_put_on_the_course,
        when:    Staff sends Finish(SeatId(1)),
        then:    Courses { seats: { SeatId(1) => Seat::Awarded { member: MemberId(1) } } },
        events:  [
            Seat(SeatId(1)): Finish::Finished { member: MemberId(1) },
            Seat(SeatId(1)): Award::Awarded { member: MemberId(1) },
        ],
        outside: [PrintCertificate(SeatId(1))],
        reply:   Done,
    }
}

verus! {

/// Finishing keeps the course sound, and is carried out whole: a seat taken is finished and then
/// awarded at once, which nothing rejects, since the seat was just finished.
proof fn lemma_finishing_awards_the_seat(courses: Courses, id: SeatId, command: Finish)
    requires
        courses.sound(),
    ensures
        carried(courses, Routed::External(External::Finish(id, command))) matches Ok(done)
            ==> done.context.sound(),
        courses.step(Routed::External(External::Finish(id, command))) is Ok ==> carried(
            courses,
            Routed::External(External::Finish(id, command)),
        ) is Ok,
{
    hide(<Courses as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Finish(id, command));
    lemma_handled_in::<SeatId, Finish, DomainEvent>(courses.seats, id, command);
    if courses.seats.contains_key(id) && courses.seats[id] is Taken {
        let finished = courses.step(routed)->Ok_0.0;
        let award = Internal::Award(id, Award);
        lemma_handled_in::<SeatId, Award, DomainEvent>(finished.seats, id, Award);
        lemma_quiet_command::<Courses>(finished, Routed::Internal(award));
        lemma_one_command_follows::<Courses>(courses, routed, award);
    } else {
        lemma_quiet_command::<Courses>(courses, routed);
    }
}

} // verus!
