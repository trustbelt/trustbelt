//! What ties the safety course of the tool hire to its members: whoever is put on a seat is said
//! to have joined, a question the members open; a seat awarded certifies its member at once, at
//! the end of the chain of finishing; and every member on a seat joined.

use courses::Courses;
#[cfg(verus_only)]
use courses::{Award, Finish};
use hire_values::Membership;
#[cfg(verus_only)]
use hire_values::{MemberId, SeatId};
#[cfg(verus_only)]
use members::Certify;
use members::Members;
#[cfg(verus_only)]
use trustbelt_domain::both::{
    Both, Either, ExternalOfBoth, Finds, InternalOfBoth, Open, faithful, lemma_issued_one,
    lemma_left_command_follows, lemma_left_crosses, put_left, routed_left, step_left,
};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, Sound, lemma_handled_in, lemma_one_command_follows, lemma_quiet_command,
};
use trustbelt_macros::bounded_context;
use vstd::prelude::*;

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

    proofs {
        Finish proved by lemma_finishing_certifies_the_member;
    }
}

verus! {

/// `Finish` in the joined context: the seat is finished, then awarded at once in the course, and
/// the award certifies its member in the members, all in one unit of work. The member on the seat
/// joined, so the certificate is admitted; and it keeps every member a member, so every member on
/// a seat still joined.
pub proof fn lemma_finishing_certifies_the_member<T: Open, F1: Finds<Members, T>>(
    both: Both<Courses, T, CoursesTie<F1>>,
    id: SeatId,
    command: Finish,
)
    requires
        both.sound(),
        both.truthful(&Either::Left(courses::External::Finish(id, command))),
    ensures
        faithful(both, courses::External::Finish(id, command)),
{
    hide(<Courses as BoundedContext>::step);
    broadcast use courses::group_context;

    let routed = Routed::<courses::External, courses::Internal>::External(
        courses::External::Finish(id, command),
    );
    let lifted = routed_left::<Courses, T>(routed);
    assert(lifted == Routed::<ExternalOfBoth<Courses, T>, InternalOfBoth<Courses, T>>::External(
        Either::Left(courses::External::Finish(id, command)),
    ));
    assert(both.step(lifted) == step_left(both, routed));
    lemma_handled_in::<SeatId, Finish, courses::DomainEvent>(both.left.seats, id, command);
    if both.left.seats.contains_key(id) && both.left.seats[id] is Taken {
        // The course alone: the seat finished, then awarded at once.
        let member = both.left.seats[id]->Taken_0.member;
        let finished = both.left.step(routed)->Ok_0.0;
        let award = courses::Internal::Award(id, Award);
        let awarding = Routed::<courses::External, courses::Internal>::Internal(award);
        lemma_handled_in::<SeatId, Award, courses::DomainEvent>(finished.seats, id, Award);
        lemma_quiet_command::<Courses>(finished, awarding);
        lemma_one_command_follows::<Courses>(both.left, routed, award);
        let awarded = finished.step(awarding)->Ok_0.0;
        // In the joined context: the finish, then the award, which crosses into the members.
        let certify = members::Internal::Certify(member, Certify);
        lemma_left_command_follows::<Courses, T, CoursesTie<F1>>(both, routed, award);
        lemma_left_crosses::<Courses, T, CoursesTie<F1>>(
            put_left(both, finished),
            awarding,
            F1::internal(certify),
        );
        // The certificate is admitted, since the member on the seat joined.
        let before = F1::part(both.right);
        F1::part_sound(both.right);
        F1::entry_lifts(both.right, certify);
        F1::enters(both.right, certify);
        assert(before.admits(certify));
        before.entered(certify);
        lemma_issued_one::<T>(both.right, F1::internal(certify));
        // And it keeps every member a member, as every entry of the members does.
        lemma_members_keeps_courses_across(awarded);
        assert(courses_across_members(awarded)(before));
        F1::kept_by_entry(both.right, F1::internal(certify), courses_across_members(awarded));
    } else {
        lemma_quiet_command::<Courses>(both.left, routed);
        lemma_quiet_command::<Both<Courses, T, CoursesTie<F1>>>(both, lifted);
    }
}

} // verus!
