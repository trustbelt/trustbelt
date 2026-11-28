//! The safety course: members enrol on it, and once it is held, or a group trained elsewhere
//! is accredited, each of them is certified at once; the proofs of both.

#[cfg(verus_only)]
use crate::context::{DomainEvent, External, Hire, Internal, Request, belongs_and_is_paid};
use crate::member::Member;
#[cfg(verus_only)]
use crate::member::{Certify, RewardedMember, is_member, is_rewarded};
#[cfg(verus_only)]
use crate::values::BookingId;
use crate::values::{Attendees, MemberId, Membership};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Carried, Routed, begun, carried, each_now, lemma_carried_is_steady,
    lemma_carried_joined, lemma_each_command_follows, lemma_fanned_keeps, lemma_handled_alone,
    lemma_linked_each, lemma_linked_each_keeps, lemma_quiet_command, link, linked,
};
#[cfg(verus_only)]
use trustbelt_domain::policy::Then;
use trustbelt_domain::table::Table;
use trustbelt_macros::{aggregate, command};
use vstd::prelude::*;

aggregate! {
    /// The safety course some tools need: members enrol on it, and once it is held each of them is
    /// certified.
    Course {
        /// Open: members enrol on it.
        Open { attendees: Attendees },
        /// Held, with the members who took it.
        Held { attendees: Attendees },
    }
    handles: Enrol, Hold, Accredit,
    initial: Open { attendees: Attendees::EMPTY },
    terminal: none,
    may become {
        Open => itself | Held,
        Held => itself,
    }
}

command! {
    /// Staff put a member on the safety course, carrying whether they are a member.
    Enrol { attendee: MemberId, standing: Membership from facts } changes Course;

    events {
        /// The member is on the course, after those who enrolled before.
        Enrolled { attendees: Attendees }: Open => Open { attendees },
    }
    errors {
        /// Only a member takes the course.
        NotAMember,
        /// The course takes no more.
        Full,
    }

    decide {
        Open(course) =>
            if command.standing == Membership::NotMember { reject NotAMember }
            else if course.attendees.is_full() { reject Full }
            else { Enrolled { attendees: course.attendees.with(command.attendee) } },
        Held => nothing,
    }

    examples {
        let enrol = Enrol { attendee: MemberId(1), standing: Membership::Member };

        Enrolled:          given Open { attendees: Attendees::EMPTY }, when enrol;
        reject NotAMember: given Open { attendees: Attendees::EMPTY }, when Enrol { attendee: MemberId(1), standing: Membership::NotMember };
        reject Full:       given Open { attendees: Attendees([MemberId(1), MemberId(2), MemberId(3), MemberId(4), MemberId(5), MemberId(6), MemberId(7), MemberId(8)]) }, when enrol;
    }
}

command! {
    /// Staff hold the safety course: each member on it is certified.
    Hold changes Course;

    events {
        /// The course is given to the members on it, whom the event carries for its policy.
        Given { attendees: Attendees }: Open => Held { attendees },
    }
    errors: none,

    decide {
        Open(course) => Given { attendees: course.attendees },
        Held => nothing,
    }

    examples {
        Given: given Open { attendees: Attendees([MemberId(1), MemberId(2)]) }, when Hold;
    }
}

command! {
    /// Staff accredit a group trained elsewhere, carrying whether each of them is a member: each is
    /// certified, and the course stays as it is.
    Accredit { members: Attendees, standing: Membership from facts } changes Course;

    events {
        /// The group is accredited; the event carries its members for its policy.
        Accredited { members: Attendees }: Open(course) => Open { attendees: course.attendees },
        Accredited { members: Attendees }: Held(course) => Held { attendees: course.attendees },
    }
    errors {
        /// Only members are accredited.
        NotAMember,
    }

    decide {
        Open | Held =>
            if command.standing == Membership::NotMember { reject NotAMember }
            else { Accredited { members: command.members } },
    }

    examples {
        let accredit = Accredit { members: Attendees([MemberId(1), MemberId(2)]), standing: Membership::Member };

        Accredited:        given Open { attendees: Attendees::EMPTY }, when accredit;
        Accredited:        given Held { attendees: Attendees::EMPTY }, when accredit;
        reject NotAMember: given Open { attendees: Attendees::EMPTY }, when Accredit { standing: Membership::NotMember, ..accredit };
    }
}

verus! {

/// Whether the member put on the course joined: the question the fact of `Enrol` asks of the
/// store, written by hand.
pub open spec fn spec_joined(members: Map<MemberId, Member>, command: Enrol) -> bool {
    is_member(members, command.attendee)
}

/// The code of `spec_joined`, over the members held in memory, which the port that holds the
/// context in memory answers the question with.
pub fn joined(members: &Table<MemberId, Member>, command: Enrol) -> (out: bool)
    ensures
        out == spec_joined(members@, command),
{
    match members.get(&command.attendee) {
        Some(member) => match *member {
            Member::NotJoined => false,
            Member::Joined(_) => true,
            Member::Rewarded(_) => true,
        },
        None => false,
    }
}

/// The invariant's condition on the safety course: each member on it is a member who joined, and
/// once it is held, a member rewarded.
pub open spec fn on_the_course(members: Map<MemberId, Member>, course: Course) -> bool {
    match course {
        Course::Open(open) => open.attendees.spec_all(
            |attendee: MemberId| is_member(members, attendee),
        ),
        Course::Held(held) => held.attendees.spec_all(
            |attendee: MemberId| is_rewarded(members, attendee),
        ),
    }
}

/// The course keeps its condition where the members change so that a member who joined stays
/// one and a member rewarded stays rewarded: read one member at a time (`lemma_all_is_every`).
pub proof fn lemma_course_stays(
    before: Map<MemberId, Member>,
    after: Map<MemberId, Member>,
    course: Course,
)
    requires
        on_the_course(before, course),
        forall|member: MemberId| is_member(before, member) ==> #[trigger] is_member(after, member),
        forall|member: MemberId|
            is_rewarded(before, member) ==> #[trigger] is_rewarded(after, member),
    ensures
        on_the_course(after, course),
{
    match course {
        Course::Open(open) => {
            open.attendees.lemma_all_is_every(|attendee: MemberId| is_member(before, attendee));
            open.attendees.lemma_all_is_every(|attendee: MemberId| is_member(after, attendee));
        },
        Course::Held(held) => {
            held.attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(before, attendee));
            held.attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(after, attendee));
        },
    }
}

/// What holds between the certifications of the course `held`, in the chain of the course held
/// from `hire`: the course is held, no other table but the members changed, every member who
/// joined still is one, and every member rewarded still is.
pub open spec fn certified_so_far(hire: Hire, held: Course, context: Hire) -> bool {
    &&& context.course == held
    &&& context.bookings == hire.bookings
    &&& context.payments == hire.payments
    &&& context.tills == hire.tills
    &&& context.racks == hire.racks
    &&& forall|member: MemberId|
        is_member(hire.members, member) ==> #[trigger] is_member(context.members, member)
    &&& forall|member: MemberId|
        is_rewarded(hire.members, member) ==> #[trigger] is_rewarded(context.members, member)
}

/// One member more certified: the member at `at`, who joined, is certified, and what held of the
/// members before holds of them and of this one.
proof fn lemma_one_more_certified(
    hire: Hire,
    held: Course,
    elements: Seq<MemberId>,
    context: Hire,
    at: int,
)
    requires
        0 <= at < elements.len(),
        is_member(hire.members, elements[at]),
        certified_so_far(hire, held, context),
        forall|i: int| 0 <= i < at ==> #[trigger] is_rewarded(context.members, elements[i]),
    ensures
        context.step(Routed::Internal(Internal::Certify(elements[at], Certify))) matches Ok(done)
            && certified_so_far(hire, held, done.0) && forall|i: int|
            0 <= i < at + 1 ==> #[trigger] is_rewarded(done.0.members, elements[i]),
{
    let member = elements[at];
    assert(is_member(context.members, member));
    let after = context.step(Routed::Internal(Internal::Certify(member, Certify)))->Ok_0.0;
    // A member who joined is rewarded, and one rewarded stays so: nothing else changes.
    match context.members[member] {
        Member::Joined(joined) => {
            assert(after.members == context.members.insert(
                member,
                Member::Rewarded(RewardedMember { card: joined.card }),
            ));
        },
        Member::Rewarded(_) => {
            assert(after.members == context.members);
        },
        Member::NotJoined => {},
    }
    assert forall|other: MemberId| is_member(hire.members, other) implies #[trigger] is_member(
        after.members,
        other,
    ) by {
        assert(is_member(context.members, other));
    }
    assert forall|other: MemberId| is_rewarded(hire.members, other) implies #[trigger] is_rewarded(
        after.members,
        other,
    ) by {
        assert(is_rewarded(context.members, other));
    }
    assert forall|i: int| 0 <= i < at + 1 implies #[trigger] is_rewarded(
        after.members,
        elements[i],
    ) by {
        if i < at {
            assert(is_rewarded(context.members, elements[i]));
        }
    }
    assert(certified_so_far(hire, held, after));
}

/// The safety course held: the course is held with the members on it, each of them is certified
/// at once, in the order they enrolled, and their certificates are printed. The invariant of the
/// course is broken after the first step and holds again once the last member is certified. The
/// row is two stretches, the certifications and the request (`lemma_carried_joined`); the first is
/// the fold of the certifications' chains over the members on the course (`lemma_linked_each`),
/// and what holds after the first `at` of them holds after them all (`lemma_linked_each_keeps`,
/// `certified_so_far`). No certification is rejected, since everyone on the course is a member.
pub proof fn lemma_holding_the_course_keeps_the_invariants(hire: Hire, command: Hold)
    requires
        hire.sound(),
    ensures
        carried(hire, Routed::External(External::Hold(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Hold(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Hold(command)),
        ) is Ok,
{
    let routed = Routed::<External, Internal>::External(External::Hold(command));
    lemma_handled_alone::<Hold, DomainEvent>(hire.course, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    if let Course::Open(open) = hire.course {
        let attendees = open.attendees;
        let elements = attendees.spec_elements();
        let certify = |attendee: MemberId| Then::Now(Internal::Certify(attendee, Certify));
        let first = hire.step(routed)->Ok_0;
        let certified = elements.map_values(certify);
        let printed = seq![Then::Outside(Request::PrintCertificates(attendees))];
        assert(Hire::reaction(first.1->Some_0) =~= certified + printed);
        lemma_carried_joined::<Hire>(hire, routed, certified, printed);
        lemma_linked_each::<Hire, MemberId>(begun(first), elements, certify);
        // Everyone on the course is a member: so is each element, and each is certified.
        attendees.lemma_all_is_every(|attendee: MemberId| is_member(hire.members, attendee));
        let holds = |chain: Carried<Hire>, at: int|
            certified_so_far(hire, first.0.course, chain.context) && forall|i: int|
                0 <= i < at ==> #[trigger] is_rewarded(chain.context.members, elements[i]);
        assert forall|chain: Carried<Hire>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) implies (link(
            chain,
            certify(elements[at]),
        ) matches Ok(next) && holds(next, at + 1)) by {
            let one = Routed::<External, Internal>::Internal(
                Internal::Certify(elements[at], Certify),
            );
            lemma_one_more_certified(hire, first.0.course, elements, chain.context, at);
            lemma_quiet_command::<Hire>(chain.context, one);
        }
        lemma_linked_each_keeps::<Hire, MemberId>(begun(first), elements, certify, holds);
        reveal_with_fuel(linked, 2);
        let last = carried(hire, routed)->Ok_0.context;
        // Each member on the course is rewarded, and the bookings still belong to members.
        attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(last.members, attendee));
        assert forall|b: BookingId| #[trigger]
            last.bookings.contains_key(b) implies belongs_and_is_paid(
            last.members,
            last.payments,
            b,
            last.bookings[b],
        ) by {
            assert(hire.bookings.contains_key(b));
        }
    } else {
        // Nothing happens to a course held already.
        lemma_quiet_command::<Hire>(hire, routed);
    }
}

/// A group accredited: the course stays as it is, and each member of the group is certified at
/// once, in the order the command gives them. The chain is the fold of the certifications over
/// the group (`lemma_each_command_follows`), and what holds after the first `at` of them holds
/// after them all (`lemma_fanned_keeps`, `certified_so_far`). No certification is rejected: the
/// fact says each member of the group joined, which the decision holds true.
pub proof fn lemma_accrediting_keeps_the_invariants(hire: Hire, command: Accredit)
    requires
        hire.sound(),
        hire.truthful(&External::Accredit(command)),
    ensures
        carried(hire, Routed::External(External::Accredit(command))) matches Ok(done)
            ==> done.context.sound(),
        hire.step(Routed::External(External::Accredit(command))) is Ok ==> carried(
            hire,
            Routed::External(External::Accredit(command)),
        ) is Ok,
{
    let routed = Routed::<External, Internal>::External(External::Accredit(command));
    lemma_handled_alone::<Accredit, DomainEvent>(hire.course, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        let group = command.members;
        let elements = group.spec_elements();
        let certify = |member: MemberId| Internal::Certify(member, Certify);
        assert(Hire::reaction(first.1->Some_0) =~= each_now::<Hire, MemberId>(elements, certify));
        lemma_each_command_follows::<Hire, MemberId>(hire, routed, elements, certify);
        // The fact: each member of the group joined, read one at a time.
        let fits = |member: MemberId|
            match (if hire.members.contains_key(member) {
                Some(hire.members[member])
            } else {
                None
            }) {
                Some(Member::Joined(_)) => true,
                Some(Member::Rewarded(_)) => true,
                Some(Member::NotJoined) => false,
                None => false,
            };
        group.lemma_all_is_every(fits);
        assert(group.spec_all(fits));
        let holds = |context: Hire, at: int|
            certified_so_far(hire, first.0.course, context) && forall|i: int|
                0 <= i < at ==> #[trigger] is_rewarded(context.members, elements[i]);
        assert forall|context: Hire, at: int|
            0 <= at < elements.len() && #[trigger] holds(context, at) implies (context.step(
            Routed::Internal(certify(elements[at])),
        ) matches Ok(done) && holds(done.0, at + 1)) by {
            assert(fits(elements[at]));
            lemma_one_more_certified(hire, first.0.course, elements, context, at);
        }
        lemma_fanned_keeps::<Hire, MemberId>(begun(first), elements, certify, holds);
        let last = carried(hire, routed)->Ok_0.context;
        // The course is as it was, and keeps its members; the bookings still belong to members.
        assert(last.course == hire.course);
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
}

} // verus!
