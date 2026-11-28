//! The safety course: members put on it, the course held, and a group accredited.

#[cfg(verus_only)]
use crate::context::{
    Actor, Awaited, DomainEvent, External, Hire, Rejection, Request, group_context,
};
#[cfg(verus_only)]
use crate::course::{
    Accredit, AccreditEvent, Course, CourseEvent, Enrol, EnrolEvent, HeldCourse, Hold, HoldEvent,
    OpenCourse,
};
#[cfg(verus_only)]
use crate::member::{CertifyEvent, JoinedMember, Member, MemberEvent, RewardedMember};
#[cfg(verus_only)]
use crate::scenarios::joining::a_second_member_joins_with_another_card;
#[cfg(verus_only)]
use crate::values::{Attendees, Card, MemberId, Membership};
use trustbelt_macros::scenario;

scenario! {
    /// Staff put the second member on the safety course; the fact reads them by their key.
    a_member_is_put_on_the_course {
        given:   after a_second_member_joins_with_another_card,
        when:    Staff sends Enrol { attendee: MemberId(2), standing: Membership::Member },
        then:    Hire { course: Course::Open { attendees: Attendees([MemberId(2)]) } },
        events:  [Course: Enrol::Enrolled { attendees: Attendees([MemberId(2)]) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The first member is put on the course after the second.
    a_second_member_is_put_on_the_course {
        let attendees = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_member_is_put_on_the_course,
        when:    Staff sends Enrol { attendee: MemberId(1), standing: Membership::Member },
        then:    Hire { course: Course::Open { attendees } },
        events:  [Course: Enrol::Enrolled { attendees }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The course is held: each member on it is certified at once, in the order they enrolled,
    /// each under their own key, in the same unit of work.
    the_course_is_held_and_each_member_on_it_certified {
        let attendees = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_second_member_is_put_on_the_course,
        when:    Staff sends Hold,
        then:    Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Rewarded { card: Card(20) },
            },
            course: Course::Held { attendees },
        },
        events:  [
            Course: Hold::Given { attendees },
            Member(MemberId(2)): Certify::Certified,
            Member(MemberId(1)): Certify::Certified,
        ],
        outside: [PrintCertificates(attendees)],
        reply:   Done,
    }
}

scenario! {
    /// A course with a member on it twice, rewarded before: their certification decides nothing,
    /// each time, and the other member's is carried out. The context is supposed: no command puts
    /// a member on the course twice in a history this short.
    a_member_on_the_course_twice_and_rewarded_before_is_left_as_they_are {
        let attendees = Attendees([MemberId(1), MemberId(2), MemberId(1)]);
        given:   supposing Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Joined { card: Card(20) },
            },
            course: Course::Open { attendees },
            rest: empty,
        },
        when:    Staff sends Hold,
        then:    Hire {
            members: { MemberId(2) => Member::Rewarded { card: Card(20) } },
            course: Course::Held { attendees },
        },
        events:  [
            Course: Hold::Given { attendees },
            Member(MemberId(2)): Certify::Certified,
        ],
        outside: [PrintCertificates(attendees)],
        reply:   Done,
    }
}

scenario! {
    /// A group trained elsewhere is accredited: each member of it is certified at once, in the
    /// order the command gives them, each under their own key; the fact reads each by their key.
    a_group_trained_elsewhere_is_accredited {
        let group = Attendees([MemberId(2), MemberId(1)]);
        given:   after a_second_member_joins_with_another_card,
        when:    Staff sends Accredit { members: group, standing: Membership::Member },
        then:    Hire {
            members: {
                MemberId(1) => Member::Rewarded { card: Card(10) },
                MemberId(2) => Member::Rewarded { card: Card(20) },
            },
        },
        events:  [
            Course: Accredit::Accredited { members: group },
            Member(MemberId(2)): Certify::Certified,
            Member(MemberId(1)): Certify::Certified,
        ],
        outside: [],
        reply:   Done,
    }
}
