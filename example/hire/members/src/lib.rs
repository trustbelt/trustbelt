//! The members of the tool hire: whom staff enrol. The bookings and the safety course, each a
//! bounded context of its own, read whether a member joined, and reward or certify a member in the
//! same unit of work as their own command: `open` says what they may read and issue.

use hire_values::{MemberId, StaffId};
mod rewards;

use crate::rewards::{Certify, CertifyEvent, Reward, RewardEvent};
use trustbelt_domain::table::Table;
use trustbelt_macros::{aggregate, bounded_context, command, scenario};
use vstd::prelude::*;

aggregate! {
    /// A member of the tool hire.
    Member {
        /// Not a member yet.
        NotJoined,
        /// A member, enrolled by a member of staff.
        Joined { by: StaffId },
        /// Rewarded, for a first collection or for the safety course.
        Rewarded { by: StaffId },
    }
    handles: Join, Reward, Certify,
    initial: NotJoined,
    terminal: none,
    may become {
        NotJoined => itself | Joined | Rewarded,
        Joined(before) => Rewarded(after): after.by == before.by,
        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,
    }
}

command! {
    /// A member of staff enrols a member. `by` is who enrols them.
    Join { by: StaffId } creates Member;

    events {
        /// The member joined.
        Joined { by: StaffId }: NotJoined => Joined { by },
    }
    errors: none,

    decide {
        NotJoined => Joined { by: command.by },
    }

    examples {
        Joined: given NotJoined, when Join { by: StaffId(2) };
    }
}

bounded_context! {
    /// The members of the tool hire, by their number.
    Members {
        members: Member by MemberId,
    }

    // Rewarding and certifying, which the ties issue into the members, are written in a part.
    parts: crate::rewards::rewards,

    actors {
        /// A member of staff, signed in: the number they signed in under.
        Staff(StaffId),
    }

    commands {
        external Join(id) creates members, sent by Staff(command.by), facts: none,
            shown by a_member_joins;
    }

    requests {
        /// Tell a member they joined.
        TellMember(MemberId), answered by nothing;
    }

    waiting {
        Member(id) {
            Joined | Rewarded => nothing;
        }
    }

    invariants: none,

    open {
        tables: members,
        questions {
            /// Whether a member joined, rewarded or not.
            spec_has_joined(members, member: MemberId);
        }
        entries {
            /// Rewards a member who joined.
            Reward(id) where match members.get(id) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            };
            /// Certifies a member who joined.
            Certify(id) where match members.get(id) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            };
        }
        stage: after a_member_joins,
        stands: match members.get(MemberId(1)) {
            Some(Joined) | Some(Rewarded) => true,
            Some(NotJoined) | None => false,
        },
    }
}

scenario! {
    /// Staff enrol member one, who is told.
    a_member_joins {
        given:   initial,
        when:    Staff(StaffId(2)) sends Join(MemberId(1)) { by: StaffId(2) },
        then:    Members { members: { MemberId(1) => Member::Joined { by: StaffId(2) } } },
        events:  [Member(MemberId(1)): Join::Joined { by: StaffId(2) }],
        outside: [TellMember(MemberId(1))],
        reply:   Done,
    }
}

verus! {

/// Whether `member` joined: stored among `members`, and not in the state Not joined.
pub open spec fn spec_has_joined(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && !(members[member] is NotJoined)
}

/// The code of `spec_has_joined`, over the members held in memory, which the port that holds the
/// members in memory answers the question with.
pub fn has_joined(members: &Table<MemberId, Member>, member: MemberId) -> (out: bool)
    ensures
        out == spec_has_joined(members@, member),
{
    match members.get(&member) {
        Some(found) => match *found {
            Member::NotJoined => false,
            Member::Joined(_) => true,
            Member::Rewarded(_) => true,
        },
        None => false,
    }
}

} // verus!
