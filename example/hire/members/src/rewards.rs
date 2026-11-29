//! Rewarding and certifying a member: the entries the bookings and the safety course issue into
//! the members, at once, in the same unit of work as their own command.

#[cfg(verus_only)]
use crate::JoinedMember;
use crate::{Member, MemberEvent, RewardedMember};
#[cfg(verus_only)]
use hire_values::StaffId;
use trustbelt_macros::{bounded_context, command};

command! {
    /// Rewards a member for a booking collected: one who joined is rewarded, and one rewarded
    /// before stays so.
    Reward changes Member;

    events {
        /// The member is rewarded.
        Rewarded: Joined(member) => Rewarded { by: member.by },
        /// The member was rewarded before, and stays so.
        Kept: Rewarded(member) => Rewarded { by: member.by },
    }
    errors: none,

    decide {
        Joined => Rewarded,
        Rewarded => Kept,
    }

    examples {
        Rewarded: given Joined { by: StaffId(2) }, when Reward;
        Kept:     given Rewarded { by: StaffId(2) }, when Reward;
    }
}

command! {
    /// Certifies a member who finished the safety course: one who joined is rewarded for it, and
    /// one rewarded before stays as they are.
    Certify changes Member;

    events {
        /// The member is certified, and rewarded for it.
        Certified: Joined(member) => Rewarded { by: member.by },
    }
    errors: none,

    decide {
        Joined => Certified,
        Rewarded => nothing,
    }

    examples {
        Certified: given Joined { by: StaffId(2) }, when Certify;
    }
}

bounded_context! {
    /// What the members do when the bookings reward a member or the safety course certifies one,
    /// and the policies of a member's events.
    part rewards of Members;

    commands {
        internal Reward(id) on members;
        internal Certify(id) on members;
    }

    policies {
        Member(id) {
            Join::Joined => outside TellMember(id);
            Reward::Rewarded => nothing;
            Reward::Kept => nothing;
            Certify::Certified => nothing;
        }
    }
}
