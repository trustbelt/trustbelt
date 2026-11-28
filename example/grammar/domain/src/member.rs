//! A member of the hire shop: joining, a reward, a certificate, and what the other proofs read
//! of members.

#[cfg(verus_only)]
use crate::values::MemberId;
use crate::values::{Card, CardUse};
use trustbelt_macros::{aggregate, command};
use vstd::prelude::*;

aggregate! {
    /// A member of the hire shop.
    Member {
        /// Not a member yet.
        NotJoined,
        /// A member, with the card they joined with.
        Joined { card: Card },
        /// Rewarded for a first collection.
        Rewarded { card: Card },
    }
    handles: Join, Reward, Certify,
    initial: NotJoined,
    terminal: none,
    may become {
        NotJoined => itself | Joined | Rewarded,
        Joined(before) => Rewarded(after): after.card == before.card,
        Joined(before) | Rewarded(before) => itself(after): after.card == before.card,
    }
}

command! {
    /// Join with a card, carrying whether some member already holds it.
    Join { card: Card, card_use: CardUse from facts } creates Member;

    events {
        /// The member joined with their card.
        Joined { card: Card }: NotJoined => Joined { card },
    }
    errors {
        /// Another member holds the card.
        CardTaken,
    }

    decide {
        NotJoined =>
            if command.card_use == CardUse::Taken { reject CardTaken }
            else { Joined { card: command.card } },
    }

    examples {
        Joined:           given NotJoined, when Join { card: Card(10), card_use: CardUse::Free };
        reject CardTaken: given NotJoined, when Join { card: Card(10), card_use: CardUse::Taken };
    }
}

command! {
    /// Reward a member for a first collection.
    Reward changes Member;

    events {
        /// The member is rewarded, and keeps their card.
        Rewarded: Joined(member) => Rewarded { card: member.card },
    }
    errors {
        /// A member is rewarded once; a later collection tries and is rejected.
        AlreadyRewarded,
    }

    decide {
        Joined => Rewarded,
        Rewarded => reject AlreadyRewarded,
    }

    examples {
        Rewarded:               given Joined { card: Card(10) }, when Reward;
        reject AlreadyRewarded: given Rewarded { card: Card(10) }, when Reward;
    }
}

command! {
    /// Certify a member who took the safety course: a member who joined is rewarded, and one
    /// rewarded before stays as they are.
    Certify changes Member;

    events {
        /// The member is rewarded for the course, and keeps their card.
        Certified: Joined(member) => Rewarded { card: member.card },
    }
    errors: none,

    decide {
        Joined => Certified,
        Rewarded => nothing,
    }

    examples {
        Certified: given Joined { card: Card(10) }, when Certify;
    }
}

verus! {

/// Whether `member` is a member who joined: stored among `members`, and not in the state Not
/// joined.
pub open spec fn is_member(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && !(members[member] is NotJoined)
}

/// A member who joined stays one when the members change only by a new one, or by a member who
/// joined being rewarded.
pub proof fn lemma_members_stay(before: Map<MemberId, Member>, after: Map<MemberId, Member>)
    requires
        forall|member: MemberId| #[trigger]
            before.contains_key(member) ==> after.contains_key(member) && (!(
            before[member] is NotJoined) ==> !(after[member] is NotJoined)),
    ensures
        forall|member: MemberId| is_member(before, member) ==> #[trigger] is_member(after, member),
{
}

/// Whether `member` is a member rewarded: stored among `members`, in the state Rewarded.
pub open spec fn is_rewarded(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && members[member] is Rewarded
}

} // verus!
