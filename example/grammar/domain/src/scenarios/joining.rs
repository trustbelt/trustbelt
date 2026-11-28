//! Members join, from a hire shop where nothing happened yet, and what the frame and the
//! decision refuse.

#[cfg(verus_only)]
use crate::booking::Review;
#[cfg(verus_only)]
use crate::context::{Actor, Awaited, DomainEvent, External, Hire, Rejection, group_context};
#[cfg(verus_only)]
use crate::member::{Join, JoinError, JoinEvent, JoinedMember, Member, MemberEvent};
#[cfg(verus_only)]
use crate::values::{BookingId, Card, CardUse, MemberId, Money, Verdict};
use trustbelt_macros::scenario;

scenario! {
    /// A member joins with a card, in a hire shop where nothing happened yet; the fact walks every
    /// member, of whom there is none.
    a_member_joins_with_a_card_nobody_holds {
        given:   initial,
        when:    Staff sends Join(MemberId(1)) { card: Card(10), card_use: CardUse::Free },
        then:    Hire { members: { MemberId(1) => Member::Joined { card: Card(10) } } },
        events:  [Member(MemberId(1)): Join::Joined { card: Card(10) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A second member joins with a card no other member holds; the fact walks every member and
    /// finds another card.
    a_second_member_joins_with_another_card {
        given:   after a_member_joins_with_a_card_nobody_holds,
        when:    Staff sends Join(MemberId(2)) { card: Card(20), card_use: CardUse::Free },
        then:    Hire { members: { MemberId(2) => Member::Joined { card: Card(20) } } },
        events:  [Member(MemberId(2)): Join::Joined { card: Card(20) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A card another member holds: the fact says so, and the decision rejects the command.
    a_card_another_member_holds_is_rejected {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Join(MemberId(2)) { card: Card(10), card_use: CardUse::Taken },
        rejected: Join::CardTaken,
    }
}

scenario! {
    /// A member who joined already joins again: the frame refuses the command before any
    /// decision, since a member stands under the key it creates.
    a_member_who_joined_cannot_join_again {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Join(MemberId(1)) { card: Card(30), card_use: CardUse::Free },
        rejected: AlreadyExists,
    }
}

scenario! {
    /// A review of a booking nobody asked for: the frame refuses the command before any
    /// decision, since no booking stands under its key.
    a_review_of_no_booking_is_rejected {
        given:    after a_member_joins_with_a_card_nobody_holds,
        when:     Staff sends Review(BookingId(9)) { verdict: Verdict::Quote, price: Money(5) },
        rejected: NotFound,
    }
}
