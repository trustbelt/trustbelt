//! A command the domain puts off goes through the outbox and is sent by the same step of delivery
//! as a request, under the identifier of its place.

use grammar_domain::booking::{Accept, Ask, Collect, Review};
use grammar_domain::context::{Actor, External, HireInMemory, HireWorking, Request};
use grammar_domain::member::Join;
use grammar_domain::till::{Open, Settle};
use grammar_domain::values::{
    BookingId, Card, CardUse, Day, MemberId, Membership, Money, TillId, Verdict,
};
use trustbelt_application::application::{Asked, Delivery, Outside, Said, deliver_at};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{
    CommandId, Decided, Outgoing, Place, Sent, Store as _, Tries, Unavailable, execute,
};
use trustbelt_domain::policy::Deferral;

type Store = Memory<HireWorking<HireInMemory>>;

const TRIES: Tries = Tries { count: 1 };

/// Nothing answers at once; a command put off is sent by the shop's own system.
struct Shop;

struct Nothing;

impl Said<HireWorking<HireInMemory>> for Nothing {
    fn says(&self, _routed: &External) -> bool {
        false
    }

    fn unread(&self) -> External {
        External::Open(TillId(0), Open)
    }

    fn complete(&self, _working: &mut HireWorking<HireInMemory>) -> External {
        self.unread()
    }
}

impl Outside<HireWorking<HireInMemory>> for Shop {
    type Answer = Nothing;

    fn hand(&mut self, _place: Place, _request: &Request) -> Asked<Actor, Nothing> {
        Asked::Taken
    }

    fn sends_later(&mut self, _place: Place, _command: &External, _why: Deferral) -> Actor {
        Actor::System
    }
}

fn sent(store: &mut Store, number: u128, actor: Actor, routed: External) {
    let outcome = execute(store, CommandId::Sent(number), &actor, &routed, TRIES);
    assert!(
        matches!(outcome, Ok(Decided::Happened { .. })),
        "{routed:?} came to {outcome:?}"
    );
}

#[test]
fn a_settlement_put_off_is_sent_by_delivery() {
    let mut store = Store::new();
    let member = MemberId(1);
    let booking = BookingId(1);
    sent(
        &mut store,
        1,
        Actor::Staff,
        External::Join(
            member,
            Join {
                card: Card(10),
                card_use: CardUse::Free,
            },
        ),
    );
    sent(
        &mut store,
        2,
        Actor::Customer(member),
        External::Ask(
            booking,
            Ask {
                member,
                today: Day(1),
                membership: Membership::Member,
            },
        ),
    );
    sent(
        &mut store,
        3,
        Actor::Staff,
        External::Review(
            booking,
            Review {
                verdict: Verdict::Quote,
                price: Money(5),
            },
        ),
    );
    sent(
        &mut store,
        4,
        Actor::Customer(member),
        External::Accept(
            booking,
            Accept {
                member,
                today: Day(2),
            },
        ),
    );
    sent(
        &mut store,
        5,
        Actor::Staff,
        External::Collect(booking, Collect),
    );
    sent(&mut store, 6, Actor::Staff, External::Open(TillId(1), Open));
    let later = (0..store.outbox.len())
        .map(|index| Place(index as u64))
        .find(|place| matches!(store.entry(*place), Some(Outgoing::Later(..))))
        .expect("the collection put its settlement off");
    assert!(matches!(
        store.entry(later),
        Some(Outgoing::Later(
            External::Settle(TillId(1), Settle { amount: Money(5) }),
            Deferral::HotAggregate
        ))
    ));
    let delivered = deliver_at(&mut store, &mut Shop, later, TRIES);
    assert_eq!(
        delivered,
        Delivery::Sent {
            place: later,
            outcome: Ok(Decided::Happened { awaited: None })
        }
    );
    assert_eq!(
        store.at(later).map(|entry| entry.sent),
        Some(Sent::Delivered)
    );
    // Delivered twice, it is one command: the reply kept under its place.
    let again = deliver_at(&mut store, &mut Shop, later, TRIES);
    assert_eq!(
        again,
        Delivery::Sent {
            place: later,
            outcome: Ok(Decided::Happened { awaited: None })
        }
    );
    assert_eq!(
        execute(
            &mut store,
            CommandId::Later(later),
            &Actor::System,
            &External::Open(TillId(2), Open),
            TRIES
        ),
        Err(Unavailable::ReservedForAnswers)
    );
}
