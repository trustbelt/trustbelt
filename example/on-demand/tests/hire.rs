//! The tool hire's store that loads on demand: the question of `Join` answered from the store's
//! index of cards, and the conformance run against the reference.

use grammar_domain::context::{Actor, External};
use grammar_domain::member::Join;
use grammar_domain::values::{Card, CardUse, MemberId};
use on_demand::hire::{Asked, HireModel, reference, store};
use trustbelt_application::store::{CommandId, Unavailable};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port;
use trustbelt_conformance::run::{Settings, run};

fn joining(number: u64, card: u64, card_use: CardUse) -> External {
    External::Join(
        MemberId(number),
        Join {
            card: Card(card),
            card_use,
        },
    )
}

/// `Join` says whether some member holds the card, a walk of every member in the domain. The store
/// answers the port's question from its index of the cards and reads no member for it: the only
/// member read is the one a joining member is created under, which a creation reads to find its
/// key free. A fact found untrue reads no member at all. Both stores answer alike.
#[test]
fn a_card_held_is_answered_from_the_index_with_no_member_read() {
    let mut loading = store();
    let mut reference = reference();
    let mut send = |number: u128, routed: External| {
        let id = CommandId::Sent(number);
        let expected = port::send(&mut reference, id, &Actor::Staff, &routed, HireModel::TRIES);
        let answered = port::send(&mut loading, id, &Actor::Staff, &routed, HireModel::TRIES);
        assert_eq!(answered, expected);
        (answered, loading.rows.asked())
    };
    let (_, asked) = send(1, joining(1, 10, CardUse::Free));
    assert_eq!(
        asked,
        [
            Asked::JoinAnyMember(10),
            Asked::Member(1),
            Asked::PutMember(1)
        ]
    );
    // The card is held: saying it is free is untrue, and the store reads no member to say so.
    let (answered, asked) = send(2, joining(2, 10, CardUse::Free));
    assert_eq!(answered, Err(Unavailable::Untrue));
    assert_eq!(asked, [Asked::JoinAnyMember(10)]);
    // Saying it is taken is true, and the decision rejects the second member.
    let (answered, asked) = send(3, joining(2, 10, CardUse::Taken));
    assert!(answered.is_ok());
    assert_eq!(asked, [Asked::JoinAnyMember(10), Asked::Member(2)]);
    // Another card is free.
    let (_, asked) = send(4, joining(2, 11, CardUse::Free));
    assert_eq!(
        asked,
        [
            Asked::JoinAnyMember(11),
            Asked::Member(2),
            Asked::PutMember(2)
        ]
    );
}

fn settings() -> Settings {
    Settings {
        seeds: 0..4,
        cases: 64,
        length: 1..=40,
    }
}

/// The run finds every answer, every aggregate and everything else the same as the reference's.
#[test]
fn the_store_that_loads_on_demand_conforms_to_the_reference() {
    if let Err(failure) = run::<HireModel, _>(&settings(), store) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}
