//! The shop's store that loads on demand: what one command asks it for, and the conformance run
//! against the reference.

use on_demand::shop::{Asked, store};
use shop_conformance::{ShopModel, address, lines, reference};
use shop_domain::{Actor, BuyerId, External, OrderId, Payment, PlaceOrder, RecordPayment};
use trustbelt_application::store::CommandId;
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port;
use trustbelt_conformance::run::{Settings, run};

fn placing(number: u64) -> External {
    External::PlaceOrder(
        OrderId(number),
        PlaceOrder {
            buyer: BuyerId(1),
            address: address(),
            lines: lines(&[(1, 1)]),
        },
    )
}

/// Carrying out `RecordPayment` for one order among five asks the store for that order and its
/// parcel, each once, and for no other aggregate, and then writes the two: the chain of a paid
/// order packs its parcel in the same unit of work, and the reply reads the order it wrote. Both
/// stores reply alike.
#[test]
fn recording_a_payment_asks_for_that_order_and_its_parcel_alone() {
    let mut loading = store();
    let mut reference = reference();
    for number in 1..=5 {
        let sent = CommandId::Sent(u128::from(number));
        let buyer = Actor::Buyer(BuyerId(1));
        let expected = port::send(
            &mut reference,
            sent,
            &buyer,
            &placing(number),
            ShopModel::TRIES,
        );
        let answered = port::send(
            &mut loading,
            sent,
            &buyer,
            &placing(number),
            ShopModel::TRIES,
        );
        assert_eq!(answered, expected);
    }
    loading.rows.asked();
    let paying = External::RecordPayment(
        OrderId(3),
        RecordPayment {
            payment: Payment::Succeeded,
        },
    );
    let sent = CommandId::Sent(6);
    let expected = port::send(
        &mut reference,
        sent,
        &Actor::PaymentProvider,
        &paying,
        ShopModel::TRIES,
    );
    let answered = port::send(
        &mut loading,
        sent,
        &Actor::PaymentProvider,
        &paying,
        ShopModel::TRIES,
    );
    assert_eq!(answered, expected);
    assert_eq!(
        loading.rows.asked(),
        [
            Asked::Order(3),
            Asked::Parcel(3),
            Asked::PutOrder(3),
            Asked::PutParcel(3)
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
    if let Err(failure) = run::<ShopModel, _>(&settings(), store) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}
