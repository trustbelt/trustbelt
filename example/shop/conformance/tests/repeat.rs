//! `execute` over a store that misbehaves on purpose: what it does after a conflict. Each test
//! starts from a store where the buyer placed one order, which waits for its first payment.

use shop_conformance::{ShopModel, address, lines, reference};
use shop_domain::{
    Actor, Attempts, Awaited, BuyerId, External, Order, OrderId, Payment, PlaceOrder,
    RecordPayment, Rejection, ShopInMemory, ShopWorking,
};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port::{self, Between, Inspect, Misbehaving, Under};
use trustbelt_domain::memory::Memory;
use trustbelt_domain::store::{CommandId, Reply, Unavailable};

type Store = Misbehaving<Memory<ShopWorking<ShopInMemory>>>;

const ORDER: OrderId = OrderId(1);

/// A store where the buyer placed `ORDER`, under an identifier of its own, before any test sends
/// anything: one event in the journal and one request for the payment in the outbox.
fn placed() -> Memory<ShopWorking<ShopInMemory>> {
    let mut store = reference();
    let answer = port::send(
        &mut store,
        CommandId::Sent(1000),
        &Actor::Buyer(BuyerId(1)),
        &External::PlaceOrder(
            ORDER,
            PlaceOrder {
                buyer: BuyerId(1),
                address: address(),
                lines: lines(&[(3, 2)]),
            },
        ),
        ShopModel::TRIES,
    );
    assert_eq!(answer, Ok(Reply::Waiting(Awaited::Payment(ORDER))));
    store
}

fn paying(payment: Payment) -> External {
    External::RecordPayment(ORDER, RecordPayment { payment })
}

fn send(
    store: &mut Store,
    number: u128,
    routed: External,
) -> Result<Reply<Rejection, Awaited>, Unavailable> {
    port::send(
        store,
        CommandId::Sent(number),
        &Actor::PaymentProvider,
        &routed,
        ShopModel::TRIES,
    )
}

fn journal(store: &Store) -> usize {
    let mut count = 0;
    store.journal(&mut |_| count += 1);
    count
}

/// Nothing a program can read differs from a store where nothing was done after the order was
/// placed.
fn untouched(store: &mut Store) {
    let mut fresh = Misbehaving::new(placed());
    assert_eq!(
        ShopModel::seen(&store.whole()),
        ShopModel::seen(&fresh.whole())
    );
    assert_eq!(journal(store), journal(&fresh));
    assert_eq!(port::sent(store), port::sent(&mut fresh));
    assert_eq!(port::pending(store), port::pending(&mut fresh));
}

/// Every unit of work the store handed out ended.
fn all_ended(store: &Store) {
    assert_eq!(store.left_open(), 0, "a unit of work was left open");
}

#[test]
fn after_a_conflict_the_command_is_carried_out_again_on_what_is_then_stored() {
    let mut store = Misbehaving::new(placed());
    store.between(Between {
        under: Under::Command(CommandId::Sent(100)),
        actor: Actor::PaymentProvider,
        routed: paying(Payment::Failed),
        tries: ShopModel::TRIES,
    });
    let answer = send(&mut store, 1, paying(Payment::Failed));
    assert_eq!(answer, Ok(Reply::Waiting(Awaited::Payment(ORDER))));
    assert_eq!(store.writes(), 2, "one failed write, then the repeat");
    assert_eq!(
        store.calm(),
        Some(Ok(Reply::Waiting(Awaited::Payment(ORDER)))),
        "the command in between was carried out"
    );
    let Order::Open(open) = *store.store.held.orders.get(&ORDER).unwrap() else {
        panic!("the order is still open");
    };
    assert_eq!(
        open.attempts,
        Attempts::ONE,
        "the repeat counted the failure on top of the one in between"
    );
    assert_eq!(
        journal(&store),
        3,
        "placed, the failure in between, then the repeat"
    );
    assert_eq!(port::sent(&mut store), 3);
    assert_eq!(
        port::reply(&mut store, CommandId::Sent(1)),
        Some(Reply::Waiting(Awaited::Payment(ORDER)))
    );
    all_ended(&store);
}

#[test]
fn a_conflict_within_the_tries_is_repeated_and_the_command_written_once() {
    let mut store = Misbehaving::new(placed());
    store.conflicting(ShopModel::TRIES.count);
    let answer = send(&mut store, 1, paying(Payment::Succeeded));
    assert_eq!(answer, Ok(Reply::Done));
    assert_eq!(store.writes(), u32::from(ShopModel::TRIES.count) + 1);
    assert!(matches!(
        store.store.held.orders.get(&ORDER).unwrap(),
        Order::Paid
    ));
    assert!(store.store.held.parcels.get(&ORDER).is_some());
    assert_eq!(journal(&store), 3, "placed, then paid and packed, once");
    assert_eq!(
        port::sent(&mut store),
        2,
        "the payment asked for, then shipped once"
    );
    all_ended(&store);
}

#[test]
fn a_rejection_is_recorded_after_a_conflict_too() {
    let mut store = Misbehaving::new(placed());
    store.conflicting(1);
    let unknown = External::RecordPayment(
        OrderId(9),
        RecordPayment {
            payment: Payment::Succeeded,
        },
    );
    let answer = send(&mut store, 1, unknown);
    assert_eq!(answer, Ok(Reply::Rejected(Rejection::NotCarriedOut)));
    assert_eq!(store.writes(), 2);
    assert_eq!(
        port::reply(&mut store, CommandId::Sent(1)),
        Some(Reply::Rejected(Rejection::NotCarriedOut))
    );
    all_ended(&store);
}

#[test]
fn when_the_tries_run_out_the_answer_is_the_conflict_and_nothing_is_written() {
    let mut store = Misbehaving::new(placed());
    store.conflicting(ShopModel::TRIES.count + 1);
    let answer = send(&mut store, 1, paying(Payment::Succeeded));
    assert_eq!(answer, Err(Unavailable::Conflict));
    assert_eq!(store.writes(), u32::from(ShopModel::TRIES.count) + 1);
    assert_eq!(port::reply(&mut store, CommandId::Sent(1)), None);
    untouched(&mut store);
    all_ended(&store);
}

#[test]
fn when_the_tries_run_out_on_a_rejection_the_answer_is_the_conflict() {
    let mut store = Misbehaving::new(placed());
    store.conflicting(ShopModel::TRIES.count + 1);
    let unknown = External::RecordPayment(
        OrderId(9),
        RecordPayment {
            payment: Payment::Succeeded,
        },
    );
    assert_eq!(send(&mut store, 1, unknown), Err(Unavailable::Conflict));
    assert_eq!(port::reply(&mut store, CommandId::Sent(1)), None);
    untouched(&mut store);
    all_ended(&store);
}

#[test]
fn an_actor_without_the_permit_is_turned_away_before_any_write() {
    let mut store = Misbehaving::new(placed());
    store.conflicting(1);
    let answer = port::send(
        &mut store,
        CommandId::Sent(1),
        &Actor::Buyer(BuyerId(1)),
        &paying(Payment::Succeeded),
        ShopModel::TRIES,
    );
    assert_eq!(answer, Err(Unavailable::NotPermitted));
    assert_eq!(store.writes(), 0);
    assert_eq!(store.attempts(), 0, "no unit of work was opened");
    untouched(&mut store);
}
