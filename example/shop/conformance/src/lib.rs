//! The shop as the conformance run sees it: how its aggregates are compared, how its commands are
//! drawn, and what must happen in a run.
//!
//! Every run starts from the shop before anything happened, as the shop's scenarios do. Two buyers
//! place orders numbered 1 to 4, and the payment provider answers for the same numbers, so an
//! order is sometimes paid for before it is placed, and sometimes placed twice. A buyer is
//! sometimes another than the one the command names, and is turned away. An order holds up to
//! three lines of up to two of an item, so that some orders hold nothing, or a line of none, and
//! are rejected.

use proptest::prelude::Just;
use proptest::prop_oneof;
use proptest::strategy::{BoxedStrategy, Strategy};
use shop_domain::{
    Actor, Address, Awaited, BuyerId, DomainEvent, External, ItemId, Line, Lines, OrderId, Payment,
    PlaceOrder, Quantity, RecordPayment, Rejection, Request, Shop, ShopInMemory, ShopWorking,
};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::Tries;
use trustbelt_conformance::model::{Call, Model, Unreachable};
use trustbelt_domain::text::Text;

/// The shop's model for the conformance run.
pub struct ShopModel;

/// The store every run starts from: nothing happened yet.
pub fn reference() -> Memory<ShopWorking<ShopInMemory>> {
    Memory::new()
}

fn payment() -> impl Strategy<Value = Payment> {
    prop_oneof![
        2 => Just(Payment::Succeeded),
        3 => Just(Payment::Failed),
    ]
}

/// One of the two buyers.
fn buyer() -> impl Strategy<Value = BuyerId> {
    (1_u64..=2).prop_map(BuyerId)
}

/// Where every order of a run goes.
pub fn address() -> Address {
    Address(Text::new("12 Mill Lane").expect("a short text"))
}

/// The lines of an order, each an item and how many of it, in the order given.
pub fn lines(given: &[(u64, u16)]) -> Lines {
    given.iter().fold(Lines::EMPTY, |lines, &(item, quantity)| {
        lines.with(Line {
            item: ItemId(item),
            quantity: Quantity(quantity),
        })
    })
}

/// Up to three lines, mostly of at least one of each item; sometimes none, or a line of none.
fn some_lines() -> impl Strategy<Value = Lines> {
    proptest::collection::vec(
        (1_u64..=3, prop_oneof![1 => Just(0_u16), 6 => 1_u16..=2]),
        0..=3,
    )
    .prop_map(|given| lines(&given))
}

/// Mostly the actor who holds the permit for the command, sometimes another: either buyer among
/// them.
fn actor(right: Actor) -> impl Strategy<Value = Actor> {
    prop_oneof![
        8 => Just(right),
        1 => buyer().prop_map(Actor::Buyer),
        1 => Just(Actor::PaymentProvider),
    ]
}

impl Model for ShopModel {
    type Context = Shop;
    type Working = ShopWorking<ShopInMemory>;
    type External = External;
    type Actor = Actor;
    type DomainEvent = DomainEvent;
    type Request = Request;
    type Rejection = Rejection;
    type Waiting = Awaited;
    type Seen = Vec<String>;
    type Plan = ();

    const TRIES: Tries = Tries { count: 2 };

    const ACTORS: &'static [Actor] = &[
        Actor::Buyer(BuyerId(1)),
        Actor::Buyer(BuyerId(2)),
        Actor::PaymentProvider,
    ];

    const KINDS: &'static [&'static str] = &["PlaceOrder", "RecordPayment"];

    const UNREACHABLE: &'static [Unreachable] = &[
        Unreachable {
            what: "turned away: untrue",
            why: "no command of the shop carries a fact (`Shop::truthful` is true)",
        },
        Unreachable {
            what: "untrue on a repeat",
            why: "no command of the shop carries a fact (`Shop::truthful` is true)",
        },
    ];

    fn reference() -> Memory<ShopWorking<ShopInMemory>> {
        reference()
    }

    fn seen(held: &ShopInMemory) -> Vec<String> {
        let mut seen = Vec::new();
        let mut orders = held.orders.keys();
        orders.sort_by_key(|id| id.0);
        for id in orders {
            seen.push(format!("order {}: {:?}", id.0, held.orders.get(&id)));
        }
        let mut parcels = held.parcels.keys();
        parcels.sort_by_key(|id| id.0);
        for id in parcels {
            seen.push(format!("parcel {}: {:?}", id.0, held.parcels.get(&id)));
        }
        seen
    }

    fn plan() {}

    fn draw((): &()) -> BoxedStrategy<Call<Actor, External>> {
        prop_oneof![
            1 => (1_u64..=4, buyer(), some_lines())
                .prop_flat_map(|(number, buyer, lines)| {
                    actor(Actor::Buyer(buyer)).prop_map(move |actor| Call {
                        actor,
                        routed: External::PlaceOrder(
                            OrderId(number),
                            PlaceOrder { buyer, address: address(), lines },
                        ),
                    })
                }),
            3 => (1_u64..=4, payment(), actor(Actor::PaymentProvider)).prop_map(
                |(number, payment, actor)| Call {
                    actor,
                    routed: External::RecordPayment(OrderId(number), RecordPayment { payment }),
                }
            ),
        ]
        .boxed()
    }

    fn planned((): &mut (), _: &Call<Actor, External>) {}

    fn answers(request: &Request) -> Vec<Call<Actor, External>> {
        match *request {
            Request::AskPayment(id) => [Payment::Succeeded, Payment::Failed, Payment::Failed]
                .into_iter()
                .map(|payment| Call {
                    actor: Actor::PaymentProvider,
                    routed: External::RecordPayment(id, RecordPayment { payment }),
                })
                .collect(),
            Request::Ship(_, _, _) | Request::TellClosed(_) => Vec::new(),
        }
    }

    fn kind(routed: &External) -> &'static str {
        match routed {
            External::PlaceOrder(_, _) => "PlaceOrder",
            External::RecordPayment(_, _) => "RecordPayment",
        }
    }
}
