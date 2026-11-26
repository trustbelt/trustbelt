//! What the domain decided of a command, told apart: rejected and why, nothing happened, or
//! something happened.

use shop_domain::{
    Actor, Address, Awaited, BuyerId, External, ItemId, Line, Lines, OrderId, Payment, PlaceOrder,
    PlaceOrderError, Quantity, RecordPayment, Rejection, ShopInMemory, ShopWorking,
};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Place, Store, Tries, answer, execute};
use trustbelt_domain::reply::Reply;
use trustbelt_domain::text::Text;

type Shop = Memory<ShopWorking<ShopInMemory>>;

const TRIES: Tries = Tries { count: 2 };
const ORDER: OrderId = OrderId(1);

fn placing(order: OrderId, quantity: u16) -> External {
    let lines = if quantity == 0 {
        Lines::EMPTY
    } else {
        Lines::EMPTY.with(Line {
            item: ItemId(1),
            quantity: Quantity(quantity),
        })
    };
    External::PlaceOrder(
        order,
        PlaceOrder {
            buyer: BuyerId(1),
            address: Address(Text::new("12 Mill Lane").expect("a short text")),
            lines,
        },
    )
}

fn paying(order: OrderId) -> External {
    External::RecordPayment(
        order,
        RecordPayment {
            payment: Payment::Succeeded,
        },
    )
}

fn sent(
    store: &mut Shop,
    number: u128,
    actor: Actor,
    routed: External,
) -> Decided<Rejection, Awaited> {
    execute(store, CommandId::Sent(number), &actor, &routed, TRIES).expect("the domain was asked")
}

#[test]
fn a_command_that_happened_says_what_its_actor_waits_for() {
    let mut store = Shop::new();
    let placed = sent(&mut store, 1, Actor::Buyer(BuyerId(1)), placing(ORDER, 2));
    assert_eq!(
        placed,
        Decided::Happened {
            awaited: Some(Awaited::Payment(ORDER))
        }
    );
    assert_eq!(placed.reply(), Reply::Waiting(Awaited::Payment(ORDER)));
    assert_eq!(store.journal.len(), 1);
    let paid = sent(&mut store, 2, Actor::PaymentProvider, paying(ORDER));
    assert_eq!(paid, Decided::Happened { awaited: None });
    assert_eq!(paid.reply(), Reply::Done);
}

#[test]
fn a_rejection_says_why_and_changes_nothing() {
    let mut store = Shop::new();
    // The command's own error, by its name.
    let empty = sent(&mut store, 1, Actor::Buyer(BuyerId(1)), placing(ORDER, 0));
    assert_eq!(
        empty,
        Decided::Rejected(Rejection::PlaceOrder(PlaceOrderError::NothingOrdered))
    );
    // The frame's refusal: no order stands under the key.
    let stray = sent(&mut store, 2, Actor::PaymentProvider, paying(OrderId(9)));
    assert_eq!(stray, Decided::Rejected(Rejection::NotFound));
    assert!(store.journal.is_empty());
    assert!(store.outbox.is_empty());
    // Kept, so that the same message sent again is told the same.
    let again = sent(&mut store, 1, Actor::Buyer(BuyerId(1)), placing(ORDER, 0));
    assert_eq!(again, empty);
}

#[test]
fn a_command_whose_step_decides_nothing_is_told_nothing_happened() {
    let mut store = Shop::new();
    sent(&mut store, 1, Actor::Buyer(BuyerId(1)), placing(ORDER, 2));
    sent(&mut store, 2, Actor::PaymentProvider, paying(ORDER));
    let (journal, outbox) = (store.journal.len(), store.outbox.len());
    // A paid order decides nothing of another payment.
    let twice = sent(&mut store, 3, Actor::PaymentProvider, paying(ORDER));
    assert_eq!(twice, Decided::Nothing { awaited: None });
    assert_eq!(twice.reply(), Reply::Done);
    assert_eq!((store.journal.len(), store.outbox.len()), (journal, outbox));
    // A command sent is kept even so; an answer that decides nothing is told and not kept, so
    // the request stays open.
    assert!(store.replied(CommandId::Sent(3)).is_some());
    let answered = answer(
        &mut store,
        Place(0),
        &Actor::PaymentProvider,
        &paying(ORDER),
        TRIES,
    );
    assert_eq!(answered, Ok(Decided::Nothing { awaited: None }));
    assert_eq!(store.replied(CommandId::Answer(Place(0))), None);
}
