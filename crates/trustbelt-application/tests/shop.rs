//! The skeleton over the shop and the reference store: a command, its repeat, the outbox by
//! place, an answer told and not kept, and delivery.

use shop_domain::{
    Actor, Address, Awaited, BuyerId, External, ItemId, Line, Lines, OrderId, Payment, PlaceOrder,
    Quantity, RecordPayment, Request, ShopInMemory, ShopWorking,
};
use trustbelt_application::application::{
    Asked, Delivery, Outside, Said, deliver_at, deliver_next,
};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{
    CommandId, Decided, Outgoing, Place, Sent, Store, Tries, Unavailable, answer, execute,
};
use trustbelt_domain::policy::Deferral;
use trustbelt_domain::text::Text;

type Shop = Memory<ShopWorking<ShopInMemory>>;

const TRIES: Tries = Tries { count: 2 };
const ORDER: OrderId = OrderId(1);

fn placing(lines: &[(u64, u16)]) -> External {
    let lines = lines.iter().fold(Lines::EMPTY, |lines, &(item, quantity)| {
        lines.with(Line {
            item: ItemId(item),
            quantity: Quantity(quantity),
        })
    });
    External::PlaceOrder(
        ORDER,
        PlaceOrder {
            buyer: BuyerId(1),
            address: Address(Text::new("12 Mill Lane").expect("a short text")),
            lines,
        },
    )
}

fn paying(payment: Payment) -> External {
    External::RecordPayment(ORDER, RecordPayment { payment })
}

/// The shop where the buyer placed `ORDER`: one request for its payment, at place 0.
fn placed() -> Shop {
    let mut store = Shop::new();
    let reply = execute(
        &mut store,
        CommandId::Sent(1),
        &Actor::Buyer(BuyerId(1)),
        &placing(&[(1, 2)]),
        TRIES,
    );
    assert_eq!(
        reply,
        Ok(Decided::Happened {
            awaited: Some(Awaited::Payment(ORDER))
        })
    );
    store
}

#[test]
fn a_command_sent_again_gets_the_reply_it_got_and_writes_nothing() {
    let mut store = placed();
    let again = execute(
        &mut store,
        CommandId::Sent(1),
        &Actor::Buyer(BuyerId(1)),
        &placing(&[(1, 2)]),
        TRIES,
    );
    assert_eq!(
        again,
        Ok(Decided::Happened {
            awaited: Some(Awaited::Payment(ORDER))
        })
    );
    assert_eq!(store.journal.len(), 1);
    assert_eq!(store.outbox.len(), 1);
    let other = execute(
        &mut store,
        CommandId::Sent(1),
        &Actor::Buyer(BuyerId(1)),
        &placing(&[(2, 1)]),
        TRIES,
    );
    assert_eq!(other, Err(Unavailable::IdentifierTaken));
}

#[test]
fn an_actor_may_not_send_under_a_place() {
    let mut store = placed();
    for id in [CommandId::Answer(Place(0)), CommandId::Later(Place(0))] {
        let sent = execute(
            &mut store,
            id,
            &Actor::PaymentProvider,
            &paying(Payment::Succeeded),
            TRIES,
        );
        assert_eq!(sent, Err(Unavailable::ReservedForAnswers));
    }
}

#[test]
fn an_answer_that_changed_something_is_kept_under_its_place() {
    let mut store = placed();
    // A buyer is not the payment provider: turned away before anything is read.
    let wrong = answer(
        &mut store,
        Place(0),
        &Actor::Buyer(BuyerId(1)),
        &paying(Payment::Succeeded),
        TRIES,
    );
    assert_eq!(wrong, Err(Unavailable::NotPermitted));
    let failed = answer(
        &mut store,
        Place(0),
        &Actor::PaymentProvider,
        &paying(Payment::Failed),
        TRIES,
    );
    assert!(failed.is_ok());
    let kept_after_failure = store.replied(CommandId::Answer(Place(0))).is_some();
    let paid = answer(
        &mut store,
        Place(0),
        &Actor::PaymentProvider,
        &paying(Payment::Succeeded),
        TRIES,
    );
    // A failed payment changes the order (it counts the attempt), so it is kept, and the
    // succeeded one that follows under the same place is another command.
    assert!(kept_after_failure);
    assert_eq!(paid, Err(Unavailable::IdentifierTaken));
    let nowhere = answer(
        &mut store,
        Place(7),
        &Actor::PaymentProvider,
        &paying(Payment::Succeeded),
        TRIES,
    );
    assert_eq!(nowhere, Err(Unavailable::NoRequest));
}

#[test]
fn an_answer_to_an_order_never_placed_is_not_kept() {
    let mut store = placed();
    // The answer at place 0 names another order, which was never placed: the domain rejects it,
    // and nothing is kept under the place, so the right answer still goes through.
    let stray = answer(
        &mut store,
        Place(0),
        &Actor::PaymentProvider,
        &External::RecordPayment(
            OrderId(9),
            RecordPayment {
                payment: Payment::Succeeded,
            },
        ),
        TRIES,
    );
    assert!(matches!(stray, Ok(Decided::Rejected(_))));
    assert_eq!(store.replied(CommandId::Answer(Place(0))), None);
    let paid = answer(
        &mut store,
        Place(0),
        &Actor::PaymentProvider,
        &paying(Payment::Succeeded),
        TRIES,
    );
    assert!(matches!(paid, Ok(Decided::Happened { .. })));
    assert!(store.replied(CommandId::Answer(Place(0))).is_some());
}

/// What the payment provider says: the payment, for the order of the request it is handed.
struct Paying {
    order: OrderId,
    payment: Payment,
}

impl Said<ShopWorking<ShopInMemory>> for Paying {
    fn says(&self, routed: &External) -> bool {
        *routed
            == External::RecordPayment(
                self.order,
                RecordPayment {
                    payment: self.payment,
                },
            )
    }

    fn unread(&self) -> External {
        External::RecordPayment(
            self.order,
            RecordPayment {
                payment: self.payment,
            },
        )
    }

    fn complete(&self, _working: &mut ShopWorking<ShopInMemory>) -> External {
        self.unread()
    }
}

/// The payment provider, which answers at once, and records what it was handed.
struct Provider {
    handed: Vec<Place>,
    answer: Option<Payment>,
}

impl Outside<ShopWorking<ShopInMemory>> for Provider {
    type Answer = Paying;

    fn hand(&mut self, place: Place, request: &Request) -> Asked<Actor, Paying> {
        self.handed.push(place);
        match (*request, self.answer) {
            (Request::AskPayment(order), Some(payment)) => Asked::Answered {
                by: Actor::PaymentProvider,
                said: Paying { order, payment },
            },
            (Request::AskPayment(_), None) => Asked::NotNow,
            (Request::Ship(..) | Request::TellClosed(_), Some(_) | None) => Asked::Taken,
        }
    }

    fn sends_later(&mut self, _place: Place, _command: &External, _why: Deferral) -> Actor {
        Actor::PaymentProvider
    }
}

#[test]
fn delivery_is_by_place_and_the_next_is_one_not_delivered() {
    let mut store = placed();
    assert!(matches!(store.entry(Place(0)), Some(Outgoing::Request(_))));
    let mut provider = Provider {
        handed: Vec::new(),
        answer: None,
    };
    assert_eq!(
        deliver_next(&mut store, &mut provider, TRIES),
        Delivery::NotNow { place: Place(0) }
    );
    assert_eq!(store.undelivered(), Some(Place(0)));
    provider.answer = Some(Payment::Succeeded);
    let delivered = deliver_at(&mut store, &mut provider, Place(0), TRIES);
    assert!(matches!(
        delivered,
        Delivery::Answered {
            place: Place(0),
            outcome: Ok(_)
        }
    ));
    assert_eq!(store.outbox[0].sent, Sent::Delivered);
    // Delivered again, by place: the answer is kept, so the provider is not asked again.
    assert_eq!(
        deliver_at(&mut store, &mut provider, Place(0), TRIES),
        Delivery::AlreadyAnswered { place: Place(0) }
    );
    assert_eq!(provider.handed, vec![Place(0), Place(0)]);
    assert_eq!(
        deliver_at(&mut store, &mut provider, Place(5), TRIES),
        Delivery::Idle
    );
}
