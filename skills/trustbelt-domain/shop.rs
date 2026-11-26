//! The smallest complete TrustBelt domain: an order of a few lines, placed by a buyer for an
//! address and paid within three attempts, whose parcel is packed in the same unit of work.
//!
//! It is written in the blocks `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and
//! `scenario!`. `PlaceOrder` is proved in one step, which the block writes, and `RecordPayment`, a
//! chain, by hand in `verus!`. Its scenarios are one history, from the shop before anything
//! happened. `example/lender` is the realistic domain; read this one first.

#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of an order. Its parcel is kept under the same number.
    OrderId(u64);

    /// Who a buyer is: the number the shop signed them in under.
    BuyerId(u64);

    /// The number of an item the shop sells.
    ItemId(u64);

    /// How many of an item.
    Quantity(u16) {
        const NONE = 0;
        /// The most a quantity holds.
        const MOST = 65535;
        fn at_least_one(self) -> bool { self >= 1 }
        /// The two together, or the most a quantity holds.
        fn plus(self, other: Quantity) -> Quantity { if other <= MOST - self { self + other } else { MOST } }
    }

    /// One line of an order: an item, and how many of it.
    Line { item: ItemId, quantity: Quantity }

    /// The lines of an order.
    Lines(List<Line>, at most 10);

    /// Where the parcel goes. Stored and compared, never looked into.
    Address(Text);

    /// How many attempts to pay are left.
    Attempts(u8) {
        const THREE = 3;
        const TWO = 2;
        const ONE = 1;
        const NONE = 0;
        fn at_least_one(self) -> bool { self >= ONE }
        fn more_than_one(self) -> bool { self > ONE }
        fn count(self) -> nat { self }
        fn one_fewer(self) -> Attempts { if self > NONE { self - ONE } else { self } }
    }

    /// What the payment provider answered.
    Payment { Succeeded, Failed }
}

aggregate! {
    /// An order. A buyer places it with its lines and the address its parcel goes to, and it is
    /// paid within three attempts, or closed.
    Order {
        /// Not placed yet: the order before its first event.
        NotPlaced,
        /// Waiting for a payment from the buyer who placed it. It holds at least one line, and
        /// each line at least one of its item.
        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }
            invariant attempts.at_least_one() && !lines.is_empty() && lines.all(|line: Line| line.quantity.at_least_one())
            refuses { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                      lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }]), attempts: Attempts::THREE },
        /// Paid. Nothing more happens to it.
        Paid,
        /// Closed unpaid. Nothing more happens to it.
        Closed,
    }
    handles: PlaceOrder, RecordPayment,
    initial: NotPlaced,
    terminal: Paid | Closed,
    steps left {
        NotPlaced => 5,
        Open(order) => order.attempts.count() + 1,
    }
    may become {
        NotPlaced => itself | Open | Paid | Closed,
        Open(before) => itself(after): after.attempts <= before.attempts,
        Open => Paid | Closed,
    }
}

aggregate! {
    /// The parcel of one order.
    Parcel {
        /// Not packed yet.
        NotPacked,
        /// Packed. A parcel is packed once.
        Packed,
    }
    handles: Pack,
    initial: NotPacked,
    terminal: none,
    may become {
        NotPacked => itself | Packed,
        Packed => itself,
    }
}

command! {
    /// A buyer places an order of some lines, for an address, which may then be paid in three
    /// attempts.
    PlaceOrder { buyer: BuyerId, address: Address, lines: Lines } creates Order;

    events {
        /// The order is placed by its buyer, and waits for its first payment.
        Placed { buyer: BuyerId, address: Address, lines: Lines }: NotPlaced => Open { buyer, address, lines, attempts: Attempts::THREE },
    }
    errors {
        /// An order holds at least one line, and each line at least one of its item.
        NothingOrdered,
    }

    decide {
        NotPlaced =>
            if command.lines.is_empty() || !command.lines.all(|line: Line| line.quantity.at_least_one()) { reject NothingOrdered }
            else { Placed { buyer: command.buyer, address: command.address, lines: command.lines } },
    }

    examples {
        let place = PlaceOrder { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                                 lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) };

        Placed:                given NotPlaced, when place;
        reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place };
    }
}

command! {
    /// The payment provider's answer to one attempt to pay.
    RecordPayment { payment: Payment } changes Order;

    events {
        /// The payment succeeded; the parcel goes to the order's address, with all its items.
        Paid { address: Address, items: Quantity }: Open => Paid,
        /// The payment failed and attempts remain: another payment is asked for.
        FailedWithAttemptsLeft: Open(order) =>
            Open { buyer: order.buyer, address: order.address, lines: order.lines, attempts: order.attempts.one_fewer() },
        /// The payment failed on the last attempt.
        ClosedOnLastAttempt:    Open => Closed,
    }
    errors: none,

    decide {
        Open(order) =>
            if command.payment == Payment::Succeeded {
                Paid {
                    address: order.address,
                    items: order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| total.plus(line.quantity)),
                }
            }
            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }
            else { ClosedOnLastAttempt },
        Paid | Closed => nothing,
    }

    examples {
        let open = Open { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                          lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };

        Paid:                   given open, when RecordPayment { payment: Payment::Succeeded };
        FailedWithAttemptsLeft: given open, when RecordPayment { payment: Payment::Failed };
        ClosedOnLastAttempt:    given Open { attempts: Attempts::ONE, ..open }, when RecordPayment { payment: Payment::Failed };
    }
}

command! {
    /// Pack the parcel of a paid order.
    Pack creates Parcel;

    events {
        /// The parcel is packed.
        Packed: NotPacked => Packed,
    }
    errors: none,

    decide {
        NotPacked => Packed,
    }

    examples {
        Packed: given NotPacked, when Pack;
    }
}

bounded_context! {
    /// The shop: every order and every parcel.
    Shop {
        orders:  Order by OrderId,
        parcels: Parcel by OrderId,
    }

    actors {
        /// A signed-in buyer, who places an order.
        Buyer(BuyerId),
        /// Records the answer to each attempt to pay.
        PaymentProvider,
    }

    commands {
        external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,
            shown by an_order_is_placed_and_its_payment_asked_for;
        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
            proved by lemma_recording_a_payment_keeps_the_invariants,
            shown by a_paid_order_is_packed_in_the_same_unit_of_work;
        internal Pack(id) creates parcels;
    }

    requests {
        /// Ask for a payment of the order.
        AskPayment(OrderId), answered by RecordPayment;
        /// Ship the paid order's parcel, of so many items, to its address.
        Ship(OrderId, Address, Quantity), answered by nothing;
        /// Say that the order is closed, unpaid.
        TellClosed(OrderId), answered by nothing;
    }

    waiting {
        Order(id) {
            /// An open order waits for a payment, which the provider was asked for.
            Open => Payment(id: OrderId), asked by AskPayment(id);
        }
        Parcel(id) {
            // A packed parcel is shipped from outside, and nothing comes back.
            Packed => nothing;
        }
    }

    policies {
        Order(id) {
            PlaceOrder::Placed                     => outside AskPayment(id);
            RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);
            RecordPayment::FailedWithAttemptsLeft  => outside AskPayment(id);
            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);
        }
        Parcel(id) {
            Pack::Packed => nothing;
        }
    }

    invariants {
        /// The shop packs what is paid for and nothing else. Between the steps of a command this is
        /// broken; after the command it holds again.
        paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]
            (parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid))
            && (parcels.has(id) ==> parcels.at(id) is Packed)
            refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },
    }
}

verus! {

/// Recording a payment keeps the shop's invariants, though the step that marks the order paid
/// breaks one until the parcel is packed; and packing is never rejected, so a payment recorded is
/// never undone by its chain.
proof fn lemma_recording_a_payment_keeps_the_invariants(
    shop: Shop,
    id: OrderId,
    command: RecordPayment,
)
    requires
        shop.sound(),
    ensures
        carried(shop, Routed::External(External::RecordPayment(id, command))) matches Ok(done)
            ==> done.context.sound(),
        shop.step(Routed::External(External::RecordPayment(id, command))) is Ok ==> carried(
            shop,
            Routed::External(External::RecordPayment(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Shop as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));
    lemma_handled_in::<OrderId, RecordPayment, DomainEvent>(shop.orders, id, command);
    if shop.orders.contains_key(id) && shop.orders[id] is Open && command.payment is Succeeded {
        // The order is paid, and one command follows at once: its parcel is packed. The parcel
        // does not exist yet, because the order was not paid, so packing succeeds and nothing
        // follows it.
        let paid = shop.step(routed)->Ok_0.0;
        let pack = Internal::Pack(id, Pack);
        lemma_created_in::<OrderId, Pack, DomainEvent>(paid.parcels, id, Pack);
        lemma_quiet_command::<Shop>(paid, Routed::Internal(pack));
        lemma_one_command_follows::<Shop>(shop, routed, pack);
    } else {
        lemma_quiet_command::<Shop>(shop, routed);
    }
}

} // verus!

scenario! {
    /// A buyer places an order: it waits for its first payment, which is asked for.
    an_order_is_placed_and_its_payment_asked_for {
        let address = Address("12 Mill Lane");
        let lines   = Lines([Line { item: ItemId(3), quantity: Quantity(2) }]);
        given:   initial,
        when:    Buyer(BuyerId(1)) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines },
        then:    Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address, lines, attempts: Attempts::THREE } } },
        events:  [Order(OrderId(7)): PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],
        outside: [AskPayment(OrderId(7))],
        reply:   Waiting(Payment(OrderId(7))),
    }
}

scenario! {
    /// The payment succeeds: the order is paid, its parcel packed in the same command, and shipped.
    /// Nothing more is awaited.
    a_paid_order_is_packed_in_the_same_unit_of_work {
        given:   after an_order_is_placed_and_its_payment_asked_for,
        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        then:    Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },
        events:  [
            Order(OrderId(7)): RecordPayment::Paid { address: Address("12 Mill Lane"), items: Quantity(2) },
            Parcel(OrderId(7)): Pack::Packed,
        ],
        outside: [Ship(OrderId(7), Address("12 Mill Lane"), Quantity(2))],
        reply:   Done,
    }
}

scenario! {
    /// The payment fails with attempts left: another payment is asked for, nothing is packed,
    /// and the actor is told another payment is awaited.
    a_failed_payment_asks_again_and_packs_nothing {
        given:   after an_order_is_placed_and_its_payment_asked_for,
        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },
        then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },
        events:  [Order(OrderId(7)): RecordPayment::FailedWithAttemptsLeft],
        outside: [AskPayment(OrderId(7))],
        reply:   Waiting(Payment(OrderId(7))),
    }
}

scenario! {
    /// The second payment fails too: one attempt is left, and the last payment is asked for.
    a_second_failed_payment_leaves_one_attempt {
        given:   after a_failed_payment_asks_again_and_packs_nothing,
        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },
        then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::ONE, ..before } } },
        events:  [Order(OrderId(7)): RecordPayment::FailedWithAttemptsLeft],
        outside: [AskPayment(OrderId(7))],
        reply:   Waiting(Payment(OrderId(7))),
    }
}

scenario! {
    /// The last payment fails: the order is closed unpaid, the buyer is told, and nothing more is
    /// awaited.
    the_last_failed_payment_closes_the_order {
        given:   after a_second_failed_payment_leaves_one_attempt,
        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },
        then:    Shop { orders: { OrderId(7) => Order::Closed } },
        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],
        outside: [TellClosed(OrderId(7))],
        reply:   Done,
    }
}

scenario! {
    /// Packing is rejected because the parcel is packed already, and that rejects the payment too.
    /// No command reaches this context, which breaks the invariant that only a paid order has a
    /// parcel: it is supposed, to show the rejection.
    a_rejection_inside_the_chain_rejects_the_whole_command {
        given:    supposing Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed_and_its_payment_asked_for },
        when:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        rejected: ChainRejected,
    }
}

scenario! {
    /// Only the payment provider records a payment; a buyer who sends one is turned away.
    an_actor_without_the_permit_is_turned_away {
        when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        unauthorized,
    }
}
