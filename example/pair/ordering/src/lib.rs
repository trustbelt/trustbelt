//! Ordering, one of two bounded contexts: a customer places an order for a sum, ordering asks
//! billing to charge it, and billing's answer pays the order, which is then dispatched in the same
//! unit of work, or cancels it.
//!
//! It shares with billing the values of `pair-values` and nothing else. What it wants of billing
//! leaves as a request (`AskCharge`), and billing's answer arrives as a command of its own
//! (`RecordCharge`), sent by the system that delivers it, which the request names after `answered
//! by`. That delivery is not built, and nothing is proved of the two contexts together: each is
//! proved alone.

use pair_values::{CustomerId, Money, OrderId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// What billing answered to the request to charge an order.
    Answer { Charged, Declined }
}

aggregate! {
    /// An order. A customer places it for a sum, and it waits for billing to charge it.
    Order {
        /// Not placed yet: the order before its first event.
        NotPlaced,
        /// Placed, and waiting for billing's answer to the request to charge it. Its sum is more
        /// than nothing.
        AwaitingCharge { customer: CustomerId, amount: Money }
            invariant amount > Money::NOTHING
            refuses { customer: CustomerId(1), amount: Money::NOTHING },
        /// Charged: the order goes ahead. Nothing more happens to it.
        Paid,
        /// Billing declined the charge, and the order is cancelled. Nothing more happens to it.
        Cancelled,
    }
    handles: PlaceOrder, RecordCharge,
    initial: NotPlaced,
    terminal: Paid | Cancelled,
    steps left {
        NotPlaced => 2,
        AwaitingCharge => 1,
    }
    may become {
        NotPlaced => itself | AwaitingCharge | Paid | Cancelled,
        AwaitingCharge => itself | Paid | Cancelled,
    }
}

aggregate! {
    /// The delivery of one paid order, kept under the order's number.
    Delivery {
        /// Not dispatched yet.
        NotDispatched,
        /// Dispatched. A delivery is dispatched once.
        Dispatched,
    }
    handles: Dispatch,
    initial: NotDispatched,
    terminal: none,
    may become {
        NotDispatched => itself | Dispatched,
        Dispatched => itself,
    }
}

command! {
    /// A customer places an order for a sum, which billing is then asked to charge.
    PlaceOrder { customer: CustomerId, amount: Money } creates Order;

    events {
        /// The order is placed, and waits for billing to charge it.
        Placed { customer: CustomerId, amount: Money }: NotPlaced => AwaitingCharge { customer, amount },
    }
    errors {
        /// An order is for more than nothing.
        NothingToCharge,
    }

    decide {
        NotPlaced =>
            if command.amount > Money::NOTHING { Placed { customer: command.customer, amount: command.amount } }
            else { reject NothingToCharge },
    }

    examples {
        Placed:                 given NotPlaced, when PlaceOrder { customer: CustomerId(1), amount: Money(2500) };
        reject NothingToCharge: given NotPlaced, when PlaceOrder { customer: CustomerId(1), amount: Money::NOTHING };
    }
}

command! {
    /// Billing's answer to the request to charge an order.
    RecordCharge { answer: Answer } changes Order;

    events {
        /// Billing charged the order: it is paid.
        Paid: AwaitingCharge => Paid,
        /// Billing declined the charge: the order is cancelled.
        Cancelled: AwaitingCharge => Cancelled,
    }
    errors: none,

    decide {
        AwaitingCharge =>
            if command.answer == Answer::Charged { Paid }
            else { Cancelled },
        Paid | Cancelled => nothing,
    }

    examples {
        Paid:      given AwaitingCharge { customer: CustomerId(1), amount: Money(2500) }, when RecordCharge { answer: Answer::Charged };
        Cancelled: given AwaitingCharge { customer: CustomerId(1), amount: Money(2500) }, when RecordCharge { answer: Answer::Declined };
    }
}

command! {
    /// Dispatch a paid order.
    Dispatch creates Delivery;

    events {
        /// The order is dispatched.
        Dispatched: NotDispatched => Dispatched,
    }
    errors: none,

    decide {
        NotDispatched => Dispatched,
    }

    examples {
        Dispatched: given NotDispatched, when Dispatch;
    }
}

bounded_context! {
    /// Ordering: every order of the business.
    Ordering {
        orders:     Order by OrderId,
        deliveries: Delivery by OrderId,
    }

    actors {
        /// A signed-in customer, who places an order.
        Customer(CustomerId),
        /// The system that delivers billing's answer to a request to charge an order.
        Billing,
    }

    commands {
        external PlaceOrder(id) creates orders, sent by Customer(command.customer), facts: none,
            shown by an_order_is_placed_and_billing_asked_to_charge_it;
        external RecordCharge(id) on orders, sent by Billing, facts: none,
            proved by lemma_recording_a_charge_keeps_the_invariants,
            shown by a_charged_order_is_paid;
        internal Dispatch(id) creates deliveries;
    }

    requests {
        /// Ask billing to charge the customer the sum of the order.
        AskCharge(OrderId, CustomerId, Money), answered by RecordCharge;
        /// Tell the customer that the order is cancelled, since billing declined the charge.
        TellCancelled(OrderId), answered by nothing;
    }

    waiting {
        Order(id) {
            /// A placed order waits for billing's answer, which billing was asked for.
            AwaitingCharge(order) => Charge(id: OrderId), asked by AskCharge(id, order.customer, order.amount);
        }
        Delivery(id) {
            Dispatched => nothing;
        }
    }

    policies {
        Order(id) {
            PlaceOrder::Placed { customer, amount } => outside AskCharge(id, customer, amount);
            RecordCharge::Paid                      => now Dispatch(id);
            RecordCharge::Cancelled                 => outside TellCancelled(id);
        }
        Delivery(id) {
            Dispatch::Dispatched => nothing;
        }
    }

    invariants {
        /// A delivery stands only under an order paid, so a charge recorded never meets a delivery
        /// of its order, and the dispatch at once is never rejected.
        deliveries_are_of_paid_orders: forall |id: OrderId| #![trigger deliveries.has(id)]
            deliveries.has(id) ==> orders.has(id) && orders.at(id) is Paid
            refuses { deliveries: { OrderId(1) => Delivery::Dispatched }, rest: empty },
    }
}

verus! {

/// Recording billing's answer keeps ordering's invariants. When the order is paid, one command
/// follows at once: its delivery is dispatched, and nothing follows that. No delivery stands
/// under an order not yet paid, so the dispatch is never rejected.
proof fn lemma_recording_a_charge_keeps_the_invariants(
    ordering: Ordering,
    id: OrderId,
    command: RecordCharge,
)
    requires
        ordering.sound(),
    ensures
        carried(ordering, Routed::External(External::RecordCharge(id, command))) matches Ok(done)
            ==> done.context.sound(),
        ordering.step(Routed::External(External::RecordCharge(id, command))) is Ok ==> carried(
            ordering,
            Routed::External(External::RecordCharge(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Ordering as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::RecordCharge(id, command));
    lemma_handled_in::<OrderId, RecordCharge, DomainEvent>(ordering.orders, id, command);
    if ordering.orders.contains_key(id) && ordering.orders[id] is AwaitingCharge
        && command.answer is Charged {
        let paid = ordering.step(routed)->Ok_0.0;
        let dispatch = Internal::Dispatch(id, Dispatch);
        lemma_created_in::<OrderId, Dispatch, DomainEvent>(paid.deliveries, id, Dispatch);
        lemma_quiet_command::<Ordering>(paid, Routed::Internal(dispatch));
        lemma_one_command_follows::<Ordering>(ordering, routed, dispatch);
    } else {
        lemma_quiet_command::<Ordering>(ordering, routed);
    }
}

} // verus!

scenario! {
    /// A customer places an order: it waits for billing's answer, and billing is asked to charge it.
    an_order_is_placed_and_billing_asked_to_charge_it {
        given:   initial,
        when:    Customer(CustomerId(1)) sends PlaceOrder(OrderId(7)) { customer: CustomerId(1), amount: Money(2500) },
        then:    Ordering { orders: { OrderId(7) => Order::AwaitingCharge { customer: CustomerId(1), amount: Money(2500) } } },
        events:  [Order(OrderId(7)): PlaceOrder::Placed { customer: CustomerId(1), amount: Money(2500) }],
        outside: [AskCharge(OrderId(7), CustomerId(1), Money(2500))],
        reply:   Waiting(Charge(OrderId(7))),
    }
}

scenario! {
    /// Billing charged the order: it is paid and dispatched in the same unit of work, and nothing
    /// more is awaited.
    a_charged_order_is_paid {
        given:   after an_order_is_placed_and_billing_asked_to_charge_it,
        when:    Billing sends RecordCharge(OrderId(7)) { answer: Answer::Charged },
        then:    Ordering { orders: { OrderId(7) => Order::Paid }, deliveries: { OrderId(7) => Delivery::Dispatched } },
        events:  [Order(OrderId(7)): RecordCharge::Paid, Delivery(OrderId(7)): Dispatch::Dispatched],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// Billing declined the charge: the order is cancelled, and the customer told.
    a_declined_order_is_cancelled {
        given:   after an_order_is_placed_and_billing_asked_to_charge_it,
        when:    Billing sends RecordCharge(OrderId(7)) { answer: Answer::Declined },
        then:    Ordering { orders: { OrderId(7) => Order::Cancelled } },
        events:  [Order(OrderId(7)): RecordCharge::Cancelled],
        outside: [TellCancelled(OrderId(7))],
        reply:   Done,
    }
}
