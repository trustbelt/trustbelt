//! Billing, one of two bounded contexts: it charges what ordering asks it to charge, up to a
//! limit, issues a receipt for each charge in the same unit of work, and answers ordering.
//!
//! It shares with ordering the values of `pair-values` and nothing else. Ordering's request to
//! charge arrives as billing's command `Charge`, sent by the system that delivers it, and billing
//! answers with a request of its own (`TellCharged`, `TellDeclined`), which that system delivers
//! to ordering as `RecordCharge`; nothing comes back to billing, so each is `answered by nothing`.
//! That delivery is not built, and nothing is proved of the two contexts together: each is proved
//! alone.

#[cfg(verus_only)]
use pair_values::within_limit;
use pair_values::{CustomerId, Money, OrderId};
#[cfg(verus_only)]
use trustbelt_domain::context::{
    BoundedContext, Routed, carried, lemma_created_in, lemma_one_command_follows,
    lemma_quiet_command,
};
use trustbelt_macros::{aggregate, bounded_context, command, scenario};
use vstd::prelude::*;

aggregate! {
    /// The bill of one order, kept under the order's number.
    Bill {
        /// Nothing charged yet.
        NotCharged,
        /// The customer is charged the sum, which is within the limit of one charge. Nothing more
        /// happens to it.
        Charged { customer: CustomerId, amount: Money }
            invariant within_limit(amount)
            refuses { customer: CustomerId(1), amount: Money(100001) },
        /// The charge was declined: the sum was above the limit. Nothing more happens to it.
        Declined,
    }
    handles: Charge,
    initial: NotCharged,
    terminal: Charged | Declined,
    steps left {
        NotCharged => 1,
    }
    may become {
        NotCharged => itself | Charged | Declined,
    }
}

aggregate! {
    /// The receipt of one charge, kept under the order's number.
    Receipt {
        /// Not issued yet.
        NotIssued,
        /// Issued. A receipt is issued once.
        Issued,
    }
    handles: IssueReceipt,
    initial: NotIssued,
    terminal: none,
    may become {
        NotIssued => itself | Issued,
        Issued => itself,
    }
}

command! {
    /// Charge a customer the sum of an order: what ordering asked for.
    Charge { customer: CustomerId, amount: Money } creates Bill;

    events {
        /// The customer is charged.
        Charged { customer: CustomerId, amount: Money }: NotCharged => Charged { customer, amount },
        /// The sum is above the limit of one charge, and the charge is declined.
        Declined: NotCharged => Declined,
    }
    errors: none,

    decide {
        NotCharged =>
            if command.amount <= Money::LIMIT { Charged { customer: command.customer, amount: command.amount } }
            else { Declined },
    }

    examples {
        Charged:  given NotCharged, when Charge { customer: CustomerId(1), amount: Money(2500) };
        Declined: given NotCharged, when Charge { customer: CustomerId(1), amount: Money(100001) };
    }
}

command! {
    /// Issue the receipt of a charge.
    IssueReceipt creates Receipt;

    events {
        /// The receipt is issued.
        Issued: NotIssued => Issued,
    }
    errors: none,

    decide {
        NotIssued => Issued,
    }

    examples {
        Issued: given NotIssued, when IssueReceipt;
    }
}

bounded_context! {
    /// Billing: the bill and the receipt of every order it was asked to charge.
    Billing {
        bills:    Bill by OrderId,
        receipts: Receipt by OrderId,
    }

    actors {
        /// The system that delivers ordering's request to charge an order.
        Ordering,
    }

    commands {
        external Charge(id) creates bills, sent by Ordering, facts: none,
            proved by lemma_charging_keeps_the_invariants,
            shown by an_order_is_charged_and_ordering_told;
        internal IssueReceipt(id) creates receipts;
    }

    requests {
        /// Tell ordering that the order is charged.
        TellCharged(OrderId), answered by nothing;
        /// Tell ordering that the charge of the order is declined.
        TellDeclined(OrderId), answered by nothing;
    }

    waiting {
        Receipt(id) {
            Issued => nothing;
        }
    }

    policies {
        Bill(id) {
            Charge::Charged  => now IssueReceipt(id), outside TellCharged(id);
            Charge::Declined => outside TellDeclined(id);
        }
        Receipt(id) {
            IssueReceipt::Issued => nothing;
        }
    }

    invariants {
        /// A receipt stands only under a bill charged, so a charge never meets a receipt of its
        /// order, and the receipt issued at once is never rejected.
        receipts_are_of_charged_bills: forall |id: OrderId| #![trigger receipts.has(id)]
            receipts.has(id) ==> bills.has(id) && bills.at(id) is Charged
            refuses { receipts: { OrderId(1) => Receipt::Issued }, rest: empty },
    }
}

verus! {

/// Charging keeps billing's invariants. When the customer is charged, one command follows at
/// once: the receipt is issued, and nothing follows that. No receipt stands under an order not
/// yet charged, so the receipt is never rejected.
proof fn lemma_charging_keeps_the_invariants(billing: Billing, id: OrderId, command: Charge)
    requires
        billing.sound(),
    ensures
        carried(billing, Routed::External(External::Charge(id, command))) matches Ok(done)
            ==> done.context.sound(),
        billing.step(Routed::External(External::Charge(id, command))) is Ok ==> carried(
            billing,
            Routed::External(External::Charge(id, command)),
        ) is Ok,
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Billing as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::Charge(id, command));
    lemma_created_in::<OrderId, Charge, DomainEvent>(billing.bills, id, command);
    if !billing.bills.contains_key(id) && command.amount <= Money::LIMIT {
        let charged = billing.step(routed)->Ok_0.0;
        let issue = Internal::IssueReceipt(id, IssueReceipt);
        lemma_created_in::<OrderId, IssueReceipt, DomainEvent>(charged.receipts, id, IssueReceipt);
        lemma_quiet_command::<Billing>(charged, Routed::Internal(issue));
        lemma_one_command_follows::<Billing>(billing, routed, issue);
    } else {
        lemma_quiet_command::<Billing>(billing, routed);
    }
}

} // verus!

scenario! {
    /// Ordering asks for a charge within the limit: the customer is charged, the receipt issued in
    /// the same unit of work, and ordering told.
    an_order_is_charged_and_ordering_told {
        given:   initial,
        when:    Ordering sends Charge(OrderId(7)) { customer: CustomerId(1), amount: Money(2500) },
        then:    Billing {
            bills: { OrderId(7) => Bill::Charged { customer: CustomerId(1), amount: Money(2500) } },
            receipts: { OrderId(7) => Receipt::Issued },
        },
        events:  [
            Bill(OrderId(7)): Charge::Charged { customer: CustomerId(1), amount: Money(2500) },
            Receipt(OrderId(7)): IssueReceipt::Issued,
        ],
        outside: [TellCharged(OrderId(7))],
        reply:   Done,
    }
}

scenario! {
    /// Ordering asks for a charge above the limit: it is declined, no receipt is issued, and
    /// ordering is told.
    a_charge_above_the_limit_is_declined {
        given:   initial,
        when:    Ordering sends Charge(OrderId(7)) { customer: CustomerId(1), amount: Money(100001) },
        then:    Billing { bills: { OrderId(7) => Bill::Declined } },
        events:  [Bill(OrderId(7)): Charge::Declined],
        outside: [TellDeclined(OrderId(7))],
        reply:   Done,
    }
}
