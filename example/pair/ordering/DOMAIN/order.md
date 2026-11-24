# Order

*An order. A customer places it for a sum, and it waits for billing to charge it.*

An aggregate of the bounded context [Ordering](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not placed" as p_NotPlaced
    state "Awaiting charge" as p_AwaitingCharge
    state "Paid" as p_Paid
    state "Cancelled" as p_Cancelled
    [*] --> p_NotPlaced : a new order
    p_NotPlaced --> p_AwaitingCharge : Place order<br/>Placed
    p_AwaitingCharge --> p_Paid : Record charge<br/>Paid
    p_AwaitingCharge --> p_Cancelled : Record charge<br/>Cancelled
    p_Paid --> [*]
    p_Cancelled --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not placed (start) | Not placed yet: the order before its first event. | nothing |  |  |
| Awaiting charge | Placed, and waiting for billing's answer to the request to charge it. Its sum is more than nothing. | `customer: CustomerId`; `amount: Money` | `amount > Money::NOTHING` | `AwaitingCharge { customer: CustomerId(1), amount: Money::NOTHING }` |
| Paid (end) | Charged: the order goes ahead. Nothing more happens to it. | nothing |  |  |
| Cancelled (end) | Billing declined the charge, and the order is cancelled. Nothing more happens to it. | nothing |  |  |

## Commands

Each command that changes an order (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Place order

*A customer places an order for a sum, which billing is then asked to charge.* Sent by: Customer who is `command.customer`. It creates an aggregate in `orders` under the key `id: OrderId`. Carries: `customer: CustomerId`, `amount: Money`.

| Error | What it means |
|---|---|
| Nothing to charge | An order is for more than nothing. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not placed | if `command.amount > Money::NOTHING` | **Placed**: The order is placed, and waits for billing to charge it. It carries `customer: CustomerId`, given `command.customer`; `amount: Money`, given `command.amount`. | Awaiting charge, with `customer, amount` | reading `{ customer, amount }`: outside: `AskCharge(id, customer, amount)` |
|  | otherwise | rejected: **Nothing to charge** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Placed | `NotPlaced` | `PlaceOrder { customer: CustomerId(1), amount: Money(2500) }` |
| rejected: Nothing to charge | `NotPlaced` | `PlaceOrder { customer: CustomerId(1), amount: Money::NOTHING }` |

### Record charge

*Billing's answer to the request to charge an order.* Sent by: Billing. It changes an aggregate of `orders` under the key `id: OrderId`. Carries: `answer: Answer`. Its decision never rejects it (`errors: none`); the frame rejects it where no order stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Awaiting charge | if `command.answer == Answer::Charged` | **Paid**: Billing charged the order: it is paid. | Paid | at once: `Dispatch(id)` |
|  | otherwise | **Cancelled**: Billing declined the charge: the order is cancelled. | Cancelled | outside: `TellCancelled(id)` |
| Paid or Cancelled | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Paid | `AwaitingCharge { customer: CustomerId(1), amount: Money(2500) }` | `RecordCharge { answer: Answer::Charged }` |
| Cancelled | `AwaitingCharge { customer: CustomerId(1), amount: Money(2500) }` | `RecordCharge { answer: Answer::Declined }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not placed | itself, Awaiting charge, Paid, Cancelled |  |
| Awaiting charge | itself, Paid, Cancelled |  |
| Paid or Cancelled (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of an order (Paid, Cancelled).

| In state | Steps left |
|---|---|
| Not placed | `2` |
| Awaiting charge | `1` |

## What happens when a command is sent

One tree for each external command sent to an order: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told what the order then waits for where it is Awaiting charge (`waiting`), and done where it is in any other state.

### When the customer sends Place order

*A customer places an order for a sum, which billing is then asked to charge.*

```mermaid
flowchart TB
    a_PlaceOrder(["Customer sends<br/>Place order"])
    o_1_Placed["Placed<br/>Order becomes Awaiting<br/>charge"]
    r_1_1_AskCharge[/"Ask charge"/]
    x_2_rejected{{"rejected:<br/>Nothing to charge"}}
    a_PlaceOrder --> o_1_Placed
    o_1_Placed -.->|"asks outside"| r_1_1_AskCharge
    a_PlaceOrder --> x_2_rejected
```

Also rejected when an order already stands under its key.

### When the billing sends Record charge

*Billing's answer to the request to charge an order.*

```mermaid
flowchart TB
    a_RecordCharge(["Billing sends<br/>Record charge"])
    o_1_Paid["Paid<br/>Order becomes Paid"]
    o_1_1_Dispatched["Dispatched<br/>Delivery becomes<br/>Dispatched"]
    o_2_Cancelled["Cancelled<br/>Order becomes Cancelled"]
    r_2_1_TellCancelled[/"Tell cancelled"/]
    n_3_nothing["Order is Paid or<br/>Cancelled:<br/>nothing happens"]
    a_RecordCharge --> o_1_Paid
    o_1_Paid ==>|"at once: Dispatch"| o_1_1_Dispatched
    a_RecordCharge --> o_2_Cancelled
    o_2_Cancelled -.->|"asks outside"| r_2_1_TellCancelled
    a_RecordCharge --> n_3_nothing
```

Also rejected when no order stands under its key, or when Dispatch, carried out at once, finds a delivery already under its key.

## Stories

Each story is a `scenario!` that sends a command to an order: one command, sent in a stated context, and everything that follows it, on these values.

### An order is placed and billing asked to charge it

*A customer places an order: it waits for billing's answer, and billing is asked to charge it.* The example of Place order that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Customer `CustomerId(1)` sends `PlaceOrder(OrderId(7)) { customer: CustomerId(1), amount: Money(2500) }`
- Then, what changes, everything else as it was: `Ordering { orders: { OrderId(7) => Order::AwaitingCharge { customer: CustomerId(1), amount: Money(2500) } } }`
- Events, in order: `Order(OrderId(7)): PlaceOrder::Placed { customer: CustomerId(1), amount: Money(2500) }`
- Requests to the outside: `AskCharge(OrderId(7), CustomerId(1), Money(2500))`
- The actor is told: `Waiting(Charge(OrderId(7)))`

### A charged order is paid

*Billing charged the order: it is paid and dispatched in the same unit of work, and nothing more is awaited.* The example of Record charge that the context names (`shown by`).

- Given: where the story "[An order is placed and billing asked to charge it](#an-order-is-placed-and-billing-asked-to-charge-it)" ends (`after an_order_is_placed_and_billing_asked_to_charge_it`)
- When: Billing sends `RecordCharge(OrderId(7)) { answer: Answer::Charged }`
- Then, what changes, everything else as it was: `Ordering { orders: { OrderId(7) => Order::Paid }, deliveries: { OrderId(7) => Delivery::Dispatched } }`
- Events, in order: `Order(OrderId(7)): RecordCharge::Paid`, `Delivery(OrderId(7)): Dispatch::Dispatched`
- Requests to the outside: nothing
- The actor is told: `Done`

### A declined order is cancelled

*Billing declined the charge: the order is cancelled, and the customer told.*

- Given: where the story "[An order is placed and billing asked to charge it](#an-order-is-placed-and-billing-asked-to-charge-it)" ends (`after an_order_is_placed_and_billing_asked_to_charge_it`)
- When: Billing sends `RecordCharge(OrderId(7)) { answer: Answer::Declined }`
- Then, what changes, everything else as it was: `Ordering { orders: { OrderId(7) => Order::Cancelled } }`
- Events, in order: `Order(OrderId(7)): RecordCharge::Cancelled`
- Requests to the outside: `TellCancelled(OrderId(7))`
- The actor is told: `Done`
