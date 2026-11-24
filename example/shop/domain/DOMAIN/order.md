# Order

*An order. A buyer places it with its lines and the address its parcel goes to, and it is paid within three attempts, or closed.*

An aggregate of the bounded context [Shop](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not placed" as p_NotPlaced
    state "Open" as p_Open
    state "Paid" as p_Paid
    state "Closed" as p_Closed
    [*] --> p_NotPlaced : a new order
    p_NotPlaced --> p_Open : Place order<br/>Placed
    p_Open --> p_Paid : Record payment<br/>Paid
    p_Open --> p_Open : Record payment<br/>Failed with attempts left
    p_Open --> p_Closed : Record payment<br/>Closed on last attempt
    p_Paid --> [*]
    p_Closed --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not placed (start) | Not placed yet: the order before its first event. | nothing |  |  |
| Open | Waiting for a payment from the buyer who placed it. It holds at least one line, and each line at least one of its item. | `buyer: BuyerId`; `address: Address`; `lines: Lines`; `attempts: Attempts` | `attempts.at_least_one() && !lines.is_empty() && lines.all(\|line: Line\| line.quantity.at_least_one())` | `Open { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }]), attempts: Attempts::THREE }` |
| Paid (end) | Paid. Nothing more happens to it. | nothing |  |  |
| Closed (end) | Closed unpaid. Nothing more happens to it. | nothing |  |  |

## Commands

Each command that changes an order (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Place order

*A buyer places an order of some lines, for an address, which may then be paid in three attempts.* Sent by: Buyer who is `command.buyer`. It creates an aggregate in `orders` under the key `id: OrderId`. Carries: `buyer: BuyerId`, `address: Address`, `lines: Lines`.

| Error | What it means |
|---|---|
| Nothing ordered | An order holds at least one line, and each line at least one of its item. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not placed | if `command.lines.is_empty() \|\| !command.lines.all(\|line: Line\| line.quantity.at_least_one())` | rejected: **Nothing ordered** | stays |  |
|  | otherwise | **Placed**: The order is placed by its buyer, and waits for its first payment. It carries `buyer: BuyerId`, given `command.buyer`; `address: Address`, given `command.address`; `lines: Lines`, given `command.lines`. | Open, with `buyer, address, lines, attempts: Attempts::THREE` | outside: `AskPayment(id)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Placed | `NotPlaced` | `PlaceOrder { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) }` |
| rejected: Nothing ordered | `NotPlaced` | `PlaceOrder { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines::EMPTY }` |

### Record payment

*The payment provider's answer to one attempt to pay.* Sent by: Payment provider. It changes an aggregate of `orders` under the key `id: OrderId`. Carries: `payment: Payment`. Its decision never rejects it (`errors: none`); the frame rejects it where no order stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Open (`order`) | if `command.payment == Payment::Succeeded` | **Paid**: The payment succeeded; the parcel goes to the order's address, with all its items. It carries `address: Address`, given `order.address`; `items: Quantity`, given `order.lines.sum(Quantity::NONE, \|total: Quantity, line: Line\| total.plus(line.quantity))`. | Paid | reading `{ address, items }`: at once: `Pack(id)`; outside: `Ship(id, address, items)` |
|  | else if `order.attempts.more_than_one()` | **Failed with attempts left**: The payment failed and attempts remain: another payment is asked for. | Open, with `buyer: order.buyer, address: order.address, lines: order.lines, attempts: order.attempts.one_fewer()` | outside: `AskPayment(id)` |
|  | otherwise | **Closed on last attempt**: The payment failed on the last attempt. | Closed | outside: `TellClosed(id)` |
| Paid or Closed | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Paid | `Open { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE }` | `RecordPayment { payment: Payment::Succeeded }` |
| Failed with attempts left | `Open { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE }` | `RecordPayment { payment: Payment::Failed }` |
| Closed on last attempt | `Open { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::ONE }` | `RecordPayment { payment: Payment::Failed }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not placed | itself, Open, Paid, Closed |  |
| Open (`before`) | itself (`after`) | `after.attempts <= before.attempts` |
| Open | Paid, Closed |  |
| Paid or Closed (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of an order (Paid, Closed).

| In state | Steps left |
|---|---|
| Not placed | `5` |
| Open (`order`) | `order.attempts.count() + 1` |

## What happens when a command is sent

One tree for each external command sent to an order: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told what the order then waits for where it is Open (`waiting`), and done where it is in any other state.

### When the buyer sends Place order

*A buyer places an order of some lines, for an address, which may then be paid in three attempts.*

```mermaid
flowchart TB
    a_PlaceOrder(["Buyer sends<br/>Place order"])
    o_1_Placed["Placed<br/>Order becomes Open"]
    r_1_1_AskPayment[/"Ask payment"/]
    x_2_rejected{{"rejected:<br/>Nothing ordered"}}
    a_PlaceOrder --> o_1_Placed
    o_1_Placed -.->|"asks outside"| r_1_1_AskPayment
    a_PlaceOrder --> x_2_rejected
```

Also rejected when an order already stands under its key.

### When the payment provider sends Record payment

*The payment provider's answer to one attempt to pay.*

```mermaid
flowchart LR
    a_RecordPayment(["Payment provider sends<br/>Record payment"])
    o_1_Paid["Paid<br/>Order becomes Paid"]
    o_1_1_Packed["Packed<br/>Parcel becomes Packed"]
    r_1_2_Ship[/"Ship"/]
    o_2_FailedWithAttemptsLeft["Failed with attempts left<br/>Order stays Open"]
    r_2_1_AskPayment[/"Ask payment"/]
    o_3_ClosedOnLastAttempt["Closed on last attempt<br/>Order becomes Closed"]
    r_3_1_TellClosed[/"Tell closed"/]
    n_4_nothing["Order is Paid or Closed:<br/>nothing happens"]
    a_RecordPayment --> o_1_Paid
    o_1_Paid ==>|"at once: Pack"| o_1_1_Packed
    o_1_Paid -.->|"asks outside"| r_1_2_Ship
    a_RecordPayment --> o_2_FailedWithAttemptsLeft
    o_2_FailedWithAttemptsLeft -.->|"asks outside"| r_2_1_AskPayment
    a_RecordPayment --> o_3_ClosedOnLastAttempt
    o_3_ClosedOnLastAttempt -.->|"asks outside"| r_3_1_TellClosed
    a_RecordPayment --> n_4_nothing
```

Also rejected when no order stands under its key, or when Pack, carried out at once, finds a parcel already under its key.

## Stories

Each story is a `scenario!` that sends a command to an order: one command, sent in a stated context, and everything that follows it, on these values.

### An order is placed and its payment asked for

*A buyer places an order: it waits for its first payment, which is asked for.* The example of Place order that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Buyer `BuyerId(1)` sends `PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) }`
- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE } } }`
- Events, in order: `Order(OrderId(7)): PlaceOrder::Placed { buyer: BuyerId(1), address: Address("12 Mill Lane"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) }`
- Requests to the outside: `AskPayment(OrderId(7))`
- The actor is told: `Waiting(Payment(OrderId(7)))`

### A paid order is packed in the same unit of work

*The payment succeeds: the order is paid, its parcel packed in the same command, and shipped. Nothing more is awaited.* The example of Record payment that the context names (`shown by`).

- Given: where the story "[An order is placed and its payment asked for](#an-order-is-placed-and-its-payment-asked-for)" ends (`after an_order_is_placed_and_its_payment_asked_for`)
- When: Payment provider sends `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`
- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } }`
- Events, in order: `Order(OrderId(7)): RecordPayment::Paid { address: Address("12 Mill Lane"), items: Quantity(2) }`, `Parcel(OrderId(7)): Pack::Packed`
- Requests to the outside: `Ship(OrderId(7), Address("12 Mill Lane"), Quantity(2))`
- The actor is told: `Done`

### A failed payment asks again and packs nothing

*The payment fails with attempts left: another payment is asked for, nothing is packed, and the actor is told another payment is awaited.*

- Given: where the story "[An order is placed and its payment asked for](#an-order-is-placed-and-its-payment-asked-for)" ends (`after an_order_is_placed_and_its_payment_asked_for`)
- When: Payment provider sends `RecordPayment(OrderId(7)) { payment: Payment::Failed }`
- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } }`
- Events, in order: `Order(OrderId(7)): RecordPayment::FailedWithAttemptsLeft`
- Requests to the outside: `AskPayment(OrderId(7))`
- The actor is told: `Waiting(Payment(OrderId(7)))`

### A second failed payment leaves one attempt

*The second payment fails too: one attempt is left, and the last payment is asked for.*

- Given: where the story "[A failed payment asks again and packs nothing](#a-failed-payment-asks-again-and-packs-nothing)" ends (`after a_failed_payment_asks_again_and_packs_nothing`)
- When: Payment provider sends `RecordPayment(OrderId(7)) { payment: Payment::Failed }`
- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::ONE, ..before } } }`
- Events, in order: `Order(OrderId(7)): RecordPayment::FailedWithAttemptsLeft`
- Requests to the outside: `AskPayment(OrderId(7))`
- The actor is told: `Waiting(Payment(OrderId(7)))`

### The last failed payment closes the order

*The last payment fails: the order is closed unpaid, the buyer is told, and nothing more is awaited.*

- Given: where the story "[A second failed payment leaves one attempt](#a-second-failed-payment-leaves-one-attempt)" ends (`after a_second_failed_payment_leaves_one_attempt`)
- When: Payment provider sends `RecordPayment(OrderId(7)) { payment: Payment::Failed }`
- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Closed } }`
- Events, in order: `Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt`
- Requests to the outside: `TellClosed(OrderId(7))`
- The actor is told: `Done`

### A rejection inside the chain rejects the whole command

*Packing is rejected because the parcel is packed already, and that rejects the payment too. No command reaches this context, which breaks the invariant that only a paid order has a parcel: it is supposed, to show the rejection.*

- Given, supposed: where the story "[An order is placed and its payment asked for](#an-order-is-placed-and-its-payment-asked-for)" ends, with the rows written here put in, which no command is shown to reach (`supposing`): `Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed_and_its_payment_asked_for }`
- When: Payment provider sends `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`
- It is rejected elsewhere than by its own decision: by the frame, where its aggregate is missing or, for a command that creates one, already stands, or by a command its chain carries out at once (`rejected: NotCarriedOut`). Nothing changes.

### An actor without the permit is turned away

*Only the payment provider records a payment; a buyer who sends one is turned away.*

- When: Buyer `BuyerId(1)` sends `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`
- The actor may not send this command, and it is turned away (`unauthorized`).
