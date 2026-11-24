# Bill

*The bill of one order, kept under the order's number.*

An aggregate of the bounded context [Billing](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not charged" as p_NotCharged
    state "Charged" as p_Charged
    state "Declined" as p_Declined
    [*] --> p_NotCharged : a new bill
    p_NotCharged --> p_Charged : Charge<br/>Charged
    p_NotCharged --> p_Declined : Charge<br/>Declined
    p_Charged --> [*]
    p_Declined --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not charged (start) | Nothing charged yet. | nothing |  |  |
| Charged (end) | The customer is charged the sum, which is within the limit of one charge. Nothing more happens to it. | `customer: CustomerId`; `amount: Money` | `within_limit(amount)` | `Charged { customer: CustomerId(1), amount: Money(100001) }` |
| Declined (end) | The charge was declined: the sum was above the limit. Nothing more happens to it. | nothing |  |  |

## Commands

Each command that changes a bill (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Charge

*Charge a customer the sum of an order: what ordering asked for.* Sent by: Ordering. It creates an aggregate in `bills` under the key `id: OrderId`. Carries: `customer: CustomerId`, `amount: Money`. Its decision never rejects it (`errors: none`); the frame rejects it where a bill already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not charged | if `command.amount <= Money::LIMIT` | **Charged**: The customer is charged. It carries `customer: CustomerId`, given `command.customer`; `amount: Money`, given `command.amount`. | Charged, with `customer, amount` | at once: `IssueReceipt(id)`; outside: `TellCharged(id)` |
|  | otherwise | **Declined**: The sum is above the limit of one charge, and the charge is declined. | Declined | outside: `TellDeclined(id)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Charged | `NotCharged` | `Charge { customer: CustomerId(1), amount: Money(2500) }` |
| Declined | `NotCharged` | `Charge { customer: CustomerId(1), amount: Money(100001) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not charged | itself, Charged, Declined |  |
| Charged or Declined (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of a bill (Charged, Declined).

| In state | Steps left |
|---|---|
| Not charged | `1` |

## What happens when a command is sent

One tree for each external command sent to a bill: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the bill waits for anything (`waiting`).

### When the ordering sends Charge

*Charge a customer the sum of an order: what ordering asked for.*

```mermaid
flowchart TB
    a_Charge(["Ordering sends<br/>Charge"])
    o_1_Charged["Charged<br/>Bill becomes Charged"]
    o_1_1_Issued["Issued<br/>Receipt becomes Issued"]
    r_1_2_TellCharged[/"Tell charged"/]
    o_2_Declined["Declined<br/>Bill becomes Declined"]
    r_2_1_TellDeclined[/"Tell declined"/]
    a_Charge --> o_1_Charged
    o_1_Charged ==>|"at once: Issue receipt"| o_1_1_Issued
    o_1_Charged -.->|"asks outside"| r_1_2_TellCharged
    a_Charge --> o_2_Declined
    o_2_Declined -.->|"asks outside"| r_2_1_TellDeclined
```

Also rejected when a bill already stands under its key, or when Issue receipt, carried out at once, finds a receipt already under its key.

## Stories

Each story is a `scenario!` that sends a command to a bill: one command, sent in a stated context, and everything that follows it, on these values.

### An order is charged and ordering told

*Ordering asks for a charge within the limit: the customer is charged, the receipt issued in the same unit of work, and ordering told.* The example of Charge that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Ordering sends `Charge(OrderId(7)) { customer: CustomerId(1), amount: Money(2500) }`
- Then, what changes, everything else as it was: `Billing { bills: { OrderId(7) => Bill::Charged { customer: CustomerId(1), amount: Money(2500) } }, receipts: { OrderId(7) => Receipt::Issued } }`
- Events, in order: `Bill(OrderId(7)): Charge::Charged { customer: CustomerId(1), amount: Money(2500) }`, `Receipt(OrderId(7)): IssueReceipt::Issued`
- Requests to the outside: `TellCharged(OrderId(7))`
- The actor is told: `Done`

### A charge above the limit is declined

*Ordering asks for a charge above the limit: it is declined, no receipt is issued, and ordering is told.*

- Given: the context before anything happened (`initial`)
- When: Ordering sends `Charge(OrderId(7)) { customer: CustomerId(1), amount: Money(100001) }`
- Then, what changes, everything else as it was: `Billing { bills: { OrderId(7) => Bill::Declined } }`
- Events, in order: `Bill(OrderId(7)): Charge::Declined`
- Requests to the outside: `TellDeclined(OrderId(7))`
- The actor is told: `Done`
