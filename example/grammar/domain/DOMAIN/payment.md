# Payment

*What was paid for one collected booking.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Payment" as p_Payment
    [*] --> p_Payment : a new payment
    p_Payment --> p_Payment : Take<br/>Taken
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Payment (start) | The one state of a payment: what it holds is the whole aggregate. | `amount: Money`, at first `Money::ZERO` |  |  |

## Commands

Each command that changes a payment (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Take

*The payment for a collected booking.* An internal command, carried out only by the policy of an event. It is carried out at once after Collected of [Collect](booking.md#collect). It creates an aggregate in `payments` under the key `id: BookingId`. Carries: `amount: Money`. Its decision never rejects it (`errors: none`); the frame rejects it where a payment already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Payment | always | **Taken**: The payment is taken, of the amount the command carries. It carries `amount: Money`, given `command.amount`. | Payment, with `amount` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Taken | `Payment { amount: Money::ZERO }` | `Take { amount: Money(5) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Payment | itself |  |

## Where it ends

Payment is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

No actor sends a command to a payment: each of its commands is internal, carried out by the policy of an event.

## Stories

No story sends a command to a payment.
