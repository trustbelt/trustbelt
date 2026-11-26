# Daybook

*The shop's day book: everything it has posted, and of that, what it has charged in fees.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Daybook" as p_Daybook
    [*] --> p_Daybook : a new daybook
    p_Daybook --> p_Daybook : Post<br/>Posted
    p_Daybook --> p_Daybook : Charge<br/>Charged
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Daybook (start) | The one state of a daybook: what it holds is the whole aggregate. | `total: Money`, at first `Money::ZERO`; `fees: Money`, at first `Money::ZERO` |  |  |

## Commands

Each command that changes a daybook (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Post

*Post an amount to the day book.* An internal command, carried out only by the policy of an event. It is carried out at once for each element of a list after Written of [Write](voucher.md#write); carried out at once after Charged of [Charge](#charge). It changes `daybook`, an aggregate alone. Carries: `amount: Money`. Its decision never rejects it (`errors: none`).

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Daybook | always | **Posted**: The day book holds the amount in its total. It carries `amount: Money`, given `command.amount`. | Daybook, with `total: book.total.plus(amount), fees: book.fees` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Posted | `Daybook { total: Money::ZERO, fees: Money::ZERO }` | `Post { amount: Money(5) }` |

### Charge

*Charge a fee to the day book, which then posts it.* An internal command, carried out only by the policy of an event. It is carried out at once after Raised with fee of [Raise](voucher.md#raise). It changes `daybook`, an aggregate alone. Carries: `amount: Money`. Its decision never rejects it (`errors: none`).

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Daybook | always | **Charged**: The day book counts the amount among its fees. It carries `amount: Money`, given `command.amount`. | Daybook, with `total: book.total, fees: book.fees.plus(amount)` | reading `{ amount }`: at once: `Post { amount }` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Charged | `Daybook { total: Money::ZERO, fees: Money::ZERO }` | `Charge { amount: Money(1) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Daybook | itself |  |

## Where it ends

Daybook is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

No actor sends a command to a daybook: each of its commands is internal, carried out by the policy of an event.

## Stories

No story sends a command to a daybook.
