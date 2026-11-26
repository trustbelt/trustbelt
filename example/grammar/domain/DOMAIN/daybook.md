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
    p_Daybook --> p_Daybook : Bill<br/>Billed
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

*Charge a fee to the day book, which then posts it.* An internal command, carried out only by the policy of an event. It is carried out at once after Raised with fee of [Raise](voucher.md#raise); carried out at once for each element of a list after Billed of [Bill](#bill). It changes `daybook`, an aggregate alone. Carries: `amount: Money`. Its decision never rejects it (`errors: none`).

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Daybook | always | **Charged**: The day book counts the amount among its fees. It carries `amount: Money`, given `command.amount`. | Daybook, with `total: book.total, fees: book.fees.plus(amount)` | reading `{ amount }`: at once: `Post { amount }` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Charged | `Daybook { total: Money::ZERO, fees: Money::ZERO }` | `Charge { amount: Money(1) }` |

### Bill

*Staff bill the fees of the day: each is charged to the day book, which then posts it.* Sent by: Staff. It changes `daybook`, an aggregate alone. Carries: `fees: Fees`. Its decision never rejects it (`errors: none`).

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Daybook | always | **Billed**: The fees are billed, and the event carries them for its policy; the day book stays as it is until each is charged. It carries `fees: Fees`, given `command.fees`. | Daybook, with `total: book.total, fees: book.fees` | reading `{ fees }`: for each of `fees`, `\|fee: Money\|`, at once: `Charge { amount: fee }` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Billed | `Daybook { total: Money::ZERO, fees: Money::ZERO }` | `Bill { fees: Fees([Money(2), Money(3)]) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Daybook | itself |  |

## Where it ends

Daybook is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a daybook: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the daybook waits for anything (`waiting`).

### When the staff sends Bill

*Staff bill the fees of the day: each is charged to the day book, which then posts it.*

```mermaid
flowchart TB
    a_Bill(["Staff sends<br/>Bill"])
    o_1_Billed["Billed<br/>Daybook stays Daybook"]
    o_1_1_Charged["Charged<br/>Daybook stays Daybook"]
    o_1_1_1_Posted["Posted<br/>Daybook stays Daybook"]
    a_Bill --> o_1_Billed
    o_1_Billed ==>|"for each: Charge"| o_1_1_Charged
    o_1_1_Charged ==>|"at once: Post"| o_1_1_1_Posted
```

## Stories

Each story is a `scenario!` that sends a command to a daybook: one command, sent in a stated context, and everything that follows it, on these values.

### The fees of the day are billed each charged and posted

*The fees of the day are billed: each is charged to the day book at once, and each charge posts its fee at once, in the same unit of work. The commands of the fan lead on, so the chain is walked depth first.* The example of Bill that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Bill { fees: Fees([Money(2), Money(3)]) }`
- Then, what changes, everything else as it was: `Hire { daybook: Daybook { total: Money(5), fees: Money(5) } }`
- Events, in order: `Daybook: Bill::Billed { fees: Fees([Money(2), Money(3)]) }`, `Daybook: Charge::Charged { amount: Money(2) }`, `Daybook: Post::Posted { amount: Money(2) }`, `Daybook: Charge::Charged { amount: Money(3) }`, `Daybook: Post::Posted { amount: Money(3) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
