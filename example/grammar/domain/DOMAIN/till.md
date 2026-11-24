# Till

*A till: what it has taken. Staff open it, and every collection settles into it later.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Till" as p_Till
    [*] --> p_Till : a new till
    p_Till --> p_Till : Open<br/>Opened
    p_Till --> p_Till : Settle<br/>Settled
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Till (start) | The one state of a till: what it holds is the whole aggregate. | `takings: Money`, at first `Money::ZERO` | `takings <= Money::LIMIT` | `Till { takings: Money(2000000) }` |

## Commands

Each command that changes a till (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Open

*Staff open a till.* Sent by: Staff. It creates an aggregate in `tills` under the key `id: TillId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where a till already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Till | always | **Opened**: The till is opened, holding what it held: nothing, for a new one. | Till, with `takings: till.takings` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Opened | `Till { takings: Money::ZERO }` | `Open` |

### Settle

*A collection settled into the till.* Sent by: System. It is put off after Collected of [Collect](booking.md#collect). It changes an aggregate of `tills` under the key `id: TillId`. Carries: `amount: Money`.

| Error | What it means |
|---|---|
| Full | The till would go over its limit. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Till (`till`) | if `till.takings.can_take(command.amount)` | **Settled**: The amount is added to the till's takings. It carries `amount: Money`, given `command.amount`. | Till, with `takings: till.takings.plus(amount)` | nothing |
|  | otherwise | rejected: **Full** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Settled | `Till { takings: Money::ZERO }` | `Settle { amount: Money(5) }` |
| rejected: Full | `Till { takings: Money::LIMIT }` | `Settle { amount: Money(5) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Till (`before`) | itself (`after`) | `before.takings <= after.takings` |

## Where it ends

Till is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a till: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the till waits for anything (`waiting`).

### When the staff sends Open

*Staff open a till.*

```mermaid
flowchart TB
    a_Open(["Staff sends<br/>Open"])
    o_1_Opened["Opened<br/>Till stays Till"]
    a_Open --> o_1_Opened
```

Also rejected when a till already stands under its key.

### When the system sends Settle

*A collection settled into the till.*

```mermaid
flowchart TB
    a_Settle(["System sends<br/>Settle"])
    o_1_Settled["Settled<br/>Till stays Till"]
    x_2_rejected{{"rejected:<br/>Full"}}
    a_Settle --> o_1_Settled
    a_Settle --> x_2_rejected
```

Also rejected when no till stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a till: one command, sent in a stated context, and everything that follows it, on these values.

### The counter till is opened

*Staff open the till at the counter, which the collection put its settlement off to.* The example of Open that the context names (`shown by`).

- Given: where the story "[A collection is paid rewarded and settled later](booking.md#a-collection-is-paid-rewarded-and-settled-later)" ends (`after a_collection_is_paid_rewarded_and_settled_later`)
- When: Staff sends `Open(TillId(1))`
- Then, what changes, everything else as it was: `Hire { tills: { TillId(1) => Till { takings: Money::ZERO } } }`
- Events, in order: `Till(TillId(1)): Open::Opened`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A collection is settled into the till

*The settlement put off by the collection, carried out in a command of its own.* The example of Settle that the context names (`shown by`).

- Given: where the story "[The counter till is opened](#the-counter-till-is-opened)" ends (`after the_counter_till_is_opened`)
- When: System sends `Settle(TillId(1)) { amount: Money(5) }`
- Then, what changes, everything else as it was: `Hire { tills: { TillId(1) => Till { takings: Money(5) } } }`
- Events, in order: `Till(TillId(1)): Settle::Settled { amount: Money(5) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
