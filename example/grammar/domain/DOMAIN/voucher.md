# Voucher

*A voucher staff raise for the day book: its postings, and a fee where there is one.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not raised" as p_NotRaised
    state "Raised" as p_Raised
    state "Written" as p_Written
    [*] --> p_NotRaised : a new voucher
    p_NotRaised --> p_Raised : Raise<br/>Raised<br/>Raised with fee
    p_Raised --> p_Written : Write<br/>Written
    p_Written --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not raised (start) | Not raised yet: the voucher before its first event. | nothing |  |  |
| Raised | Raised with its postings, not written in the day book yet. | `postings: Postings` |  |  |
| Written (end) | Written in the day book. | `postings: Postings` |  |  |

## Commands

Each command that changes a voucher (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Raise

*Staff raise a voucher for the day book: its postings, and a fee, zero where there is none.* Sent by: Staff. It creates an aggregate in `vouchers` under the key `id: VoucherId`. Carries: `postings: Postings`, `fee: Money`. Its decision never rejects it (`errors: none`); the frame rejects it where a voucher already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not raised | if `command.fee == Money::ZERO` | **Raised**: The voucher is raised with its postings and no fee. It carries `postings: Postings`, given `command.postings`. | Raised, with `postings` | at once: `Write(id)` |
|  | otherwise | **Raised with fee**: The voucher is raised with its postings and a fee, which its event carries for its policy. It carries `postings: Postings`, given `command.postings`; `fee: Money`, given `command.fee`. | as above | reading `{ fee }`: at once: `Write(id)`; at once: `Charge { amount: fee }` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Raised | `NotRaised` | `Raise { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]), fee: Money::ZERO }` |
| Raised with fee | `NotRaised` | `Raise { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]), fee: Money(1) }` |

### Write

*Write a raised voucher in the day book.* An internal command, carried out only by the policy of an event. It is carried out at once after Raised of [Raise](#raise); carried out at once after Raised with fee of [Raise](#raise). It changes an aggregate of `vouchers` under the key `id: VoucherId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no voucher stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Raised (`voucher`) | always | **Written**: The voucher is written, with its postings, which the event carries for its policy. It carries `postings: Postings`, given `voucher.postings`. | Written, with `postings` | reading `{ postings }`: for each of `postings`, `\|posting: Posting\|`, at once: `Post { amount: posting.amount }` |
| Written | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Written | `Raised { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]) }` | `Write` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not raised | itself, Raised, Written |  |
| Raised | itself, Written |  |
| Written (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of a voucher (Written).

| In state | Steps left |
|---|---|
| Not raised | `2` |
| Raised | `1` |

## What happens when a command is sent

One tree for each external command sent to a voucher: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the voucher waits for anything (`waiting`).

### When the staff sends Raise

*Staff raise a voucher for the day book: its postings, and a fee, zero where there is none.*

```mermaid
flowchart TB
    a_Raise(["Staff sends<br/>Raise"])
    o_1_Raised["Raised<br/>Voucher becomes Raised"]
    o_1_1_Written["Written<br/>Voucher becomes Written"]
    o_1_1_1_Posted["Posted<br/>Daybook stays Daybook"]
    n_1_2_nothing["Voucher is Written:<br/>nothing happens"]
    o_2_RaisedWithFee["Raised with fee<br/>Voucher becomes Raised"]
    o_2_1_Written["Written<br/>Voucher becomes Written"]
    o_2_1_1_Posted["Posted<br/>Daybook stays Daybook"]
    n_2_2_nothing["Voucher is Written:<br/>nothing happens"]
    o_2_3_Charged["Charged<br/>Daybook stays Daybook"]
    o_2_3_1_Posted["Posted<br/>Daybook stays Daybook"]
    a_Raise --> o_1_Raised
    o_1_Raised ==>|"at once: Write"| o_1_1_Written
    o_1_1_Written ==>|"for each: Post"| o_1_1_1_Posted
    o_1_Raised ==>|"at once: Write"| n_1_2_nothing
    a_Raise --> o_2_RaisedWithFee
    o_2_RaisedWithFee ==>|"at once: Write"| o_2_1_Written
    o_2_1_Written ==>|"for each: Post"| o_2_1_1_Posted
    o_2_RaisedWithFee ==>|"at once: Write"| n_2_2_nothing
    o_2_RaisedWithFee ==>|"at once: Charge"| o_2_3_Charged
    o_2_3_Charged ==>|"at once: Post"| o_2_3_1_Posted
```

Also rejected when a voucher already stands under its key, or when Write, carried out at once, finds no voucher under its key.

## Stories

Each story is a `scenario!` that sends a command to a voucher: one command, sent in a stated context, and everything that follows it, on these values.

### A voucher is raised written and each posting posted

*A voucher is raised with two postings and no fee: it is written at once, and each of its postings posted to the day book at once, in order, in the same unit of work. The chain is a line that ends in a command for each element of a list, walked depth first.* The example of Raise that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Raise(VoucherId(1)) { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }, Posting { tool: ToolId(2), amount: Money(7) }]), fee: Money::ZERO }`
- Then, what changes, everything else as it was: `Hire { vouchers: { VoucherId(1) => Voucher::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }, Posting { tool: ToolId(2), amount: Money(7) }]) } }, daybook: Daybook { total: Money(12), ..before } }`
- Events, in order: `Voucher(VoucherId(1)): Raise::Raised { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }, Posting { tool: ToolId(2), amount: Money(7) }]) }`, `Voucher(VoucherId(1)): Write::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }, Posting { tool: ToolId(2), amount: Money(7) }]) }`, `Daybook: Post::Posted { amount: Money(5) }`, `Daybook: Post::Posted { amount: Money(7) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A voucher with a fee is written posted and its fee charged

*A voucher is raised with a fee: its event issues two commands at once, and each leads on. The voucher is written and each of its postings posted, then the fee is charged and posted, all in the same unit of work, in the order the policies write them, depth first.*

- Given: where the story "[A voucher is raised written and each posting posted](#a-voucher-is-raised-written-and-each-posting-posted)" ends (`after a_voucher_is_raised_written_and_each_posting_posted`)
- When: Staff sends `Raise(VoucherId(2)) { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]), fee: Money(1) }`
- Then, what changes, everything else as it was: `Hire { vouchers: { VoucherId(2) => Voucher::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]) } }, daybook: Daybook { total: Money(18), fees: Money(1) } }`
- Events, in order: `Voucher(VoucherId(2)): Raise::RaisedWithFee { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]), fee: Money(1) }`, `Voucher(VoucherId(2)): Write::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(5) }]) }`, `Daybook: Post::Posted { amount: Money(5) }`, `Daybook: Charge::Charged { amount: Money(1) }`, `Daybook: Post::Posted { amount: Money(1) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A voucher of five postings and a fee is walked by hand

*A voucher of five postings and a fee: the chain of nine events is longer than the walk of `scenario!` takes, so a lemma written by hand proves its ending, which the block states part by part, at each part's line.*

- Given: the context before anything happened (`initial`)
- When: Staff sends `Raise(VoucherId(3)) { postings: Postings([Posting { tool: ToolId(1), amount: Money(1) }, Posting { tool: ToolId(2), amount: Money(2) }, Posting { tool: ToolId(3), amount: Money(3) }, Posting { tool: ToolId(4), amount: Money(4) }, Posting { tool: ToolId(5), amount: Money(5) }]), fee: Money(1) }`
- Then, what changes, everything else as it was: `Hire { vouchers: { VoucherId(3) => Voucher::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(1) }, Posting { tool: ToolId(2), amount: Money(2) }, Posting { tool: ToolId(3), amount: Money(3) }, Posting { tool: ToolId(4), amount: Money(4) }, Posting { tool: ToolId(5), amount: Money(5) }]) } }, daybook: Daybook { total: Money(16), fees: Money(1) } }`
- Events, in order: `Voucher(VoucherId(3)): Raise::RaisedWithFee { postings: Postings([Posting { tool: ToolId(1), amount: Money(1) }, Posting { tool: ToolId(2), amount: Money(2) }, Posting { tool: ToolId(3), amount: Money(3) }, Posting { tool: ToolId(4), amount: Money(4) }, Posting { tool: ToolId(5), amount: Money(5) }]), fee: Money(1) }`, `Voucher(VoucherId(3)): Write::Written { postings: Postings([Posting { tool: ToolId(1), amount: Money(1) }, Posting { tool: ToolId(2), amount: Money(2) }, Posting { tool: ToolId(3), amount: Money(3) }, Posting { tool: ToolId(4), amount: Money(4) }, Posting { tool: ToolId(5), amount: Money(5) }]) }`, `Daybook: Post::Posted { amount: Money(1) }`, `Daybook: Post::Posted { amount: Money(2) }`, `Daybook: Post::Posted { amount: Money(3) }`, `Daybook: Post::Posted { amount: Money(4) }`, `Daybook: Post::Posted { amount: Money(5) }`, `Daybook: Charge::Charged { amount: Money(1) }`, `Daybook: Post::Posted { amount: Money(1) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
- The ending is proved by hand, in `lemma_a_voucher_of_five_postings_and_a_fee`
