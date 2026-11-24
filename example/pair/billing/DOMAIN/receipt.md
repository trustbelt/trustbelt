# Receipt

*The receipt of one charge, kept under the order's number.*

An aggregate of the bounded context [Billing](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not issued" as p_NotIssued
    state "Issued" as p_Issued
    [*] --> p_NotIssued : a new receipt
    p_NotIssued --> p_Issued : Issue receipt<br/>Issued
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not issued (start) | Not issued yet. | nothing |  |  |
| Issued | Issued. A receipt is issued once. | nothing |  |  |

## Commands

Each command that changes a receipt (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Issue receipt

*Issue the receipt of a charge.* An internal command, carried out only by the policy of an event. It is carried out at once after Charged of [Charge](bill.md#charge). It creates an aggregate in `receipts` under the key `id: OrderId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where a receipt already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not issued | always | **Issued**: The receipt is issued. | Issued | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Issued | `NotIssued` | `IssueReceipt` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not issued | itself, Issued |  |
| Issued | itself |  |

## Where it ends

Receipt is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

No actor sends a command to a receipt: each of its commands is internal, carried out by the policy of an event.

## Stories

No story sends a command to a receipt.
