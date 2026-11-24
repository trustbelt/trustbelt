# Billing

*Billing: the bill and the receipt of every order it was asked to charge.*

Generated from the blocks of `billing-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the billing asks of the outside.

```mermaid
flowchart TB
    c_Ordering(["Ordering"])
    s_Bill["Bill"]
    s_Receipt["Receipt"]
    out_Billing(["Outside the billing"])
    c_Ordering -->|"Charge"| s_Bill
    s_Bill ==>|"Issue receipt"| s_Receipt
    s_Bill -.->|"Tell charged<br/>Tell declined"| out_Billing
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Ordering | nothing | The system that delivers ordering's request to charge an order. | Charge |

What the billing holds:

| Field | Holds | Under the key |
|---|---|---|
| `bills` | Bill | `OrderId` |
| `receipts` | Receipt | `OrderId` |

What the billing asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Tell charged | Tell ordering that the order is charged. | `OrderId` | nothing |
| Tell declined | Tell ordering that the charge of the order is declined. | `OrderId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the receipt `Receipt(id)` is Issued | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Bill](DOMAIN/bill.md): The bill of one order, kept under the order's number.
- [Receipt](DOMAIN/receipt.md): The receipt of one charge, kept under the order's number.

## The invariants of the bounded context

Each invariant holds after every external command, once everything its chain carries out at once is done. Beside each stands a context it refuses, in which every aggregate keeps the invariant of its state.

| Invariant | What it says | As written | A context it refuses |
|---|---|---|---|
| Receipts are of charged bills | A receipt stands only under a bill charged, so a charge never meets a receipt of its order, and the receipt issued at once is never rejected. | `forall \|id: OrderId\| receipts.has(id) ==> bills.has(id) && bills.at(id) is Charged` | `{ receipts: { OrderId(1) => Receipt::Issued }, rest: empty }` |

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Charge | by hand, in `lemma_charging_keeps_the_invariants` |

## The helper formulas

A condition above may call a formula written by hand beside the blocks, or in a crate of shared values the bounded context depends on, named beside it, a `spec fn`; what the formula says is part of the condition. Each such formula is here, with its doc comment and as written, and so is each formula one of them calls.

### `within_limit`, of `pair-values`

Whether a sum may be charged without a person looking at it: at most the limit of one charge.

```rust
pub open spec fn within_limit(amount: Money) -> bool {
    amount <= Money::LIMIT
}
```

## The value objects

The bounded context declares no value object of its own: it uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`pair-values`](../values/DOMAIN.md).
