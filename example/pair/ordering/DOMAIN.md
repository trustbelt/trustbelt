# Ordering

*Ordering: every order of the business.*

Generated from the blocks of `ordering-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the ordering asks of the outside.

```mermaid
flowchart TB
    c_Customer(["Customer"])
    c_Billing(["Billing"])
    s_Order["Order"]
    s_Delivery["Delivery"]
    out_Ordering(["Outside the ordering"])
    c_Customer -->|"Place order"| s_Order
    c_Billing -->|"Record charge"| s_Order
    s_Order ==>|"Dispatch"| s_Delivery
    s_Order -.->|"Ask charge<br/>Tell cancelled"| out_Ordering
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Customer | `CustomerId` | A signed-in customer, who places an order. | Place order |
| Billing | nothing | The system that delivers billing's answer to a request to charge an order. | Record charge |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Customer(command.customer)` of Place order.

What the ordering holds:

| Field | Holds | Under the key |
|---|---|---|
| `orders` | Order | `OrderId` |
| `deliveries` | Delivery | `OrderId` |

What the ordering asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Ask charge | Ask billing to charge the customer the sum of the order. | `OrderId`, `CustomerId`, `Money` | Record charge |
| Tell cancelled | Tell the customer that the order is cancelled, since billing declined the charge. | `OrderId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the order `Order(id)` is Awaiting charge (`order`) | Charge `Charge(id)` | A placed order waits for billing's answer, which billing was asked for. | `OrderId` | Ask charge `AskCharge(id, order.customer, order.amount)` |
| the delivery `Delivery(id)` is Dispatched | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Order](DOMAIN/order.md): An order. A customer places it for a sum, and it waits for billing to charge it.
- [Delivery](DOMAIN/delivery.md): The delivery of one paid order, kept under the order's number.

## The invariants of the bounded context

Each invariant holds after every external command, once everything its chain carries out at once is done. Beside each stands a context it refuses, in which every aggregate keeps the invariant of its state.

| Invariant | What it says | As written | A context it refuses |
|---|---|---|---|
| Deliveries are of paid orders | A delivery stands only under an order paid, so a charge recorded never meets a delivery of its order, and the dispatch at once is never rejected. | `forall \|id: OrderId\| deliveries.has(id) ==> orders.has(id) && orders.at(id) is Paid` | `{ deliveries: { OrderId(1) => Delivery::Dispatched }, rest: empty }` |

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Place order | in one step |
| Record charge | by hand, in `lemma_recording_a_charge_keeps_the_invariants` |

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `Answer` | What billing answered to the request to charge an order. | one of: `Charged`, `Declined` |  |  |

It also uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`pair-values`](../values/DOMAIN.md).
