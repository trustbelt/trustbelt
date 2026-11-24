# Delivery

*The delivery of one paid order, kept under the order's number.*

An aggregate of the bounded context [Ordering](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not dispatched" as p_NotDispatched
    state "Dispatched" as p_Dispatched
    [*] --> p_NotDispatched : a new delivery
    p_NotDispatched --> p_Dispatched : Dispatch<br/>Dispatched
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not dispatched (start) | Not dispatched yet. | nothing |  |  |
| Dispatched | Dispatched. A delivery is dispatched once. | nothing |  |  |

## Commands

Each command that changes a delivery (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Dispatch

*Dispatch a paid order.* An internal command, carried out only by the policy of an event. It is carried out at once after Paid of [Record charge](order.md#record-charge). It creates an aggregate in `deliveries` under the key `id: OrderId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where a delivery already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not dispatched | always | **Dispatched**: The order is dispatched. | Dispatched | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Dispatched | `NotDispatched` | `Dispatch` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not dispatched | itself, Dispatched |  |
| Dispatched | itself |  |

## Where it ends

Delivery is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

No actor sends a command to a delivery: each of its commands is internal, carried out by the policy of an event.

## Stories

No story sends a command to a delivery.
