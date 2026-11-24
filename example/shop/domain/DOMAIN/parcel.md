# Parcel

*The parcel of one order.*

An aggregate of the bounded context [Shop](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not packed" as p_NotPacked
    state "Packed" as p_Packed
    [*] --> p_NotPacked : a new parcel
    p_NotPacked --> p_Packed : Pack<br/>Packed
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not packed (start) | Not packed yet. | nothing |  |  |
| Packed | Packed. A parcel is packed once. | nothing |  |  |

## Commands

Each command that changes a parcel (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Pack

*Pack the parcel of a paid order.* An internal command, carried out only by the policy of an event. It is carried out at once after Paid of [Record payment](order.md#record-payment). It creates an aggregate in `parcels` under the key `id: OrderId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where a parcel already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not packed | always | **Packed**: The parcel is packed. | Packed | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Packed | `NotPacked` | `Pack` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not packed | itself, Packed |  |
| Packed | itself |  |

## Where it ends

Parcel is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

No actor sends a command to a parcel: each of its commands is internal, carried out by the policy of an event.

## Stories

No story sends a command to a parcel.
