# Bookings

*The bookings of the tool hire, by their number.*

Generated from the blocks of `bookings` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the bookings asks of the outside.

```mermaid
flowchart TB
    c_Customer(["Customer"])
    c_Staff(["Staff"])
    s_Booking["Booking"]
    out_Bookings(["Outside the bookings"])
    c_Customer -->|"Ask"| s_Booking
    c_Staff -->|"Collect"| s_Booking
    s_Booking -.->|"Tell staff"| out_Bookings
```

A solid arrow is a command an actor sends; a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Customer | `MemberId` | A member, signed in: the number they signed in under. | Ask |
| Staff | `StaffId` | A member of staff, signed in: the number they signed in under. | Collect |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Customer(command.member)` of Ask.

What the bookings holds:

| Field | Holds | Under the key |
|---|---|---|
| `bookings` | Booking | `BookingId` |

What the bookings asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Tell staff | Tell staff a tool is asked for, or was collected. | `BookingId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the booking `Booking(id)` is Asked or Collected | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Booking](DOMAIN/booking.md): A booking of a tool.

## The invariants of the bounded context

The bounded context has no invariant across its aggregates (`invariants: none`).

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Ask | in one step |
| Collect | in one step |

## The value objects

The bounded context declares no value object of its own: it uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`hire-values`](../values/DOMAIN.md).
