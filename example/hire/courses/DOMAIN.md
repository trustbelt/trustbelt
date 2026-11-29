# Courses

*The seats of the safety course, by their number.*

Generated from the blocks of `courses` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the courses asks of the outside.

```mermaid
flowchart TB
    c_Staff(["Staff"])
    s_Seat["Seat"]
    out_Courses(["Outside the courses"])
    c_Staff -->|"Enrol<br/>Finish"| s_Seat
    s_Seat ==>|"Award"| s_Seat
    s_Seat -.->|"Print certificate"| out_Courses
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Staff | nothing | A member of staff, signed in. | Enrol, Finish |

What the courses holds:

| Field | Holds | Under the key |
|---|---|---|
| `seats` | Seat | `SeatId` |

What the courses asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Print certificate | Print the certificate of the seat's member. | `SeatId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the seat `Seat(id)` is Taken, Finished or Awarded | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Seat](DOMAIN/seat.md): A seat on the safety course.

## The invariants of the bounded context

The bounded context has no invariant across its aggregates (`invariants: none`).

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Enrol | in one step |
| Finish | by hand, in `lemma_finishing_awards_the_seat` |

## The value objects

The bounded context declares no value object of its own: it uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`hire-values`](../values/DOMAIN.md).
