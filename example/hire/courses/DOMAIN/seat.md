# Seat

*A seat on the safety course.*

An aggregate of the bounded context [Courses](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not taken" as p_NotTaken
    state "Taken" as p_Taken
    state "Finished" as p_Finished
    state "Awarded" as p_Awarded
    [*] --> p_NotTaken : a new seat
    p_NotTaken --> p_Taken : Enrol<br/>Taken
    p_Taken --> p_Finished : Finish<br/>Finished
    p_Finished --> p_Awarded : Award<br/>Awarded
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not taken (start) | Nobody on it yet. | nothing |  |  |
| Taken | A member is on it. | `member: MemberId` |  |  |
| Finished | The member finished the course. | `member: MemberId` |  |  |
| Awarded | The seat is awarded: its member is certified. | `member: MemberId` |  |  |

## Commands

Each command that changes a seat (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Enrol

*Staff put a member on a seat. `standing` says whether the member joined, as the members say.* Sent by: Staff. It creates an aggregate in `seats` under the key `id: SeatId`. Carries: `member: MemberId`, `standing: Membership` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not a member | Only a member takes a seat. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not taken | if `command.standing == Membership::NotMember` | rejected: **Not a member** | stays |  |
|  | otherwise | **Taken**: The member is on the seat. It carries `member: MemberId`, given `command.member`. | Taken, with `member` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Taken | `NotTaken` | `Enrol { member: MemberId(1), standing: Membership::Member }` |
| rejected: Not a member | `NotTaken` | `Enrol { member: MemberId(1), standing: Membership::NotMember }` |

### Finish

*Staff mark that the member on a seat finished the course.* Sent by: Staff. It changes an aggregate of `seats` under the key `id: SeatId`. Carries nothing.

| Error | What it means |
|---|---|
| Not open | Only a seat taken and not finished is finished. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Taken (`seat`) | always | **Finished**: The member finished. It carries `member: MemberId`, given `seat.member`. | Finished, with `member: seat.member` | at once: `Award(id)` |
| Finished | always | rejected: **Not open** | stays |  |
| Awarded | always | rejected: **Not open** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Finished | `Taken { member: MemberId(1) }` | `Finish` |
| rejected: Not open | `Finished { member: MemberId(1) }` | `Finish` |

### Award

*Awards a seat finished: its member is certified, and the certificate printed.* An internal command, carried out only by the policy of an event. It is carried out at once after Finished of [Finish](#finish). It changes an aggregate of `seats` under the key `id: SeatId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no seat stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Finished (`seat`) | always | **Awarded**: The seat is awarded. It carries `member: MemberId`, given `seat.member`. | Awarded, with `member: seat.member` | outside: `PrintCertificate(id)` |
| Taken or Awarded | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Awarded | `Finished { member: MemberId(1) }` | `Award` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not taken | itself, Taken, Finished, Awarded |  |
| Taken (`before`) | Finished (`after`) | `after.member == before.member` |
| Taken (`before`) | Awarded (`after`) | `after.member == before.member` |
| Finished (`before`) | Awarded (`after`) | `after.member == before.member` |
| Taken, Finished or Awarded (`before`) | itself (`after`) | `after.member == before.member` |

## Where it ends

Seat is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a seat: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the seat waits for anything (`waiting`).

### When the staff sends Enrol

*Staff put a member on a seat. `standing` says whether the member joined, as the members say.*

```mermaid
flowchart TB
    a_Enrol(["Staff sends<br/>Enrol"])
    o_1_Taken["Taken<br/>Seat becomes Taken"]
    x_2_rejected{{"rejected:<br/>Not a member"}}
    a_Enrol --> o_1_Taken
    a_Enrol --> x_2_rejected
```

Also rejected when a seat already stands under its key.

### When the staff sends Finish

*Staff mark that the member on a seat finished the course.*

```mermaid
flowchart TB
    a_Finish(["Staff sends<br/>Finish"])
    o_1_Finished["Finished<br/>Seat becomes Finished"]
    o_1_1_Awarded["Awarded<br/>Seat becomes Awarded"]
    r_1_1_1_PrintCertificate[/"Print certificate"/]
    n_1_2_nothing["Seat is Taken or Awarded:<br/>nothing happens"]
    x_2_rejected{{"rejected:<br/>Not open"}}
    a_Finish --> o_1_Finished
    o_1_Finished ==>|"at once: Award"| o_1_1_Awarded
    o_1_1_Awarded -.->|"asks outside"| r_1_1_1_PrintCertificate
    o_1_Finished ==>|"at once: Award"| n_1_2_nothing
    a_Finish --> x_2_rejected
```

Also rejected when no seat stands under its key, or when Award, carried out at once, finds no seat under its key.

## Stories

Each story is a `scenario!` that sends a command to a seat: one command, sent in a stated context, and everything that follows it, on these values.

### A member is put on the course

*Staff put member one on the first seat, as a member.* The example of Enrol that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Enrol(SeatId(1)) { member: MemberId(1), standing: Membership::Member }`
- Then, what changes, everything else as it was: `Courses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } } }`
- Events, in order: `Seat(SeatId(1)): Enrol::Taken { member: MemberId(1) }`
- Requests to the outside: nothing
- The actor is told: `Done`

### A member finishes the course

*Member one finishes the course: the seat is awarded in the same unit of work, and the certificate printed.* The example of Finish that the context names (`shown by`).

- Given: where the story "[A member is put on the course](#a-member-is-put-on-the-course)" ends (`after a_member_is_put_on_the_course`)
- When: Staff sends `Finish(SeatId(1))`
- Then, what changes, everything else as it was: `Courses { seats: { SeatId(1) => Seat::Awarded { member: MemberId(1) } } }`
- Events, in order: `Seat(SeatId(1)): Finish::Finished { member: MemberId(1) }`, `Seat(SeatId(1)): Award::Awarded { member: MemberId(1) }`
- Requests to the outside: `PrintCertificate(SeatId(1))`
- The actor is told: `Done`
