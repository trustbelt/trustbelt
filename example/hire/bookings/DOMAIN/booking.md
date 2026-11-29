# Booking

*A booking of a tool.*

An aggregate of the bounded context [Bookings](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not asked" as p_NotAsked
    state "Asked" as p_Asked
    state "Collected" as p_Collected
    [*] --> p_NotAsked : a new booking
    p_NotAsked --> p_Asked : Ask<br/>Asked
    p_Asked --> p_Collected : Collect<br/>Collected
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not asked (start) | Not asked for yet. | nothing |  |  |
| Asked | Asked for by a member. | `member: MemberId` |  |  |
| Collected | Collected by staff; its member is rewarded. | `member: MemberId` |  |  |

## Commands

Each command that changes a booking (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Ask

*A member asks for a tool. `membership` says whether they joined, as the members say.* Sent by: Customer who is `command.member`. It creates an aggregate in `bookings` under the key `id: BookingId`. Carries: `member: MemberId`, `membership: Membership` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not a member | Only a member asks. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not asked | if `command.membership == Membership::NotMember` | rejected: **Not a member** | stays |  |
|  | otherwise | **Asked**: The tool is asked for. It carries `member: MemberId`, given `command.member`. | Asked, with `member` | outside: `TellStaff(id)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Asked | `NotAsked` | `Ask { member: MemberId(1), membership: Membership::Member }` |
| rejected: Not a member | `NotAsked` | `Ask { member: MemberId(1), membership: Membership::NotMember }` |

### Collect

*A member of staff hands the tool over. `by` is who collects it.* Sent by: Staff who is `command.by`. It changes an aggregate of `bookings` under the key `id: BookingId`. Carries: `by: StaffId`.

| Error | What it means |
|---|---|
| Not open | Only what was asked for and not collected is collected. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Asked (`open`) | always | **Collected**: The booking is collected. It carries `by: StaffId`, given `command.by`; `member: MemberId`, given `open.member`. | Collected, with `member: open.member` | outside: `TellStaff(id)` |
| Collected | always | rejected: **Not open** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Collected | `Asked { member: MemberId(1) }` | `Collect { by: StaffId(2) }` |
| rejected: Not open | `Collected { member: MemberId(1) }` | `Collect { by: StaffId(2) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not asked | itself, Asked, Collected |  |
| Asked (`before`) | Collected (`after`) | `after.member == before.member` |
| Asked or Collected (`before`) | itself (`after`) | `after.member == before.member` |

## Where it ends

Booking is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a booking: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the booking waits for anything (`waiting`).

### When the customer sends Ask

*A member asks for a tool. `membership` says whether they joined, as the members say.*

```mermaid
flowchart TB
    a_Ask(["Customer sends<br/>Ask"])
    o_1_Asked["Asked<br/>Booking becomes Asked"]
    r_1_1_TellStaff[/"Tell staff"/]
    x_2_rejected{{"rejected:<br/>Not a member"}}
    a_Ask --> o_1_Asked
    o_1_Asked -.->|"asks outside"| r_1_1_TellStaff
    a_Ask --> x_2_rejected
```

Also rejected when a booking already stands under its key.

### When the staff sends Collect

*A member of staff hands the tool over. `by` is who collects it.*

```mermaid
flowchart TB
    a_Collect(["Staff sends<br/>Collect"])
    o_1_Collected["Collected<br/>Booking becomes Collected"]
    r_1_1_TellStaff[/"Tell staff"/]
    x_2_rejected{{"rejected:<br/>Not open"}}
    a_Collect --> o_1_Collected
    o_1_Collected -.->|"asks outside"| r_1_1_TellStaff
    a_Collect --> x_2_rejected
```

Also rejected when no booking stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a booking: one command, sent in a stated context, and everything that follows it, on these values.

### A member asks

*Member one asks for a tool, as a member, and staff are told.* The example of Ask that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Customer `MemberId(1)` sends `Ask(BookingId(1)) { member: MemberId(1), membership: Membership::Member }`
- Then, what changes, everything else as it was: `Bookings { bookings: { BookingId(1) => Booking::Asked { member: MemberId(1) } } }`
- Events, in order: `Booking(BookingId(1)): Ask::Asked { member: MemberId(1) }`
- Requests to the outside: `TellStaff(BookingId(1))`
- The actor is told: `Done`

### A booking is collected

*Staff hand over what member one asked for.* The example of Collect that the context names (`shown by`).

- Given: where the story "[A member asks](#a-member-asks)" ends (`after a_member_asks`)
- When: Staff `StaffId(2)` sends `Collect(BookingId(1)) { by: StaffId(2) }`
- Then, what changes, everything else as it was: `Bookings { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } } }`
- Events, in order: `Booking(BookingId(1)): Collect::Collected { by: StaffId(2), member: MemberId(1) }`
- Requests to the outside: `TellStaff(BookingId(1))`
- The actor is told: `Done`
