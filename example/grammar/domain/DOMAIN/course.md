# Course

*The safety course some tools need: members enrol on it, and once it is held each of them is certified.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Open" as p_Open
    state "Held" as p_Held
    [*] --> p_Open : a new course
    p_Open --> p_Open : Enrol<br/>Enrolled
    p_Open --> p_Held : Hold<br/>Given
    p_Open --> p_Open : Accredit<br/>Accredited
    p_Held --> p_Held : Accredit<br/>Accredited
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Open (start) | Open: members enrol on it. | `attendees: Attendees`, at first `Attendees::EMPTY` |  |  |
| Held | Held, with the members who took it. | `attendees: Attendees` |  |  |

## Commands

Each command that changes a course (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Enrol

*Staff put a member on the safety course, carrying whether they are a member.* Sent by: Staff. It changes `course`, an aggregate alone. Carries: `attendee: MemberId`, `standing: Membership` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not a member | Only a member takes the course. |
| Full | The course takes no more. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Open (`course`) | if `command.standing == Membership::NotMember` | rejected: **Not a member** | stays |  |
|  | else if `course.attendees.is_full()` | rejected: **Full** | stays |  |
|  | otherwise | **Enrolled**: The member is on the course, after those who enrolled before. It carries `attendees: Attendees`, given `course.attendees.with(command.attendee)`. | Open, with `attendees` | nothing |
| Held | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Enrolled | `Open { attendees: Attendees::EMPTY }` | `Enrol { attendee: MemberId(1), standing: Membership::Member }` |
| rejected: Not a member | `Open { attendees: Attendees::EMPTY }` | `Enrol { attendee: MemberId(1), standing: Membership::NotMember }` |
| rejected: Full | `Open { attendees: Attendees([MemberId(1), MemberId(2), MemberId(3), MemberId(4), MemberId(5), MemberId(6), MemberId(7), MemberId(8)]) }` | `Enrol { attendee: MemberId(1), standing: Membership::Member }` |

### Hold

*Staff hold the safety course: each member on it is certified.* Sent by: Staff. It changes `course`, an aggregate alone. Carries nothing. Its decision never rejects it (`errors: none`).

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Open (`course`) | always | **Given**: The course is given to the members on it, whom the event carries for its policy. It carries `attendees: Attendees`, given `course.attendees`. | Held, with `attendees` | reading `{ attendees }`: for each of `attendees`, `\|attendee: MemberId\|`, at once: `Certify(attendee)`; outside: `PrintCertificates(attendees)` |
| Held | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Given | `Open { attendees: Attendees([MemberId(1), MemberId(2)]) }` | `Hold` |

### Accredit

*Staff accredit a group trained elsewhere, carrying whether each of them is a member: each is certified, and the course stays as it is.* Sent by: Staff. It changes `course`, an aggregate alone. Carries: `members: Attendees`, `standing: Membership` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not a member | Only members are accredited. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Open or Held | if `command.standing == Membership::NotMember` | rejected: **Not a member** | stays |  |
|  | otherwise | **Accredited**: The group is accredited; the event carries its members for its policy. It carries `members: Attendees`, given `command.members`. | from Open: Open, with `attendees: course.attendees`; from Held: Held, with `attendees: course.attendees` | reading `{ members }`: for each of `members`, `\|member: MemberId\|`, at once: `Certify(member)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Accredited, from Open | `Open { attendees: Attendees::EMPTY }` | `Accredit { members: Attendees([MemberId(1), MemberId(2)]), standing: Membership::Member }` |
| Accredited, from Held | `Held { attendees: Attendees::EMPTY }` | `Accredit { members: Attendees([MemberId(1), MemberId(2)]), standing: Membership::Member }` |
| rejected: Not a member | `Open { attendees: Attendees::EMPTY }` | `Accredit { members: Attendees([MemberId(1), MemberId(2)]), standing: Membership::NotMember }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Open | itself, Held |  |
| Held | itself |  |

## Where it ends

Course is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a course: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the course waits for anything (`waiting`).

### When the staff sends Enrol

*Staff put a member on the safety course, carrying whether they are a member.*

```mermaid
flowchart LR
    a_Enrol(["Staff sends<br/>Enrol"])
    o_1_Enrolled["Enrolled<br/>Course stays Open"]
    n_2_nothing["Course is Held:<br/>nothing happens"]
    x_3_rejected{{"rejected:<br/>Not a member<br/>Full"}}
    a_Enrol --> o_1_Enrolled
    a_Enrol --> n_2_nothing
    a_Enrol --> x_3_rejected
```

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether the member put on the course joined, as the command says: the fact asks the store a question written by hand, the helper `spec_joined` and its code `joined`.* They read: `members`, through the formula written by hand `spec_joined`, which the store answers as a question of its own.

```rust
(command.standing == Membership::Member) == spec_joined(members, command)
```

### When the staff sends Hold

*Staff hold the safety course: each member on it is certified.*

```mermaid
flowchart TB
    a_Hold(["Staff sends<br/>Hold"])
    o_1_Given["Given<br/>Course becomes Held"]
    o_1_1_Certified["Certified<br/>Member becomes Rewarded"]
    n_1_2_nothing["Member is Rewarded:<br/>nothing happens"]
    r_1_3_PrintCertificates[/"Print certificates"/]
    n_2_nothing["Course is Held:<br/>nothing happens"]
    a_Hold --> o_1_Given
    o_1_Given ==>|"for each: Certify"| o_1_1_Certified
    o_1_Given ==>|"for each: Certify"| n_1_2_nothing
    o_1_Given -.->|"asks outside"| r_1_3_PrintCertificates
    a_Hold --> n_2_nothing
```

Also rejected when Certify, carried out at once for each element, finds no member under its key.

### When the staff sends Accredit

*Staff accredit a group trained elsewhere, carrying whether each of them is a member: each is certified, and the course stays as it is.*

```mermaid
flowchart TB
    a_Accredit(["Staff sends<br/>Accredit"])
    o_1_Accredited["Accredited<br/>Course stays Open or<br/>stays Held"]
    o_1_1_Certified["Certified<br/>Member becomes Rewarded"]
    n_1_2_nothing["Member is Rewarded:<br/>nothing happens"]
    x_2_rejected{{"rejected:<br/>Not a member"}}
    a_Accredit --> o_1_Accredited
    o_1_Accredited ==>|"for each: Certify"| o_1_1_Certified
    o_1_Accredited ==>|"for each: Certify"| n_1_2_nothing
    a_Accredit --> x_2_rejected
```

Also rejected when Certify, carried out at once for each element, finds no member under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether each member of the group joined, as the command says: the fact reads each by their key.* They read: for each element of `command.members`, one aggregate of `members`, by the key `member`.

```rust
(command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {
    Some(Joined) | Some(Rewarded) => true,
    Some(NotJoined) | None => false,
})
```

## Stories

Each story is a `scenario!` that sends a command to a course: one command, sent in a stated context, and everything that follows it, on these values.

### A member is put on the course

*Staff put the second member on the safety course; the fact reads them by their key.* The example of Enrol that the context names (`shown by`).

- Given: where the story "[A second member joins with another card](member.md#a-second-member-joins-with-another-card)" ends (`after a_second_member_joins_with_another_card`)
- When: Staff sends `Enrol { attendee: MemberId(2), standing: Membership::Member }`
- Then, what changes, everything else as it was: `Hire { course: Course::Open { attendees: Attendees([MemberId(2)]) } }`
- Events, in order: `Course: Enrol::Enrolled { attendees: Attendees([MemberId(2)]) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A second member is put on the course

*The first member is put on the course after the second.*

- Given: where the story "[A member is put on the course](#a-member-is-put-on-the-course)" ends (`after a_member_is_put_on_the_course`)
- When: Staff sends `Enrol { attendee: MemberId(1), standing: Membership::Member }`
- Then, what changes, everything else as it was: `Hire { course: Course::Open { attendees: Attendees([MemberId(2), MemberId(1)]) } }`
- Events, in order: `Course: Enrol::Enrolled { attendees: Attendees([MemberId(2), MemberId(1)]) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### The course is held and each member on it certified

*The course is held: each member on it is certified at once, in the order they enrolled, each under their own key, in the same unit of work.* The example of Hold that the context names (`shown by`).

- Given: where the story "[A second member is put on the course](#a-second-member-is-put-on-the-course)" ends (`after a_second_member_is_put_on_the_course`)
- When: Staff sends `Hold`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(1) => Member::Rewarded { card: Card(10) }, MemberId(2) => Member::Rewarded { card: Card(20) } }, course: Course::Held { attendees: Attendees([MemberId(2), MemberId(1)]) } }`
- Events, in order: `Course: Hold::Given { attendees: Attendees([MemberId(2), MemberId(1)]) }`, `Member(MemberId(2)): Certify::Certified`, `Member(MemberId(1)): Certify::Certified`
- Requests to the outside: `PrintCertificates(Attendees([MemberId(2), MemberId(1)]))`
- Put off: nothing
- The actor is told: `Done`

### A member on the course twice and rewarded before is left as they are

*A course with a member on it twice, rewarded before: their certification decides nothing, each time, and the other member's is carried out. The context is supposed: no command puts a member on the course twice in a history this short.*

- Given, supposed: a context written out, which no command is shown to reach (`supposing`): `Hire { members: { MemberId(1) => Member::Rewarded { card: Card(10) }, MemberId(2) => Member::Joined { card: Card(20) } }, course: Course::Open { attendees: Attendees([MemberId(1), MemberId(2), MemberId(1)]) }, rest: empty }`
- When: Staff sends `Hold`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(2) => Member::Rewarded { card: Card(20) } }, course: Course::Held { attendees: Attendees([MemberId(1), MemberId(2), MemberId(1)]) } }`
- Events, in order: `Course: Hold::Given { attendees: Attendees([MemberId(1), MemberId(2), MemberId(1)]) }`, `Member(MemberId(2)): Certify::Certified`
- Requests to the outside: `PrintCertificates(Attendees([MemberId(1), MemberId(2), MemberId(1)]))`
- Put off: nothing
- The actor is told: `Done`

### A group trained elsewhere is accredited

*A group trained elsewhere is accredited: each member of it is certified at once, in the order the command gives them, each under their own key; the fact reads each by their key.* The example of Accredit that the context names (`shown by`).

- Given: where the story "[A second member joins with another card](member.md#a-second-member-joins-with-another-card)" ends (`after a_second_member_joins_with_another_card`)
- When: Staff sends `Accredit { members: Attendees([MemberId(2), MemberId(1)]), standing: Membership::Member }`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(1) => Member::Rewarded { card: Card(10) }, MemberId(2) => Member::Rewarded { card: Card(20) } } }`
- Events, in order: `Course: Accredit::Accredited { members: Attendees([MemberId(2), MemberId(1)]) }`, `Member(MemberId(2)): Certify::Certified`, `Member(MemberId(1)): Certify::Certified`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
