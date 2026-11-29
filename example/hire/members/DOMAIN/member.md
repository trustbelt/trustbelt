# Member

*A member of the tool hire.*

An aggregate of the bounded context [Members](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not joined" as p_NotJoined
    state "Joined" as p_Joined
    state "Rewarded" as p_Rewarded
    [*] --> p_NotJoined : a new member
    p_NotJoined --> p_Joined : Join<br/>Joined
    p_Joined --> p_Rewarded : Reward<br/>Rewarded
    p_Rewarded --> p_Rewarded : Reward<br/>Kept
    p_Joined --> p_Rewarded : Certify<br/>Certified
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not joined (start) | Not a member yet. | nothing |  |  |
| Joined | A member, enrolled by a member of staff. | `by: StaffId` |  |  |
| Rewarded | Rewarded, for a first collection or for the safety course. | `by: StaffId` |  |  |

## Commands

Each command that changes a member (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Join

*A member of staff enrols a member. `by` is who enrols them.* Sent by: Staff who is `command.by`. It creates an aggregate in `members` under the key `id: MemberId`. Carries: `by: StaffId`. Its decision never rejects it (`errors: none`); the frame rejects it where a member already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not joined | always | **Joined**: The member joined. It carries `by: StaffId`, given `command.by`. | Joined, with `by` | outside: `TellMember(id)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Joined | `NotJoined` | `Join { by: StaffId(2) }` |

### Reward

*Rewards a member for a booking collected: one who joined is rewarded, and one rewarded before stays so.* An internal command, carried out only by the policy of an event. It changes an aggregate of `members` under the key `id: MemberId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no member stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Joined | always | **Rewarded**: The member is rewarded. | Rewarded, with `by: member.by` | nothing |
| Rewarded | always | **Kept**: The member was rewarded before, and stays so. | as above | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Rewarded | `Joined { by: StaffId(2) }` | `Reward` |
| Kept | `Rewarded { by: StaffId(2) }` | `Reward` |

### Certify

*Certifies a member who finished the safety course: one who joined is rewarded for it, and one rewarded before stays as they are.* An internal command, carried out only by the policy of an event. It changes an aggregate of `members` under the key `id: MemberId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no member stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Joined | always | **Certified**: The member is certified, and rewarded for it. | Rewarded, with `by: member.by` | nothing |
| Rewarded | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Certified | `Joined { by: StaffId(2) }` | `Certify` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not joined | itself, Joined, Rewarded |  |
| Joined (`before`) | Rewarded (`after`) | `after.by == before.by` |
| Joined or Rewarded (`before`) | itself (`after`) | `after.by == before.by` |

## Where it ends

Member is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a member: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the member waits for anything (`waiting`).

### When the staff sends Join

*A member of staff enrols a member. `by` is who enrols them.*

```mermaid
flowchart TB
    a_Join(["Staff sends<br/>Join"])
    o_1_Joined["Joined<br/>Member becomes Joined"]
    r_1_1_TellMember[/"Tell member"/]
    a_Join --> o_1_Joined
    o_1_Joined -.->|"asks outside"| r_1_1_TellMember
```

Also rejected when a member already stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a member: one command, sent in a stated context, and everything that follows it, on these values.

### A member joins

*Staff enrol member one, who is told.* The example of Join that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff `StaffId(2)` sends `Join(MemberId(1)) { by: StaffId(2) }`
- Then, what changes, everything else as it was: `Members { members: { MemberId(1) => Member::Joined { by: StaffId(2) } } }`
- Events, in order: `Member(MemberId(1)): Join::Joined { by: StaffId(2) }`
- Requests to the outside: `TellMember(MemberId(1))`
- The actor is told: `Done`
