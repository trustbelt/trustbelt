# Members

*The members of the tool hire, by their number.*

Generated from the blocks of `members` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the members asks of the outside.

```mermaid
flowchart TB
    c_Staff(["Staff"])
    s_Member["Member"]
    out_Members(["Outside the members"])
    c_Staff -->|"Join"| s_Member
    s_Member -.->|"Tell member"| out_Members
```

A solid arrow is a command an actor sends; a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Staff | `StaffId` | A member of staff, signed in: the number they signed in under. | Join |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Staff(command.by)` of Join.

What the members holds:

| Field | Holds | Under the key |
|---|---|---|
| `members` | Member | `MemberId` |

What the members asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Tell member | Tell a member they joined. | `MemberId` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the member `Member(id)` is Joined or Rewarded | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Member](DOMAIN/member.md): A member of the tool hire.

## The invariants of the bounded context

The bounded context has no invariant across its aggregates (`invariants: none`).

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Join | in one step |

## The helper formulas

A condition above may call a formula written by hand beside the blocks, a `spec fn`; what the formula says is part of the condition. Each such formula is here, with its doc comment and as written, and so is each formula one of them calls.

### `spec_has_joined`

Whether `member` joined: stored among `members`, and not in the state Not joined.

```rust
pub open spec fn spec_has_joined(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && !(members[member] is NotJoined)
}
```

## The value objects

The bounded context declares no value object of its own: it uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`hire-values`](../values/DOMAIN.md).
