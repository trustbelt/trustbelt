# Racks

*The tools of the tool hire, by their number.*

Generated from the blocks of `racks` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the racks asks of the outside.

```mermaid
flowchart TB
    c_Staff(["Staff"])
    s_Tool["Tool"]
    c_Staff -->|"Stock"| s_Tool
```

A solid arrow is a command an actor sends.

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Staff | nothing | A member of staff, signed in. | Stock |

What the racks holds:

| Field | Holds | Under the key |
|---|---|---|
| `tools` | Tool | `ToolId` |

The racks asks nothing of the outside (`requests` is empty).

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the tool `Tool(id)` is Stocked | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Tool](DOMAIN/tool.md): A tool on a rack.

## The invariants of the bounded context

The bounded context has no invariant across its aggregates (`invariants: none`).

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Stock | in one step |

## The value objects

The bounded context declares no value object of its own: it uses, as its own, the values of the crates of shared values it depends on, each listed in the document of its crate: [`hire-values`](../values/DOMAIN.md).
