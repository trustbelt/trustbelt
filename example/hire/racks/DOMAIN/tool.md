# Tool

*A tool on a rack.*

An aggregate of the bounded context [Racks](../DOMAIN.md); generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not stocked" as p_NotStocked
    state "Stocked" as p_Stocked
    [*] --> p_NotStocked : a new tool
    p_NotStocked --> p_Stocked : Stock<br/>Stocked
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not stocked (start) | Not stocked yet. | nothing |  |  |
| Stocked | On a rack, hired out at its rate. | `rate: Rate` |  |  |

## Commands

Each command that changes a tool (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Stock

*Staff put a tool on a rack, at its rate.* Sent by: Staff. It creates an aggregate in `tools` under the key `id: ToolId`. Carries: `rate: Rate`. Its decision never rejects it (`errors: none`); the frame rejects it where a tool already stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not stocked | always | **Stocked**: The tool is stocked. It carries `rate: Rate`, given `command.rate`. | Stocked, with `rate` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Stocked | `NotStocked` | `Stock { rate: Rate(5) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not stocked | itself, Stocked |  |
| Stocked (`before`) | itself (`after`) | `after.rate == before.rate` |

## Where it ends

Tool is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a tool: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the tool waits for anything (`waiting`).

### When the staff sends Stock

*Staff put a tool on a rack, at its rate.*

```mermaid
flowchart TB
    a_Stock(["Staff sends<br/>Stock"])
    o_1_Stocked["Stocked<br/>Tool becomes Stocked"]
    a_Stock --> o_1_Stocked
```

Also rejected when a tool already stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a tool: one command, sent in a stated context, and everything that follows it, on these values.

### A tool is stocked

*Staff stock the first tool at five pence a day.* The example of Stock that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Stock(ToolId(1)) { rate: Rate(5) }`
- Then, what changes, everything else as it was: `Racks { tools: { ToolId(1) => Tool::Stocked { rate: Rate(5) } } }`
- Events, in order: `Tool(ToolId(1)): Stock::Stocked { rate: Rate(5) }`
- Requests to the outside: nothing
- The actor is told: `Done`
