# Rack

*A rack of the tools the shop hires out, each at its rate, which is never over the most a tool is hired for.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Rack" as p_Rack
    [*] --> p_Rack : a new rack
    p_Rack --> p_Rack : Stock<br/>Stocked
    p_Rack --> p_Rack : Withdraw<br/>Withdrawn
    p_Rack --> p_Rack : Reprice<br/>Repriced
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Rack (start) | The one state of a rack: what it holds is the whole aggregate. | `tools: Tools`, at first `Tools::EMPTY` | `tools.all(\|tool: Tool\| tool.rate <= Money::LIMIT)` | `Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(2000000) }]) }` |

## Commands

Each command that changes a rack (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Stock

*Staff put up a rack with its tools.* Sent by: Staff. It creates an aggregate in `racks` under the key `id: RackId`. Carries: `tools: Tools`.

| Error | What it means |
|---|---|
| Too dear | A tool's rate is over the most a tool is hired for. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Rack | if `command.tools.all(\|tool: Tool\| tool.rate <= Money::LIMIT)` | **Stocked**: The rack holds the tools the command carries. It carries `tools: Tools`, given `command.tools`. | Rack, with `tools` | nothing |
|  | otherwise | rejected: **Too dear** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Stocked | `Rack { tools: Tools::EMPTY }` | `Stock { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }]) }` |
| rejected: Too dear | `Rack { tools: Tools::EMPTY }` | `Stock { tools: Tools([Tool { id: ToolId(1), rate: Money(2000000) }]) }` |

### Withdraw

*Staff take a tool off its rack, by its number: the list has no place to name, so the tool goes by a condition.* Sent by: Staff. It changes an aggregate of `racks` under the key `id: RackId`. Carries: `tool: ToolId`. Its decision never rejects it (`errors: none`); the frame rejects it where no rack stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Rack (`rack`) | if `rack.tools.any(\|held: Tool\| held.id == command.tool)` | **Withdrawn**: The tool is off the rack, and the other tools stay in the order they were: the event carries the tool taken off, and the arrow takes it off by a condition. It carries `tool: ToolId`, given `command.tool`. | Rack, with `tools: rack.tools.without(\|held: Tool\| held.id == tool)` | nothing |
|  | otherwise | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Withdrawn | `Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }` | `Withdraw { tool: ToolId(1) }` |

### Reprice

*Staff change the rate of a tool on its rack, by its number. The decision reads the tool by its number with `first`: a tool not on the rack reads as one already at the new rate, so that, as a tool at its rate, nothing changes.* Sent by: Staff. It changes an aggregate of `racks` under the key `id: RackId`. Carries: `tool: ToolId`, `rate: Money`.

| Error | What it means |
|---|---|
| Too dear | The new rate is over the most a tool is hired for. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Rack (`rack`) | if `command.rate > Money::LIMIT` | rejected: **Too dear** | stays |  |
|  | else if `rack.tools.first(\|held: Tool\| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate == command.rate` | nothing happens | stays |  |
|  | otherwise | **Repriced**: The tool is at its new rate, and the other tools as they were, in the same order. It carries `tool: ToolId`, given `command.tool`; `rate: Money`, given `command.rate`. | Rack, with `tools: rack.tools.replacing(\|held: Tool\| held.id == tool, \|held: Tool\| Tool { id: held.id, rate })` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Repriced | `Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }` | `Reprice { tool: ToolId(1), rate: Money(6) }` |
| rejected: Too dear | `Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }` | `Reprice { tool: ToolId(1), rate: Money(2000000) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Rack | itself |  |

## Where it ends

Rack is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a rack: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the rack waits for anything (`waiting`).

### When the staff sends Stock

*Staff put up a rack with its tools.*

```mermaid
flowchart TB
    a_Stock(["Staff sends<br/>Stock"])
    o_1_Stocked["Stocked<br/>Rack stays Rack"]
    x_2_rejected{{"rejected:<br/>Too dear"}}
    a_Stock --> o_1_Stocked
    a_Stock --> x_2_rejected
```

Also rejected when a rack already stands under its key.

### When the staff sends Withdraw

*Staff take a tool off its rack, by its number: the list has no place to name, so the tool goes by a condition.*

```mermaid
flowchart TB
    a_Withdraw(["Staff sends<br/>Withdraw"])
    o_1_Withdrawn["Withdrawn<br/>Rack stays Rack"]
    n_2_nothing["Rack is Rack:<br/>sometimes nothing happens"]
    a_Withdraw --> o_1_Withdrawn
    a_Withdraw --> n_2_nothing
```

Also rejected when no rack stands under its key.

### When the staff sends Reprice

*Staff change the rate of a tool on its rack, by its number. The decision reads the tool by its number with `first`: a tool not on the rack reads as one already at the new rate, so that, as a tool at its rate, nothing changes.*

```mermaid
flowchart LR
    a_Reprice(["Staff sends<br/>Reprice"])
    o_1_Repriced["Repriced<br/>Rack stays Rack"]
    n_2_nothing["Rack is Rack:<br/>sometimes nothing happens"]
    x_3_rejected{{"rejected:<br/>Too dear"}}
    a_Reprice --> o_1_Repriced
    a_Reprice --> n_2_nothing
    a_Reprice --> x_3_rejected
```

Also rejected when no rack stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a rack: one command, sent in a stated context, and everything that follows it, on these values.

### A rack is stocked

*Staff put up a rack with two tools, in a hire shop where nothing happened yet.* The example of Stock that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Stock(RackId(1)) { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }`
- Then, what changes, everything else as it was: `Hire { racks: { RackId(1) => Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) } } }`
- Events, in order: `Rack(RackId(1)): Stock::Stocked { tools: Tools([Tool { id: ToolId(1), rate: Money(5) }, Tool { id: ToolId(2), rate: Money(7) }]) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A tool is taken off its rack

*The first tool is taken off the rack; the second stays, and is the first on it now.* The example of Withdraw that the context names (`shown by`).

- Given: where the story "[A rack is stocked](#a-rack-is-stocked)" ends (`after a_rack_is_stocked`)
- When: Staff sends `Withdraw(RackId(1)) { tool: ToolId(1) }`
- Then, what changes, everything else as it was: `Hire { racks: { RackId(1) => Rack { tools: Tools([Tool { id: ToolId(2), rate: Money(7) }]) } } }`
- Events, in order: `Rack(RackId(1)): Withdraw::Withdrawn { tool: ToolId(1) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A tool on a rack is repriced

*The first tool gets a new rate, in its place; the second is as it was.* The example of Reprice that the context names (`shown by`).

- Given: where the story "[A rack is stocked](#a-rack-is-stocked)" ends (`after a_rack_is_stocked`)
- When: Staff sends `Reprice(RackId(1)) { tool: ToolId(1), rate: Money(6) }`
- Then, what changes, everything else as it was: `Hire { racks: { RackId(1) => Rack { tools: Tools([Tool { id: ToolId(1), rate: Money(6) }, Tool { id: ToolId(2), rate: Money(7) }]) } } }`
- Events, in order: `Rack(RackId(1)): Reprice::Repriced { tool: ToolId(1), rate: Money(6) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
