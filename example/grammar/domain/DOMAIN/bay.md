# Bay

*A bay of the yard, rented to keep tools in: as wide and deep as the yard allows, made narrower, never wider, until it is vacated.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not rented" as p_NotRented
    state "Rented" as p_Rented
    state "Vacated" as p_Vacated
    [*] --> p_NotRented : a new bay
    p_NotRented --> p_Rented : Rent<br/>Rented
    p_Rented --> p_Rented : Narrow<br/>Narrowed
    p_Rented --> p_Vacated : Vacate<br/>Vacated
    p_Vacated --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not rented (start) | Not rented yet: the bay before its first event. | nothing |  |  |
| Rented | Rented, at least a metre on each side, and covering at most a square of the yard's side. | `width: Metres`; `depth: Metres` | `width.at_least_one() && depth.at_least_one() && width.area(depth) <= Metres::LONGEST.area(Metres::LONGEST)` | `Rented { width: Metres::NONE, depth: Metres(3) }` |
| Vacated (end) | Vacated. Nothing more happens to it. | nothing |  |  |

## Commands

Each command that changes a bay (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Rent

*Rent a bay of the yard, as wide and deep as the yard allows.* Sent by: Staff. It creates an aggregate in `bays` under the key `id: BayId`. Carries: `width: Metres`, `depth: Metres`.

| Error | What it means |
|---|---|
| Does not fit | The bay asked for is less than a metre on a side, or longer on a side than the yard. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not rented | if `command.width.at_least_one() && command.depth.at_least_one() && command.width <= Metres::LONGEST && command.depth <= Metres::LONGEST` | **Rented**: The bay is rented. It carries `width: Metres`, given `command.width`; `depth: Metres`, given `command.depth`. | Rented, with `width, depth` | nothing |
|  | otherwise | rejected: **Does not fit** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Rented | `NotRented` | `Rent { width: Metres(2), depth: Metres(3) }` |
| rejected: Does not fit | `NotRented` | `Rent { width: Metres(200), depth: Metres(3) }` |

### Narrow

*Make a rented bay narrower.* Sent by: Staff. It changes an aggregate of `bays` under the key `id: BayId`. Carries: `width: Metres`.

| Error | What it means |
|---|---|
| Not narrower | The width asked is less than a metre, or no narrower than the bay. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Rented (`bay`) | if `command.width.at_least_one() && command.width < bay.width` | **Narrowed**: The bay is as narrow as asked, which is narrower than it was. It carries `width: Metres`, given `command.width`. | Rented, with `width: bay.width.shorter_of(width), depth: bay.depth` | nothing |
|  | otherwise | rejected: **Not narrower** | stays |  |
| Vacated | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Narrowed | `Rented { width: Metres(2), depth: Metres(3) }` | `Narrow { width: Metres(1) }` |
| rejected: Not narrower | `Rented { width: Metres(2), depth: Metres(3) }` | `Narrow { width: Metres(2) }` |

### Vacate

*Vacate a rented bay.* Sent by: Staff. It changes an aggregate of `bays` under the key `id: BayId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no bay stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Rented | always | **Vacated**: The bay is vacated. | Vacated | nothing |
| Vacated | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Vacated | `Rented { width: Metres(2), depth: Metres(3) }` | `Vacate` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not rented | itself, Rented, Vacated |  |
| Rented (`before`) | itself (`after`) | `after.width.area(after.depth) <= before.width.area(before.depth)` |
| Rented | Vacated |  |
| Vacated (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of a bay (Vacated).

| In state | Steps left |
|---|---|
| Not rented | `Metres::LONGEST.area(Metres::LONGEST) + 2` |
| Rented (`bay`) | `bay.width.area(bay.depth) + 1` |

## What happens when a command is sent

One tree for each external command sent to a bay: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told: done. No state of the bay waits for anything (`waiting`).

### When the staff sends Rent

*Rent a bay of the yard, as wide and deep as the yard allows.*

```mermaid
flowchart TB
    a_Rent(["Staff sends<br/>Rent"])
    o_1_Rented["Rented<br/>Bay becomes Rented"]
    x_2_rejected{{"rejected:<br/>Does not fit"}}
    a_Rent --> o_1_Rented
    a_Rent --> x_2_rejected
```

Also rejected when a bay already stands under its key.

### When the staff sends Narrow

*Make a rented bay narrower.*

```mermaid
flowchart LR
    a_Narrow(["Staff sends<br/>Narrow"])
    o_1_Narrowed["Narrowed<br/>Bay stays Rented"]
    n_2_nothing["Bay is Vacated:<br/>nothing happens"]
    x_3_rejected{{"rejected:<br/>Not narrower"}}
    a_Narrow --> o_1_Narrowed
    a_Narrow --> n_2_nothing
    a_Narrow --> x_3_rejected
```

Also rejected when no bay stands under its key.

### When the staff sends Vacate

*Vacate a rented bay.*

```mermaid
flowchart TB
    a_Vacate(["Staff sends<br/>Vacate"])
    o_1_Vacated["Vacated<br/>Bay becomes Vacated"]
    n_2_nothing["Bay is Vacated:<br/>nothing happens"]
    a_Vacate --> o_1_Vacated
    a_Vacate --> n_2_nothing
```

Also rejected when no bay stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a bay: one command, sent in a stated context, and everything that follows it, on these values.

### A bay of the yard is rented

*Staff rent a bay of the yard, two metres wide and three deep.* The example of Rent that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Rent(BayId(1)) { width: Metres(2), depth: Metres(3) }`
- Then, what changes, everything else as it was: `Hire { bays: { BayId(1) => Bay::Rented { width: Metres(2), depth: Metres(3) } } }`
- Events, in order: `Bay(BayId(1)): Rent::Rented { width: Metres(2), depth: Metres(3) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A rented bay is made narrower

*Staff make the bay a metre wide.* The example of Narrow that the context names (`shown by`).

- Given: where the story "[A bay of the yard is rented](#a-bay-of-the-yard-is-rented)" ends (`after a_bay_of_the_yard_is_rented`)
- When: Staff sends `Narrow(BayId(1)) { width: Metres(1) }`
- Then, what changes, everything else as it was: `Hire { bays: { BayId(1) => Bay::Rented { width: Metres(1), ..before } } }`
- Events, in order: `Bay(BayId(1)): Narrow::Narrowed { width: Metres(1) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A rented bay is vacated

*Staff vacate the bay.* The example of Vacate that the context names (`shown by`).

- Given: where the story "[A bay of the yard is rented](#a-bay-of-the-yard-is-rented)" ends (`after a_bay_of_the_yard_is_rented`)
- When: Staff sends `Vacate(BayId(1))`
- Then, what changes, everything else as it was: `Hire { bays: { BayId(1) => Bay::Vacated } }`
- Events, in order: `Bay(BayId(1)): Vacate::Vacated`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`
