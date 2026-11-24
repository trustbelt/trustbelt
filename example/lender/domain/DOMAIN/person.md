# Person

*A person: not registered yet, so the lender knows nothing of them, or registered with the digest of their PAN.*

An aggregate of the bounded context [Lender](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not registered" as p_NotRegistered
    state "Registered" as p_Registered
    [*] --> p_NotRegistered : a new person
    p_NotRegistered --> p_Registered : Register<br/>Registered
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not registered (start) | Not registered: the lender knows nothing of this person. | nothing |  |  |
| Registered | Registered with the digest of their PAN, which never changes. | `pan: PanDigest` |  |  |

## Commands

Each command that changes a person (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Register

*A person registers with the digest of their PAN, carrying whether someone already registered it; the unit of work checks the fact against every registered person.* Sent by: System. It creates an aggregate in `people` under the key `id: PersonId`. Carries: `pan: PanDigest`, `taken: PanUse` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Pan taken | A PAN belongs to one person: two records with the same PAN would let one person hold two loans at once. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not registered | if `command.taken == PanUse::Taken` | rejected: **Pan taken** | stays |  |
|  | otherwise | **Registered**: The person is registered with their PAN. It carries `pan: PanDigest`, given `command.pan`. | Registered, with `pan` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Registered | `NotRegistered` | `Register { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) }, taken: PanUse::Free }` |
| rejected: Pan taken | `NotRegistered` | `Register { pan: PanDigest { high: DigestHalf(1), low: DigestHalf(2) }, taken: PanUse::Taken }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not registered | itself, Registered |  |
| Registered (`before`) | itself (`after`) | `after.pan == before.pan` |

## Where it ends

Person is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a person: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the person waits for anything (`waiting`).

### When the system sends Register

*A person registers with the digest of their PAN, carrying whether someone already registered it; the unit of work checks the fact against every registered person.*

```mermaid
flowchart TB
    a_Register(["System sends<br/>Register"])
    o_1_Registered["Registered<br/>Person becomes Registered"]
    x_2_rejected{{"rejected:<br/>Pan taken"}}
    a_Register --> o_1_Registered
    a_Register --> x_2_rejected
```

Also rejected when a person already stands under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether a registered person holds the PAN already, as the command says: the fact walks every person.* They read: every aggregate of `people`.

```rust
(command.taken == PanUse::Taken) == people.any(|person| match person {
    Registered(registered) => registered.pan == command.pan,
    NotRegistered => false,
})
```

## Stories

Each story is a `scenario!` that sends a command to a person: one command, sent in a stated context, and everything that follows it, on these values.

### Registering records the person

*The system registers the person, whose PAN is free.* The example of Register that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: System sends `Register(PersonId(1)) { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) }, taken: PanUse::Free }`
- Then, what changes, everything else as it was: `Lender { people: { PersonId(1) => Person::Registered { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) } } } }`
- Events, in order: `Person(PersonId(1)): Register::Registered { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) } }`
- Requests to the outside: nothing
- The actor is told: `Done`

### Registering a pan already registered as free is untrue

*Registering another person with the PAN already registered, as free, is untrue.*

- Given: where the story "[Registering records the person](#registering-records-the-person)" ends (`after registering_records_the_person`)
- When: System sends `Register(PersonId(2)) { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) }, taken: PanUse::Free }`
- The facts it carries are not true of what is stored, so the unit of work turns it away before any step (`untrue`).

### Registering a pan already registered as taken is rejected

*Registering another person with the PAN already registered, telling truly that it is taken, is rejected: a PAN belongs to one person.*

- Given: where the story "[Registering records the person](#registering-records-the-person)" ends (`after registering_records_the_person`)
- When: System sends `Register(PersonId(2)) { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) }, taken: PanUse::Taken }`
- It is rejected: the decision of Register rejects it with Pan taken (`rejected: Register::PanTaken`).
