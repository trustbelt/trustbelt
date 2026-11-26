# Member

*A member of the hire shop.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not joined" as p_NotJoined
    state "Joined" as p_Joined
    state "Rewarded" as p_Rewarded
    [*] --> p_NotJoined : a new member
    p_NotJoined --> p_Joined : Join<br/>Joined
    p_Joined --> p_Rewarded : Reward<br/>Rewarded
    p_Joined --> p_Rewarded : Certify<br/>Certified
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not joined (start) | Not a member yet. | nothing |  |  |
| Joined | A member, with the card they joined with. | `card: Card` |  |  |
| Rewarded | Rewarded for a first collection. | `card: Card` |  |  |

## Commands

Each command that changes a member (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Join

*Join with a card, carrying whether some member already holds it.* Sent by: Staff. It creates an aggregate in `members` under the key `id: MemberId`. Carries: `card: Card`, `card_use: CardUse` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Card taken | Another member holds the card. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not joined | if `command.card_use == CardUse::Taken` | rejected: **Card taken** | stays |  |
|  | otherwise | **Joined**: The member joined with their card. It carries `card: Card`, given `command.card`. | Joined, with `card` | nothing |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Joined | `NotJoined` | `Join { card: Card(10), card_use: CardUse::Free }` |
| rejected: Card taken | `NotJoined` | `Join { card: Card(10), card_use: CardUse::Taken }` |

### Reward

*Reward a member for a first collection.* An internal command, carried out only by the policy of an event. It is attempted after Collected of [Collect](booking.md#collect). It changes an aggregate of `members` under the key `id: MemberId`. Carries nothing.

| Error | What it means |
|---|---|
| Already rewarded | A member is rewarded once; a later collection tries and is rejected. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Joined | always | **Rewarded**: The member is rewarded, and keeps their card. | Rewarded, with `card: member.card` | nothing |
| Rewarded | always | rejected: **Already rewarded** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Rewarded | `Joined { card: Card(10) }` | `Reward` |
| rejected: Already rewarded | `Rewarded { card: Card(10) }` | `Reward` |

### Certify

*Certify a member who took the safety course: a member who joined is rewarded, and one rewarded before stays as they are.* An internal command, carried out only by the policy of an event. It is carried out at once for each element of a list after Given of [Hold](course.md#hold); carried out at once for each element of a list after Accredited of [Accredit](course.md#accredit). It changes an aggregate of `members` under the key `id: MemberId`. Carries nothing. Its decision never rejects it (`errors: none`); the frame rejects it where no member stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Joined | always | **Certified**: The member is rewarded for the course, and keeps their card. | Rewarded, with `card: member.card` | nothing |
| Rewarded | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Certified | `Joined { card: Card(10) }` | `Certify` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not joined | itself, Joined, Rewarded |  |
| Joined (`before`) | Rewarded (`after`) | `after.card == before.card` |
| Joined or Rewarded (`before`) | itself (`after`) | `after.card == before.card` |

## Where it ends

Member is no process: it has no terminal state and never ends (`terminal: none`).

## What happens when a command is sent

One tree for each external command sent to a member: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor is told: done. No state of the member waits for anything (`waiting`).

### When the staff sends Join

*Join with a card, carrying whether some member already holds it.*

```mermaid
flowchart TB
    a_Join(["Staff sends<br/>Join"])
    o_1_Joined["Joined<br/>Member becomes Joined"]
    x_2_rejected{{"rejected:<br/>Card taken"}}
    a_Join --> o_1_Joined
    a_Join --> x_2_rejected
```

Also rejected when a member already stands under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether a member who joined holds the card already, as the command says: the fact walks every member.* They read: every aggregate of `members`.

```rust
(command.card_use == CardUse::Taken) == members.any(|member| match member {
    Joined(held) | Rewarded(held) => held.card == command.card,
    NotJoined => false,
})
```

## Stories

Each story is a `scenario!` that sends a command to a member: one command, sent in a stated context, and everything that follows it, on these values.

### A member joins with a card nobody holds

*A member joins with a card, in a hire shop where nothing happened yet; the fact walks every member, of whom there is none.* The example of Join that the context names (`shown by`).

- Given: the context before anything happened (`initial`)
- When: Staff sends `Join(MemberId(1)) { card: Card(10), card_use: CardUse::Free }`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(1) => Member::Joined { card: Card(10) } } }`
- Events, in order: `Member(MemberId(1)): Join::Joined { card: Card(10) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A second member joins with another card

*A second member joins with a card no other member holds; the fact walks every member and finds another card.*

- Given: where the story "[A member joins with a card nobody holds](#a-member-joins-with-a-card-nobody-holds)" ends (`after a_member_joins_with_a_card_nobody_holds`)
- When: Staff sends `Join(MemberId(2)) { card: Card(20), card_use: CardUse::Free }`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(2) => Member::Joined { card: Card(20) } } }`
- Events, in order: `Member(MemberId(2)): Join::Joined { card: Card(20) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### A card another member holds is rejected

*A card another member holds: the fact says so, and the decision rejects the command.*

- Given: where the story "[A member joins with a card nobody holds](#a-member-joins-with-a-card-nobody-holds)" ends (`after a_member_joins_with_a_card_nobody_holds`)
- When: Staff sends `Join(MemberId(2)) { card: Card(10), card_use: CardUse::Taken }`
- It is rejected: the decision of Join rejects it with Card taken (`rejected: Join::CardTaken`).

### A member who joined cannot join again

*A member who joined already joins again: the frame refuses the command before any decision, since a member stands under the key it creates.*

- Given: where the story "[A member joins with a card nobody holds](#a-member-joins-with-a-card-nobody-holds)" ends (`after a_member_joins_with_a_card_nobody_holds`)
- When: Staff sends `Join(MemberId(1)) { card: Card(30), card_use: CardUse::Free }`
- It is rejected elsewhere than by its own decision, by the frame (`rejected: AlreadyExists`): an aggregate stands already under the key of a command that creates one. Nothing changes.
