# Booking

*A booking of a tool: requested, reviewed, accepted and collected, or expired. Every state past the first holds the member, though an expired booking does not need them: a state may hold more than its own decisions read, so that an invariant can still be said of it.*

An aggregate of the bounded context [Hire](../DOMAIN.md), which also prints [the helper formulas](../DOMAIN.md#the-helper-formulas) its conditions call; generated, do not edit.

```mermaid
stateDiagram-v2
    direction TB
    state "Not requested" as p_NotRequested
    state "Requested" as p_Requested
    state "Quoted" as p_Quoted
    state "Referred" as p_Referred
    state "Accepted" as p_Accepted
    state "Collected" as p_Collected
    state "Expired" as p_Expired
    [*] --> p_NotRequested : a new booking
    p_NotRequested --> p_Requested : Ask<br/>Requested
    p_Requested --> p_Quoted : Review<br/>Quoted
    p_Requested --> p_Referred : Review<br/>Referred
    p_Quoted --> p_Accepted : Accept<br/>Accepted
    p_Accepted --> p_Collected : Collect<br/>Collected
    p_Requested --> p_Expired : Expire<br/>Expired
    p_Quoted --> p_Expired : Expire<br/>Expired
    p_Referred --> p_Expired : Expire<br/>Expired
    p_Accepted --> p_Expired : Expire<br/>Expired
    p_Collected --> [*]
    p_Expired --> [*]
```

| State | What it means | Holds | Invariant | A value it refuses |
|---|---|---|---|---|
| Not requested (start) | Nobody asked for the tool yet: the booking before its first event. | nothing |  |  |
| Requested | Waits for a review until its due day. | `member: MemberId`; `due: Day` |  |  |
| Quoted | Waits for the member to accept the price until its due day. | `member: MemberId`; `price: Money`; `due: Day` | `price <= Money::LIMIT` | `Quoted { member: MemberId(1), price: Money(2000000), due: Day(1) }` |
| Referred | Waits for someone senior until its due day. | `member: MemberId`; `due: Day` |  |  |
| Accepted | Waits for the member to collect the tool until its due day. | `member: MemberId`; `price: Money`; `due: Day` | `price <= Money::LIMIT` | `Accepted { member: MemberId(1), price: Money(2000000), due: Day(1) }` |
| Collected (end) | The member collected the tool, at its price. Nothing more happens to it. | `member: MemberId`; `price: Money` | `price <= Money::LIMIT` | `Collected { member: MemberId(1), price: Money(2000000) }` |
| Expired (end) | The due day passed with nothing done. Nothing more happens to it. | `member: MemberId` |  |  |

## Commands

Each command that changes a booking (`handles`): who sends it, its errors, its decision, where each event goes and what its policy issues, and its examples, each of which gives what it names.

### Ask

*A member asks for a tool, carrying whether they are a member.* Sent by: Customer who is `command.member`. It creates an aggregate in `bookings` under the key `id: BookingId`. Carries: `member: MemberId`, `today: Day`, `membership: Membership` (from facts: the application reads it from the context, and the fact of the command holds it true).

| Error | What it means |
|---|---|
| Not a member | Only a member asks for a tool. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Not requested | if `command.membership == Membership::NotMember` | rejected: **Not a member** | stays |  |
|  | otherwise | **Requested**: The booking waits for a review until a week from today. It carries `member: MemberId`, given `command.member`; `due: Day`, given `command.today.week_later()`. | Requested, with `member, due` | reading `{ due }`: outside: `WakeOn(id, due)` |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Requested | `NotRequested` | `Ask { member: MemberId(1), today: Day(1), membership: Membership::Member }` |
| rejected: Not a member | `NotRequested` | `Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember }` |

### Review

*A reviewer quotes a price or refers the booking.* Sent by: Staff. It changes an aggregate of `bookings` under the key `id: BookingId`. Carries: `verdict: Verdict`, `price: Money`.

| Error | What it means |
|---|---|
| Too dear | The price quoted is over the most a tool is hired for. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Requested | if `command.verdict == Verdict::Refer` | **Referred**: The booking is referred to someone senior, and waits for them until its due day. | Referred, with `member: booking.member, due: booking.due` | nothing |
|  | else if `command.price <= Money::LIMIT` | **Quoted**: The price is quoted; the arrow reads it from the event and the rest from the state. It carries `price: Money`, given `command.price`. | Quoted, with `member: booking.member, price, due: booking.due` | nothing |
|  | otherwise | rejected: **Too dear** | stays |  |
| Quoted, Referred, Accepted, Collected or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Quoted | `Requested { member: MemberId(1), due: Day(8) }` | `Review { verdict: Verdict::Quote, price: Money(5) }` |
| Referred | `Requested { member: MemberId(1), due: Day(8) }` | `Review { verdict: Verdict::Refer, price: Money(5) }` |
| rejected: Too dear | `Requested { member: MemberId(1), due: Day(8) }` | `Review { verdict: Verdict::Quote, price: Money(2000000) }` |

### Accept

*The member accepts the price.* Sent by: Customer who is `command.member`. It changes an aggregate of `bookings` under the key `id: BookingId`. Carries: `member: MemberId`, `today: Day`.

| Error | What it means |
|---|---|
| Not theirs | Only the member who asked accepts; this is decided first. |
| Too late | The due day has passed; decided only for the member who asked. |
| Not quoted | Only a quoted price is accepted. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Quoted (`booking`) | if `command.member != booking.member` | rejected: **Not theirs** | stays |  |
|  | else if `command.today > booking.due` | rejected: **Too late** | stays |  |
|  | otherwise | **Accepted**: The member accepted the price; the booking waits for them to collect the tool. | Accepted, with `member: booking.member, price: booking.price, due: booking.due` | nothing |
| Requested or Referred | always | rejected: **Not quoted** | stays |  |
| Accepted, Collected or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Accepted | `Quoted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Accept { member: MemberId(1), today: Day(2) }` |
| rejected: Not theirs | `Quoted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Accept { member: MemberId(2), today: Day(9) }` |
| rejected: Too late | `Quoted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Accept { member: MemberId(1), today: Day(9) }` |
| rejected: Not quoted | `Requested { member: MemberId(1), due: Day(8) }` | `Accept { member: MemberId(1), today: Day(2) }` |

### Collect

*The member collects the tool.* Sent by: Staff. It changes an aggregate of `bookings` under the key `id: BookingId`. Carries nothing.

| Error | What it means |
|---|---|
| Not accepted | Only an accepted booking is collected. |

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Accepted (`booking`) | always | **Collected**: Collected; the event carries the member and the price for its policy. It carries `member: MemberId`, given `booking.member`; `price: Money`, given `booking.price`. | Collected, with `member, price` | reading `{ member, price }`: at once: `Take(id) { amount: price }`; attempted: `Reward(member)`; later: `Settle(TillId::COUNTER) { amount: price }`, because hot aggregate; outside: `HandOver(id)` |
| Collected | always | nothing happens | stays |  |
| Requested, Quoted, Referred or Expired | always | rejected: **Not accepted** | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Collected | `Accepted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Collect` |
| rejected: Not accepted | `Quoted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Collect` |

### Expire

*The clock: a booking past its due day expires, from any of the four states that wait.* Sent by: System. It changes an aggregate of `bookings` under the key `id: BookingId`. Carries: `today: Day`. Its decision never rejects it (`errors: none`); the frame rejects it where no booking stands under its key.

| In state | Decided in this order | Event or error | Goes to | Policy |
|---|---|---|---|---|
| Requested, Quoted, Referred or Accepted (`booking`) | if `command.today > booking.due` | **Expired**: The due day passed with nothing done. | Expired, with `member: booking.member` | outside: `TellExpired(id)` |
|  | otherwise | nothing happens | stays |  |
| Collected or Expired | always | nothing happens | stays |  |

Examples (`examples`):

| Gives | In | Command |
|---|---|---|
| Expired, from Requested | `Requested { member: MemberId(1), due: Day(8) }` | `Expire { today: Day(9) }` |
| Expired, from Quoted | `Quoted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Expire { today: Day(9) }` |
| Expired, from Referred | `Referred { member: MemberId(1), due: Day(8) }` | `Expire { today: Day(9) }` |
| Expired, from Accepted | `Accepted { member: MemberId(1), price: Money(5), due: Day(8) }` | `Expire { today: Day(9) }` |

## What never goes back

| From | May become | Only if |
|---|---|---|
| Not requested | itself, Requested, Quoted, Referred, Accepted, Collected, Expired |  |
| Requested, Quoted, Referred or Accepted | itself, Expired |  |
| Requested | Quoted, Referred |  |
| Requested or Quoted | Accepted |  |
| Requested, Quoted or Accepted | Collected |  |
| Collected or Expired (`terminal`) | itself | every field kept |

## Where it ends

Every event lowers the steps left, the most events still to come, and none is left exactly in the terminal states of a booking (Collected, Expired).

| In state | Steps left |
|---|---|
| Not requested | `4` |
| Requested | `3` |
| Quoted or Referred | `2` |
| Accepted | `1` |

## What happens when a command is sent

One tree for each external command sent to a booking: who sends it, what its decision can give, and what the policy of each event issues, to the end of the chain.

The actor of each is told what the booking then waits for where it is Requested or Quoted (`waiting`), and done where it is in any other state.

### When the customer sends Ask

*A member asks for a tool, carrying whether they are a member.*

```mermaid
flowchart TB
    a_Ask(["Customer sends<br/>Ask"])
    o_1_Requested["Requested<br/>Booking becomes Requested"]
    r_1_1_WakeOn[/"Wake on"/]
    x_2_rejected{{"rejected:<br/>Not a member"}}
    a_Ask --> o_1_Requested
    o_1_Requested -.->|"asks outside"| r_1_1_WakeOn
    a_Ask --> x_2_rejected
```

Also rejected when a booking already stands under its key.

The facts it carries about other aggregates, which the unit of work checks against what is stored before any step (`facts`): *Whether the member asking joined, as the command says: the fact reads one member by their key.* They read: one aggregate of `members`, by the key `command.member`.

```rust
(command.membership == Membership::Member) == match members.get(command.member) {
    Some(Joined) | Some(Rewarded) => true,
    Some(NotJoined) | None => false,
}
```

### When the staff sends Review

*A reviewer quotes a price or refers the booking.*

```mermaid
flowchart LR
    a_Review(["Staff sends<br/>Review"])
    o_1_Referred["Referred<br/>Booking becomes Referred"]
    o_2_Quoted["Quoted<br/>Booking becomes Quoted"]
    n_3_nothing["Booking is Quoted,<br/>Referred, Accepted,<br/>Collected or Expired:<br/>nothing happens"]
    x_4_rejected{{"rejected:<br/>Too dear"}}
    a_Review --> o_1_Referred
    a_Review --> o_2_Quoted
    a_Review --> n_3_nothing
    a_Review --> x_4_rejected
```

Also rejected when no booking stands under its key.

### When the customer sends Accept

*The member accepts the price.*

```mermaid
flowchart LR
    a_Accept(["Customer sends<br/>Accept"])
    o_1_Accepted["Accepted<br/>Booking becomes Accepted"]
    n_2_nothing["Booking is Accepted,<br/>Collected or Expired:<br/>nothing happens"]
    x_3_rejected{{"rejected:<br/>Not theirs<br/>Too late<br/>Not quoted"}}
    a_Accept --> o_1_Accepted
    a_Accept --> n_2_nothing
    a_Accept --> x_3_rejected
```

Also rejected when no booking stands under its key.

### When the staff sends Collect

*The member collects the tool.*

```mermaid
flowchart LR
    a_Collect(["Staff sends<br/>Collect"])
    o_1_Collected["Collected<br/>Booking becomes Collected"]
    o_1_1_Taken["Taken<br/>Payment stays Payment"]
    o_1_2_Rewarded["Rewarded<br/>Member becomes Rewarded"]
    x_1_3_rejected{{"rejected: Already<br/>rewarded.<br/>It leaves no trace, and<br/>the rest goes on."}}
    l_1_4_Settle[/"Hot aggregate"/]
    r_1_5_HandOver[/"Hand over"/]
    n_2_nothing["Booking is Collected:<br/>nothing happens"]
    x_3_rejected{{"rejected:<br/>Not accepted"}}
    a_Collect --> o_1_Collected
    o_1_Collected ==>|"at once: Take"| o_1_1_Taken
    o_1_Collected ==>|"attempted: Reward"| o_1_2_Rewarded
    o_1_Collected ==>|"attempted: Reward"| x_1_3_rejected
    o_1_Collected -.->|"later: Settle"| l_1_4_Settle
    o_1_Collected -.->|"asks outside"| r_1_5_HandOver
    a_Collect --> n_2_nothing
    a_Collect --> x_3_rejected
```

Also rejected when no booking stands under its key, or when Take, carried out at once, finds a payment already under its key. Reward, attempted, leaves no trace where no member stands under its key.

### When the system sends Expire

*The clock: a booking past its due day expires, from any of the four states that wait.*

```mermaid
flowchart TB
    a_Expire(["System sends<br/>Expire"])
    o_1_Expired["Expired<br/>Booking becomes Expired"]
    r_1_1_TellExpired[/"Tell expired"/]
    n_2_nothing["Booking is Collected or<br/>Expired:<br/>nothing happens<br/>Booking is Requested,<br/>Quoted, Referred or<br/>Accepted:<br/>sometimes nothing happens"]
    a_Expire --> o_1_Expired
    o_1_Expired -.->|"asks outside"| r_1_1_TellExpired
    a_Expire --> n_2_nothing
```

Also rejected when no booking stands under its key.

## Stories

Each story is a `scenario!` that sends a command to a booking: one command, sent in a stated context, and everything that follows it, on these values.

### A review of no booking is rejected

*A review of a booking nobody asked for: the frame refuses the command before any decision, since no booking stands under its key.*

- Given: where the story "[A member joins with a card nobody holds](member.md#a-member-joins-with-a-card-nobody-holds)" ends (`after a_member_joins_with_a_card_nobody_holds`)
- When: Staff sends `Review(BookingId(9)) { verdict: Verdict::Quote, price: Money(5) }`
- It is rejected elsewhere than by its own decision, by the frame (`rejected: NotFound`): no aggregate stands under the key the command names. Nothing changes.

### A member asks and a review is awaited

*A member asks for a tool; the fact reads them by their key. The event carries the due day, which the reaction reads, and the actor waits for a review.* The example of Ask that the context names (`shown by`).

- Given: where the story "[A member joins with a card nobody holds](member.md#a-member-joins-with-a-card-nobody-holds)" ends (`after a_member_joins_with_a_card_nobody_holds`)
- When: Customer `MemberId(1)` sends `Ask(BookingId(1)) { member: MemberId(1), today: Day(1), membership: Membership::Member }`
- Then, what changes, everything else as it was: `Hire { bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } } }`
- Events, in order: `Booking(BookingId(1)): Ask::Requested { member: MemberId(1), due: Day(8) }`
- Requests to the outside: `WakeOn(BookingId(1), Day(8))`
- Put off: nothing
- The actor is told: `Waiting(Review(BookingId(1)))`

### A reviewer quotes a price

*A reviewer quotes a price; the arrow takes it from the event. The booking now waits for the member to accept, and nothing is sent: the clock asked when it was requested still wakes it on the same due day.* The example of Review that the context names (`shown by`).

- Given: where the story "[A member asks and a review is awaited](#a-member-asks-and-a-review-is-awaited)" ends (`after a_member_asks_and_a_review_is_awaited`)
- When: Staff sends `Review(BookingId(1)) { verdict: Verdict::Quote, price: Money(5) }`
- Then, what changes, everything else as it was: `Hire { bookings: { BookingId(1) => Booking::Quoted { member: MemberId(1), price: Money(5), due: Day(8) } } }`
- Events, in order: `Booking(BookingId(1)): Review::Quoted { price: Money(5) }`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Waiting(Accept(BookingId(1)))`

### The member accepts the price

*The member who asked accepts the price before its due day.* The example of Accept that the context names (`shown by`).

- Given: where the story "[A reviewer quotes a price](#a-reviewer-quotes-a-price)" ends (`after a_reviewer_quotes_a_price`)
- When: Customer `MemberId(1)` sends `Accept(BookingId(1)) { member: MemberId(1), today: Day(2) }`
- Then, what changes, everything else as it was: `Hire { bookings: { BookingId(1) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } } }`
- Events, in order: `Booking(BookingId(1)): Accept::Accepted`
- Requests to the outside: nothing
- Put off: nothing
- The actor is told: `Done`

### Someone else accepting late is rejected

*Someone else, and too late: the first error decides, and the decision rejects the command as not theirs.*

- Given: where the story "[A reviewer quotes a price](#a-reviewer-quotes-a-price)" ends (`after a_reviewer_quotes_a_price`)
- When: Customer `MemberId(2)` sends `Accept(BookingId(1)) { member: MemberId(2), today: Day(9) }`
- It is rejected: the decision of Accept rejects it with Not theirs (`rejected: Accept::NotTheirs`).

### A collection is paid rewarded and settled later

*A collection: the payment is taken at once at the price the event carries, the member's reward is attempted and given, and the till's settlement is put off because the till is hot.* The example of Collect that the context names (`shown by`).

- Given: where the story "[The member accepts the price](#the-member-accepts-the-price)" ends (`after the_member_accepts_the_price`)
- When: Staff sends `Collect(BookingId(1))`
- Then, what changes, everything else as it was: `Hire { members: { MemberId(1) => Member::Rewarded { card: Card(10) } }, bookings: { BookingId(1) => Booking::Collected { member: MemberId(1), price: Money(5) } }, payments: { BookingId(1) => Payment { amount: Money(5) } } }`
- Events, in order: `Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) }`, `Payment(BookingId(1)): Take::Taken { amount: Money(5) }`, `Member(MemberId(1)): Reward::Rewarded`
- Requests to the outside: `HandOver(BookingId(1))`
- Put off: `Settle(TillId(1)) { amount: Money(5) } because HotAggregate`
- The actor is told: `Done`

### A second collection attempts the reward and goes on

*A member rewarded before: the attempted reward is rejected, leaves no trace, and the collection goes on. The context is supposed: the history to a second accepted booking would ask, review and accept it again and show nothing more.*

- Given, supposed: a context written out, which no command is shown to reach (`supposing`): `Hire { members: { MemberId(1) => Member::Rewarded { card: Card(10) } }, bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } }, rest: empty }`
- When: Staff sends `Collect(BookingId(2))`
- Then, what changes, everything else as it was: `Hire { bookings: { BookingId(2) => Booking::Collected { member: MemberId(1), price: Money(5) } }, payments: { BookingId(2) => Payment { amount: Money(5) } } }`
- Events, in order: `Booking(BookingId(2)): Collect::Collected { member: MemberId(1), price: Money(5) }`, `Payment(BookingId(2)): Take::Taken { amount: Money(5) }`
- Requests to the outside: `HandOver(BookingId(2))`
- Put off: `Settle(TillId(1)) { amount: Money(5) } because HotAggregate`
- The actor is told: `Done`

### A collection already paid for is rejected whole

*A booking already paid for: the payment taken at once is rejected, among the things the collection issues, and the whole collection with it. No command reaches this context, which breaks the invariant that a payment is only of a booking collected: it is supposed, to show the rejection.*

- Given, supposed: a context written out, which no command is shown to reach (`supposing`): `Hire { members: { MemberId(1) => Member::Joined { card: Card(10) } }, bookings: { BookingId(2) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } }, payments: { BookingId(2) => Payment { amount: Money(5) } }, rest: empty }`
- When: Staff sends `Collect(BookingId(2))`
- It is rejected elsewhere than by its own decision, by the frame (`rejected: ChainRejected`): a command the chain issues at once is rejected, and the whole command with it. Nothing changes.

### A quote past its day expires

*A quote past its due day expires, and the member is told.* The example of Expire that the context names (`shown by`).

- Given: where the story "[A reviewer quotes a price](#a-reviewer-quotes-a-price)" ends (`after a_reviewer_quotes_a_price`)
- When: System sends `Expire(BookingId(1)) { today: Day(9) }`
- Then, what changes, everything else as it was: `Hire { bookings: { BookingId(1) => Booking::Expired { member: MemberId(1) } } }`
- Events, in order: `Booking(BookingId(1)): Expire::Expired`
- Requests to the outside: `TellExpired(BookingId(1))`
- Put off: nothing
- The actor is told: `Done`
