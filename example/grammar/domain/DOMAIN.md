# Hire

*The hire shop: its members, their bookings, the payment of each collected booking, its tills and its racks of tools.*

Generated from the blocks of `grammar-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

## The whole bounded context

Who sends what, which aggregate it changes, what is carried out at once, and what the hire asks of the outside.

```mermaid
flowchart TB
    c_Customer(["Customer"])
    c_Staff(["Staff"])
    c_System(["System"])
    s_Member["Member"]
    s_Booking["Booking"]
    s_Payment["Payment"]
    s_Till["Till"]
    s_Rack["Rack"]
    s_Course["Course"]
    s_Bay["Bay"]
    s_Voucher["Voucher"]
    s_Daybook["Daybook"]
    out_Hire(["Outside the hire"])
    c_Customer -->|"Ask<br/>Accept"| s_Booking
    c_Staff -->|"Join"| s_Member
    c_Staff -->|"Review<br/>Collect"| s_Booking
    c_Staff -->|"Open"| s_Till
    c_Staff -->|"Stock<br/>Withdraw<br/>Reprice"| s_Rack
    c_Staff -->|"Enrol<br/>Hold<br/>Accredit"| s_Course
    c_Staff -->|"Rent<br/>Narrow<br/>Vacate"| s_Bay
    c_Staff -->|"Raise"| s_Voucher
    c_Staff -->|"Bill"| s_Daybook
    c_System -->|"Expire"| s_Booking
    c_System -->|"Settle"| s_Till
    s_Booking ==>|"Take"| s_Payment
    s_Booking ==>|"attempted: Reward"| s_Member
    s_Booking -.->|"Wake on<br/>Hand over<br/>Tell expired"| out_Hire
    s_Booking -.->|"later: Settle"| s_Till
    s_Course ==>|"for each: Certify"| s_Member
    s_Course -.->|"Print certificates"| out_Hire
    s_Voucher ==>|"Write"| s_Voucher
    s_Voucher ==>|"Charge<br/>for each: Post"| s_Daybook
    s_Daybook ==>|"Post<br/>for each: Charge"| s_Daybook
```

A solid arrow is a command an actor sends; a thick one, a command carried out at once in the same unit of work ("attempted" where its rejection leaves no trace and the rest goes on); a dotted one, a request to the outside or a command put off ("later").

| Actor | Carries who it is | What it is | Sends |
|---|---|---|---|
| Customer | `MemberId` | A member of the hire shop, asking for a tool and accepting its price: the member they are signed in as. | Ask, Accept |
| Staff | nothing | The hire shop's staff: they join members, review bookings, record collections and keep the racks. | Join, Review, Collect, Open, Stock, Withdraw, Reprice, Enrol, Hold, Accredit, Rent, Narrow, Vacate, Raise, Bill |
| System | nothing | The shop's own system: the clock, and what it put off. | Expire, Settle |

An actor that carries who it is stands for one person or system, which a permit names: `sent by Customer(command.member)` of Ask.

What the hire holds:

| Field | Holds | Under the key |
|---|---|---|
| `members` | Member | `MemberId` |
| `bookings` | Booking | `BookingId` |
| `payments` | Payment | `BookingId` |
| `tills` | Till | `TillId` |
| `racks` | Rack | `RackId` |
| `course` | Course | none: an aggregate alone |
| `bays` | Bay | `BayId` |
| `vouchers` | Voucher | `VoucherId` |
| `daybook` | Daybook | none: an aggregate alone |

What the hire asks of the outside, and the external commands that answer each (`requests`). An answer is carried out under the place of its request, and a command that does not answer the request there is refused.

| Request | What it asks | Carries | Answered by |
|---|---|---|---|
| Wake on | Wake the booking on this day, to expire it if it still waits. | `BookingId`, `Day` | Expire |
| Hand over | Hand the tool over to the member. | `BookingId` | nothing |
| Tell expired | Tell the member the booking expired. | `BookingId` | nothing |
| Print certificates | Print the certificates of the members who took the safety course. | `Attendees` | nothing |

What each state waits for, and the requests that bring the answer (`waiting`). The actor of a command is told what the aggregate it was sent to then waits for, and every event that leaves an aggregate in such a state sends the requests of its row. Every state but the initial and the terminal ones is named here, with what it waits for or with nothing; an initial or a terminal state waits for nothing.

| While | Waits for | What it means | Carries | Asked by |
|---|---|---|---|---|
| the booking `Booking(id)` is Requested (`booking`) | Review `Review(id)` | A requested booking waits for a reviewer until its due day. Staff review it unasked; what is asked is the clock, to wake the booking on that day. | `BookingId` | Wake on `WakeOn(id, booking.due)` |
| the booking `Booking(id)` is Quoted (`booking`) | Accept `Accept(id)` | A quoted booking waits for the member to accept the price until the same due day, and the clock asked when the booking was requested still wakes it on that day: the review that quotes does not answer that request, so it sends nothing. | `BookingId` | Wake on `WakeOn(id, booking.due)` |
| the member `Member(id)` is Joined or Rewarded | nothing |  |  |  |
| the booking `Booking(id)` is Referred or Accepted | nothing |  |  |  |
| the bay `Bay(id)` is Rented | nothing |  |  |  |
| the voucher `Voucher(id)` is Raised | nothing |  |  |  |

## The aggregates

Each aggregate has a file of its own: its diagram and its states, each command that changes it, what happens when each of its external commands is sent, and the stories whose command it handles.

- [Member](DOMAIN/member.md): A member of the hire shop.
- [Booking](DOMAIN/booking.md): A booking of a tool: requested, reviewed, accepted and collected, or expired. Every state past the first holds the member, though an expired booking does not need them: a state may hold more than its own decisions read, so that an invariant can still be said of it.
- [Payment](DOMAIN/payment.md): What was paid for one collected booking.
- [Till](DOMAIN/till.md): A till: what it has taken. Staff open it, and every collection settles into it later.
- [Rack](DOMAIN/rack.md): A rack of the tools the shop hires out, each at its rate, which is never over the most a tool is hired for.
- [Course](DOMAIN/course.md): The safety course some tools need: members enrol on it, and once it is held each of them is certified.
- [Bay](DOMAIN/bay.md): A bay of the yard, rented to keep tools in: as wide and deep as the yard allows, made narrower, never wider, until it is vacated.
- [Voucher](DOMAIN/voucher.md): A voucher staff raise for the day book: its postings, and a fee where there is one.
- [Daybook](DOMAIN/daybook.md): The shop's day book: everything it has posted, and of that, what it has charged in fees.

## The invariants of the bounded context

Each invariant holds after every external command, once everything its chain carries out at once is done. Beside each stands a context it refuses, in which every aggregate keeps the invariant of its state.

| Invariant | What it says | As written | A context it refuses |
|---|---|---|---|
| Bookings belong to members and are paid | Every booking belongs to a member who joined, and a collected one is paid for, at its price. Between the steps of a collection this is broken; after the command it holds again. | `forall \|id: BookingId\| bookings.has(id) ==> belongs_and_is_paid(members, payments, id, bookings.at(id))` | `{ bookings: { BookingId(1) => Booking::Requested { member: MemberId(1), due: Day(8) } }, rest: empty }` |
| Payments are of collected bookings | A payment is taken only for a booking collected, so a collection never meets a payment taken before it, and its payment taken at once is never rejected. | `forall \|id: BookingId\| payments.has(id) ==> bookings.has(id) && bookings.at(id) is Collected` | `{ payments: { BookingId(1) => Payment { amount: Money(5) } }, rest: empty }` |
| Everyone on the course is a member | Everyone on the safety course is a member who joined, and once the course is held each of them is rewarded. Between the steps of the course held this is broken; after the command it holds again. | `on_the_course(members, course)` | `{ course: Course::Held { attendees: Attendees([MemberId(1)]) }, rest: empty }` |

How each external command is proved to keep the invariants: in one step, where its row in `commands` names no lemma and the block writes the proof, or by a proof written by hand, which the row names after `proved by`:

| Command | Proved |
|---|---|
| Join | in one step |
| Ask | in one step |
| Review | in one step |
| Accept | in one step |
| Collect | by hand, in `lemma_collecting_keeps_the_invariants` |
| Expire | in one step |
| Open | in one step |
| Settle | in one step |
| Stock | in one step |
| Withdraw | in one step |
| Reprice | in one step |
| Enrol | in one step |
| Hold | by hand, in `lemma_holding_the_course_keeps_the_invariants` |
| Accredit | by hand, in `lemma_accrediting_keeps_the_invariants` |
| Rent | in one step |
| Narrow | in one step |
| Vacate | in one step |
| Raise | by hand, in `lemma_raising_a_voucher_keeps_the_invariants` |
| Bill | by hand, in `lemma_billing_keeps_the_invariants` |

## The helper formulas

A condition above may call a formula written by hand beside the blocks, a `spec fn`; what the formula says is part of the condition. Each such formula is here, with its doc comment and as written, and so is each formula one of them calls.

### `is_member`

Whether `member` is a member who joined: stored among `members`, and not in the state Not joined.

```rust
pub open spec fn is_member(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && !(members[member] is NotJoined)
}
```

### `belongs_and_is_paid`

The invariant's condition on one booking: its member joined, and once it is collected, a payment of its price is stored under its identifier. A booking not requested meets it.

```rust
pub open spec fn belongs_and_is_paid(
    members: Map<MemberId, Member>,
    payments: Map<BookingId, Payment>,
    id: BookingId,
    booking: Booking,
) -> bool {
    match booking {
        Booking::NotRequested => true,
        Booking::Requested(b) => is_member(members, b.member),
        Booking::Quoted(b) => is_member(members, b.member),
        Booking::Referred(b) => is_member(members, b.member),
        Booking::Accepted(b) => is_member(members, b.member),
        Booking::Collected(b) => is_member(members, b.member) && payments.contains_key(id)
            && payments[id].amount == b.price,
        Booking::Expired(b) => is_member(members, b.member),
    }
}
```

### `spec_joined`

Whether the member put on the course joined: the question the fact of `Enrol` asks of the store, written by hand.

```rust
pub open spec fn spec_joined(members: Map<MemberId, Member>, command: Enrol) -> bool {
    is_member(members, command.attendee)
}
```

### `is_rewarded`

Whether `member` is a member rewarded: stored among `members`, in the state Rewarded.

```rust
pub open spec fn is_rewarded(members: Map<MemberId, Member>, member: MemberId) -> bool {
    members.contains_key(member) && members[member] is Rewarded
}
```

### `on_the_course`

The invariant's condition on the safety course: each member on it is a member who joined, and once it is held, a member rewarded.

```rust
pub open spec fn on_the_course(members: Map<MemberId, Member>, course: Course) -> bool {
    match course {
        Course::Open(open) => open.attendees.spec_all(
            |attendee: MemberId| is_member(members, attendee),
        ),
        Course::Held(held) => held.attendees.spec_all(
            |attendee: MemberId| is_rewarded(members, attendee),
        ),
    }
}
```

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `MemberId` | The number of a member. | a number, `u64` |  |  |
| `BookingId` | The number of a booking. | a number, `u64` |  |  |
| `TillId` | The number of a till. | a number, `u64` | `COUNTER = 1` (The till at the counter, which every collection settles into.) |  |
| `Card` | The number on a member's card. | a number, `u64` |  |  |
| `Day` | A day, numbered. | a number, `u32` |  | `fn week_later(self) -> Day { if self <= 4000000000 { self + 7 } else { self } }` (The day a week later, or this day at the end of the calendar.) |
| `Money` | An amount of money, in pence. | a number, `u32` | `ZERO = 0`<br/>`LIMIT = 1000000` (The most a till holds, and the most a tool is hired for.) | `fn can_take(self, other: Money) -> bool { other <= LIMIT && self <= LIMIT - other }` (Whether the till can take `other` and stay within the limit.)<br/>`fn plus(self, other: Money) -> Money { if self <= LIMIT && other <= LIMIT { self + other } else { self } }`<br/>`fn times(self, length: Metres) -> Money { if length >= 1 && self <= LIMIT / length { self * length } else { LIMIT } }` (The price of `length` metres at this rate a metre, or the limit where it would pass it.) |
| `CardUse` | Fact: whether a card is already held by a member. | one of: `Free`, `Taken` |  |  |
| `Membership` | Fact: whether the one asking is a member. | one of: `Member`, `NotMember` |  |  |
| `Verdict` | What a reviewer decides. | one of: `Quote`, `Refer` |  |  |
| `RackId` | The number of a rack of tools. | a number, `u64` |  |  |
| `ToolId` | The number of a tool. | a number, `u64` |  |  |
| `Tool` | A tool on a rack, hired out at its rate. | a record: `id: ToolId`, `rate: Money` |  |  |
| `Tools` | The tools on a rack. | a list of `Tool`, at most 8 | `EMPTY` | `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without`, `replacing` |
| `Attendees` | The members on the safety course, in the order they enrolled. | a list of `MemberId`, at most 8 | `EMPTY` | `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without`, `replacing` |
| `BayId` | The number of a bay of the yard. | a number, `u64` |  |  |
| `Metres` | A length, in metres. | a number, `u32` | `NONE = 0`<br/>`LONGEST = 100` (The longest side of a bay, the side of the yard.) | `fn at_least_one(self) -> bool { self >= 1 }`<br/>`fn area(self, other: Metres) -> nat { self * other }` (The area of a bay this wide and `other` deep, in square metres.)<br/>`fn shorter_of(self, other: Metres) -> Metres { if other < self { other } else { self } }` (The shorter of the two.) |
| `VoucherId` | The number of a voucher. | a number, `u64` |  |  |
| `Posting` | One line of a voucher: what the hire of a tool brought in, for the day book. | a record: `tool: ToolId`, `amount: Money` |  |  |
| `Postings` | The lines of a voucher, in order. | a list of `Posting`, at most 8 | `EMPTY` | `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without`, `replacing` |
| `Fees` | The fees of the day, in the order they were taken. | a list of `Money`, at most 8 | `EMPTY` | `with`, `count`, `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `without`, `replacing` |
