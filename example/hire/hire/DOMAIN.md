# The bounded context `Hire`

Generated from the blocks of `hire` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

The tool hire: its bookings, its safety course, its racks and its members as one bounded context.

`Hire` is these contexts as one bounded context, in this order: each is tied only to contexts after it, by the tie its row names. A command of one is carried out with everything it issues into those after it, in one unit of work; every invariant of each context, and every invariant across, holds after every command.

| context | tied to those after it by |
|---|---|
| `Bookings` | `BookingsTie` |
| `Courses` | `CoursesTie` |
| `Racks` | untied |
| `Members` | (last) |

## Theorems

What follows of the whole, each written by hand and proved: what it supposes (`requires`) and what it says (`ensures`), as written.

### `lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined`

What the two ties say together of the whole: a member whose booking was collected and who holds a seat is rewarded, as the tie of the bookings says, and joined, as the tie of the safety course says.

```rust
pub proof fn lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined(
    whole: Hire,
    booking: BookingId,
    seat: SeatId,
)
    requires
        whole.sound(),
        whole.left.bookings.contains_key(booking),
        whole.left.bookings[booking] is Collected,
        whole.right.left.seats.contains_key(seat),
        whole.right.left.seats[seat] is Taken,
        whole.right.left.seats[seat]->Taken_0.member
            == whole.left.bookings[booking]->Collected_0.member,
    ensures
        whole.right.right.right.members.contains_key(
            whole.left.bookings[booking]->Collected_0.member,
        ),
        whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
        spec_has_joined(
            whole.right.right.right.members,
            whole.left.bookings[booking]->Collected_0.member,
        ),
```

### `lemma_every_history_rewards_whoever_collected`

A history of the whole that leaves a booking collected reaches a whole where its member is rewarded: every history reaches a sound whole, whose invariants across hold.

```rust
pub proof fn lemma_every_history_rewards_whoever_collected(
    history: Seq<<Hire as BoundedContext>::External>,
    booking: BookingId,
)
    requires
        reached::<Hire>(history) matches Some(whole) && whole.left.bookings.contains_key(booking)
            && whole.left.bookings[booking] is Collected,
    ensures
        reached::<Hire>(history) matches Some(whole)
            && whole.right.right.right.members.contains_key(
            whole.left.bookings[booking]->Collected_0.member,
        )
            && whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
```
