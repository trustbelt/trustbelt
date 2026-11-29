# The tie of `Courses` to `Members`

Generated from the blocks of `courses-tie` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

What ties the safety course to the members.

`Courses` stands before `Members` in the bounded context that joins them, and is tied to them one way: it reads what they open, issues into them what they open, and the invariants below hold across. Each context keeps the rules of its own document.

## The facts

### `Enrol`

Whether the member put on the seat joined, as the command says: the fact asks the question the members open.

- the fact: `(command.standing == Membership::Member) == spec_has_joined(members, command.member)`

## What crosses

- when `Awarded` happens to a `Seat` by `Award`, in the same unit of work: `now Certify(member)`

## The invariants across

### `seats_are_taken_by_members`

Every member on a seat joined.

- holds: `forall |id: SeatId| seats.has(id) ==> match seats.at(id) { Taken(seat) => spec_has_joined(members, seat.member), Finished(seat) => spec_has_joined(members, seat.member), Awarded(seat) => spec_has_joined(members, seat.member), NotTaken => true }`
- refuses: `{ seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, rest: empty }`
