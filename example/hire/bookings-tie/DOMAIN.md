# The tie of `Bookings` to `Members`

Generated from the blocks of `bookings-tie` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

What ties the bookings to the members.

`Bookings` stands before `Members` in the bounded context that joins them, and is tied to them one way: it reads what they open, issues into them what they open, and the invariants below hold across. Each context keeps the rules of its own document.

## The facts

### `Ask`

Whether the member asking joined, as the command says: the fact reads one member by their key.

- the fact: `(command.membership == Membership::Member) == match members.get(command.member) { Some(Joined) | Some(Rewarded) => true, Some(NotJoined) | None => false }`

## What crosses

- when `Collected` happens to a `Booking` by `Collect`, in the same unit of work: `now Reward(member)`

## The invariants across

### `asked_by_members`

Whoever asked for a booking joined.

- holds: `forall |id: BookingId| bookings.has(id) ==> match bookings.at(id) { Asked(booking) => spec_has_joined(members, booking.member), Collected(booking) => spec_has_joined(members, booking.member), NotAsked => true }`
- refuses: `{ bookings: { BookingId(1) => Booking::Asked { member: MemberId(1) } }, rest: empty }`

### `collected_are_rewarded`

The member of a booking collected is rewarded.

- holds: `forall |id: BookingId| bookings.has(id) ==> match bookings.at(id) { Collected(booking) => members.has(booking.member) && match members.at(booking.member) { Rewarded => true, NotJoined | Joined => false }, NotAsked | Asked => true }`
- refuses: `{ bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } }, rest: empty }`
