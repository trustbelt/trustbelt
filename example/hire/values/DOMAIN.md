# The shared values of `hire-values`

Generated from the blocks of `hire-values` by `trustbelt document`; do not edit. Text in code type is the author's, as written.

The values that two or more bounded contexts use as their own, and the helper formulas over them.

## The value objects

Every number and text of the domain has a type of its own (`value_objects!`).

| Value object | What it is | Made of | Named constants | Operations |
|---|---|---|---|---|
| `MemberId` | Who a member is: the number the hire signed them in under, the same in every context. | a number, `u64` |  |  |
| `StaffId` | A member of staff: the number they signed in under. | a number, `u64` |  |  |
| `BookingId` | The number of a booking. | a number, `u64` |  |  |
| `SeatId` | The number of a seat on the safety course. | a number, `u64` |  |  |
| `ToolId` | The number of a tool on a rack. | a number, `u64` |  |  |
| `Rate` | What a tool is hired out at for a day, in pence. | a number, `u32` |  |  |
| `Membership` | Whether whoever asks has joined, as the members say. | one of: `Member`, `NotMember` |  |  |
