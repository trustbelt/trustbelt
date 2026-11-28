//! The values the bounded contexts of the tool hire share, and nothing else: who a member is, who
//! a member of staff is, the numbers of a booking, of a seat on the safety course and of a tool,
//! and whether someone has joined. Each context that depends on it uses them as its own.

use trustbelt_macros::value_objects;

value_objects! {
    /// Who a member is: the number the hire signed them in under, the same in every context.
    MemberId(u64);

    /// A member of staff: the number they signed in under.
    StaffId(u64);

    /// The number of a booking.
    BookingId(u64);

    /// The number of a seat on the safety course.
    SeatId(u64);

    /// The number of a tool on a rack.
    ToolId(u64);

    /// What a tool is hired out at for a day, in pence.
    Rate(u32);

    /// Whether whoever asks has joined, as the members say.
    Membership { Member, NotMember }
}
