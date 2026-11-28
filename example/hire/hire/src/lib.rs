//! The tool hire as one bounded context: its bookings, its safety course, its racks and its
//! members, each a crate proved alone, joined in this order, each tied only to contexts after it.
//! Nothing is proved here but what the frame proves of every whole, for these four.

use bookings::Bookings;
use bookings_tie::BookingsTie;
use courses::Courses;
use courses_tie::CoursesTie;
use members::Members;
use racks::Racks;
use trustbelt_macros::bounded_context;

bounded_context! {
    /// The tool hire: its bookings, its safety course, its racks and its members as one bounded
    /// context.
    Hire joins {
        Bookings tied by BookingsTie,
        Courses tied by CoursesTie,
        Racks untied,
        Members,
    }
}
