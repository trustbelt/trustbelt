//! The tool hire's application layer, in memory: the joined context's working set over the port of
//! each context that holds it in memory, which the reference store of `trustbelt-application` and
//! the conformance run take as they take one context's.

use bookings::BookingsInMemory;
use courses::CoursesInMemory;
use hire::HireWorking;
use members::MembersInMemory;
use racks::RacksInMemory;

/// The tool hire's working set over the ports that hold each context in memory.
pub type InMemory = HireWorking<BookingsInMemory, CoursesInMemory, RacksInMemory, MembersInMemory>;
