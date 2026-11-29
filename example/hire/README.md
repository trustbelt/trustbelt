# Example: several bounded contexts as one

The tool hire as four bounded contexts, each a domain crate of its own, two ties and the whole
that joins them, with an application that drives the whole in memory. Read
[`example/shop/domain`](../shop/domain/src/lib.rs) first; these use the same blocks, and
`trustbelt docs blocks tie` has the forms.

| Crate | Package | What it is |
|---|---|---|
| `values` | `hire-values` | the values the contexts share ([DOMAIN.md](values/DOMAIN.md)) |
| `members` | `members` | whom staff enrol; it opens its members to the contexts tied to it, a question (`spec_has_joined`) and two entries they issue at once, `Reward` and `Certify`, written in a part of their own ([DOMAIN.md](members/DOMAIN.md)) |
| `bookings` | `bookings` | a member asks for a tool and staff collect it; `Ask` says whether the member joined, a fact its tie states (`facts: tied`) ([DOMAIN.md](bookings/DOMAIN.md)) |
| `courses` | `courses` | the safety course: staff enrol a member on a seat, which is awarded when the course is finished ([DOMAIN.md](courses/DOMAIN.md)) |
| `racks` | `racks` | the tools on the racks, tied to nothing ([DOMAIN.md](racks/DOMAIN.md)) |
| `bookings-tie` | `bookings-tie` | `tie of Bookings to Members;`: the fact of `Ask`, read by key; a booking collected rewards its member at once; and two invariants across ([DOMAIN.md](bookings-tie/DOMAIN.md)) |
| `courses-tie` | `courses-tie` | `tie of Courses to Members;`: the fact of `Enrol`, asked through the question the members open; a seat awarded certifies its member at the end of the chain of finishing ([DOMAIN.md](courses-tie/DOMAIN.md)) |
| `hire` | `hire` | `Hire joins { Bookings tied by BookingsTie, Courses tied by CoursesTie, Racks untied, Members, }`, and two theorems of the whole, by hand ([DOMAIN.md](hire/DOMAIN.md)) |
| `application` | `hire-application` | plain Rust: the whole's working set over the port of each context in memory, and a test that carries a crossing out, turns away an untrue fact and runs the conformance run on the reference |

What it shows: every context is proved alone. The block of a tie proves what holds across two
contexts, and the frame proves the whole sound for every history. A store and the conformance
run treat the whole like any one context. When staff collect a booking, the member's reward is
written in the same unit of work, or nothing is.

`crates/trustbelt/tests/ties.rs` copies the example to a separate workspace and proves it there.
It then makes the mistakes an author makes with a tie or a `joins`, one at a time, and checks the
first message of each.
