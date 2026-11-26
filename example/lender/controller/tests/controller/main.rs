//! The lender's application driven end to end through the controller, one behaviour a test: what
//! the sender is told, what the store holds and what each system outside was asked.
//!
//! | Module | What it shows |
//! |---|---|
//! | `loan` | a loan from registering to a repayment, and what the process does on the way |
//! | `repeats` | a message sent again under its identifier, and an identifier used for something else |
//! | `permits` | a sender without the permit |
//! | `delivery` | handing the outbox to the systems outside, and their answers at once and later |
//! | `clock` | waking an application on its day |
//! | `reads` | who is shown an application |

mod clock;
mod delivery;
mod given;
mod loan;
mod permits;
mod reads;
mod repeats;
