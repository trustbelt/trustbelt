//! The application layer of the lender, written by hand above `lender-domain` and proved with
//! Verus. It connects the lender to the world and holds no rule of the business.
//!
//! The world reaches the lender through named methods that take values of the domain, as the
//! domain reaches a store through the named methods of its port, so what the lender asks of the
//! world stands in the signatures. No technology is named: an adapter of any kind, a controller,
//! a command line or a consumer of a queue, establishes who is acting and calls a method of
//! `Lending`; one in memory is given for each system, for tests.
//!
//! | File | What it holds |
//! |---|---|
//! | `world.rs` | `LenderWorld`: what no sender says and no fact gives, the day, the limits of the credit policy and the waits; `WorldInMemory` |
//! | `said.rs` | what each sender says of each external command, `Said` for each, and `AnsweredAtOnce`, what a system may answer at once |
//! | `systems.rs` | a trait for each system outside and the clock, a named method for each request it carries out, and each one in memory |
//! | `outside.rs` | `LenderOutside`, the world and the systems together, and `Outside`: who carries out each request, and what answers each at once (`answers_to`), with the key taken from the request |
//! | `lending.rs` | `Lending`: a named method for each command an actor sends, each answer that comes later, one step of delivery and giving a request up, each proved to be one step of the bounded context |
//! | `reads.rs` | one read: what a person is shown of an application, as a formula, a port (`LenderReads`), the reads of a store that answers them itself (`FreshReads`), and the reference in memory |
//!
//! A command an actor sends takes, beside its identifier and its actor, the key and what the
//! sender says, and nothing else: a field read of the world is read here, and a fact is read by
//! the unit of work. So a borrower names what they ask for and never the most the lender lends.

pub mod lending;
pub mod outside;
pub mod reads;
pub mod said;
pub mod systems;
pub mod world;
