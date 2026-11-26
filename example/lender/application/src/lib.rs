//! The application layer of the lender, in plain Rust above `lender-domain`, and a controller that
//! drives it in memory as an adapter would. It connects the lender to the world and holds no rule
//! of the business. Nothing here is proved: only the domain is, and this crate rests on Rust's
//! types and on its tests.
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
//! | `outside.rs` | `LenderOutside`, the world and the systems together, and `Outside`: who carries out each request, and what answers each at once, with the key taken from the request |
//! | `lending.rs` | `Lending`: a named method for each command an actor sends, each answer that comes later, delivery and giving a request up |
//! | `reads.rs` | one read: what a person is shown of an application, a port (`LenderReads`) and the reference in memory |
//! | `controller.rs` | the controller: `Lending` over the reference store, a message in plain data in and an answer in plain data out, every outcome named |
//!
//! A command an actor sends takes, beside its identifier and its actor, the key and what the
//! sender says, and nothing else: a field read of the world is read here, and a fact is read by
//! the unit of work. So a borrower names what they ask for and never the most the lender lends.

pub mod controller;
pub mod lending;
pub mod outside;
pub mod reads;
pub mod said;
pub mod systems;
pub mod world;
