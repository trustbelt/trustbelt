//! The closed set of building blocks a TrustBelt domain is written in.
//!
//! A domain crate describes a bounded context as aggregates, commands, events, deciders, policies
//! and the invariants that hold across all of them. Its blocks write implementations of the traits
//! of this crate, and each trait states the proof obligations of what it stands for once, so an
//! implementation writes no conditions of its own: Verus refuses it until the obligations hold.
//!
//! `aggregate` holds aggregates and their events, `decider` commands and decisions, `process`
//! aggregates that move towards an end, and `policy` what the policy of an event issues, a type
//! and no trait: the policies of a context are its `reaction`. `context` is the whole bounded
//! context as one state machine, with the command carried out as a chain.
//! `table` and `work` carry a chain out in memory, `store` is the contract of storage and the
//! command carried out against it, and `memory` the reference store. `text` and `list` are the two
//! kinds of value a domain holds that are not numbers, choices or records: a text it stores and
//! compares and never looks into, and a list with a closed set of operations proved here.
//! `application` is what every application layer above a domain shares: a command sent by what
//! its sender said, the answer to a request the same way, and one step of delivering the outbox.

pub mod aggregate;
pub mod application;
pub mod context;
pub mod decider;
pub mod list;
pub mod memory;
pub mod policy;
pub mod process;
pub mod store;
pub mod table;
pub mod text;
pub mod work;
