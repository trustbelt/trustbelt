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
//! context as one state machine, with the command carried out as a chain. `table` and `work` carry
//! a chain out in memory, and `reply` is what the actor of a command is told. `both` is two bounded
//! contexts as one, tied one way, each proved alone, with what whoever ties them proves, and `pair`
//! carries a command of the pair out in memory; `example` is the smallest such pair, written by
//! hand, which the frame proves fits together. `text` and `list` are the two kinds of value a
//! domain holds that are not numbers, choices or records: a text it stores and compares and never
//! looks into, and a list with a closed set of operations proved here.
//!
//! Only the domain is proved. The store, the outbox and its delivery, and the application that
//! turns what someone sent into a command are plain Rust above it: `trustbelt-application` holds a
//! skeleton of them, which calls `work` (`carry`, `checks`, `permits`, `awaiting`) and keeps its
//! preconditions.

pub mod aggregate;
pub mod both;
pub mod context;
pub mod decider;
pub mod example;
pub mod list;
pub mod pair;
pub mod policy;
pub mod process;
pub mod reply;
pub mod table;
pub mod text;
pub mod work;
