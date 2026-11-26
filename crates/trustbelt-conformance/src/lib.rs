//! The conformance run of TrustBelt's stores, and the stores that misbehave on purpose to test
//! `execute`.
//!
//! A plain crate: nothing here is proved, and it may hold tests and outside dependencies. It is
//! generic over `trustbelt-application`'s `Store`, so the same run that compares `Memory` with
//! itself compares a real store with `Memory`.
//!
//! - `model`: what a domain gives the run (`Model`);
//! - `operation`: the operations, drawn by `proptest-state-machine`;
//! - `run`: the run itself (`run`), which compares after each operation;
//! - `coverage`: what a run made happen, and the check that everything did;
//! - `port`: everything that touches `Store`: what a program reads of a store
//!   (`Inspect`), the store that misbehaves on purpose and counts the units of work it hands out
//!   (`Misbehaving`), the store with a planted fault (`Dropping`), and the calls of `execute` and
//!   `answer`.

pub mod coverage;
pub mod model;
pub mod operation;
pub mod port;
pub mod run;
