//! An example of the grammar of the blocks, not a domain anyone runs: a small tool hire, written
//! in `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and `scenario!` alone, with
//! what the shop does not show and the lender needs.
//!
//! - events that carry data, read by an arrow (`Quoted { price }`) and by a reaction
//!   (`Requested { due }`, `Collected { member, price }`);
//! - one event from four states (`Expire::Expired`), with an example for each arrow;
//! - external commands that carry a fact: one that reads an aggregate by its key (`Ask`), one that
//!   walks a whole table (`Join`), one that reads a table by key for each element of a list it
//!   carries (`Accredit`), and one that asks the store a question written by hand, a helper
//!   formula and its code (`Enrol`);
//! - aggregates of one state (`Payment`, `Till`);
//! - an invariant across three aggregates that names helpers written by hand
//!   (`belongs_and_is_paid`);
//! - a command carried out at once (`now Take`), one attempted (`attempt Reward`) and one put off
//!   with its reason (`later Settle .. because HotAggregate`);
//! - errors decided in an order (`Accept`: `NotTheirs` before `TooLate`);
//! - a list read, taken from and changed by a condition, with no place named: the rate of a tool
//!   read on its rack (`first`), a tool withdrawn from it (`without`) and a tool repriced on it
//!   (`replacing`), each written in an arrow, whose event carries what changed, under an invariant
//!   of every tool;
//! - a row that issues a command at once for each element of a list an event carries (`each`)
//!   and sends a request beside it: the safety course held certifies each member on it and has
//!   their certificates printed, under an invariant across the course and the members, proved by
//!   hand from the fold of the certifications; and a group trained elsewhere is accredited, each
//!   member of it certified, which its fact holds members who joined;
//! - an argument written by hand for a proof a block writes (`proved by`), where Verus does not
//!   find it alone: a product of two numbers in the invariant a bay of the yard keeps (an arrow
//!   of `Rent` and of `Narrow`), in what it may become (`Narrow` in `handles`) and in its steps
//!   left (each row), and in the code of an operation of `Money` (`times`);
//! - a chain of another shape than a line or the things one event issues, walked depth first by
//!   `scenario!`: a voucher raised for the day book is written at once, and its event posts each
//!   of its postings (a fan after a line); raised with a fee, it is written and the fee charged,
//!   two commands at once that each lead on; the fees of the day billed, each charged and the
//!   charge posting it at once (a fan whose commands lead on); and a voucher of five postings and
//!   a fee, a chain longer than that walk takes, whose ending is proved by hand (`proved by` of a
//!   scenario);
//! - scenarios that are one history from the hire shop before anything happened (`given:
//!   initial`, `given: after <scenario>`), and two that start from a context supposed (`given:
//!   supposing Hire { .. }`).
//!
//! Every external command but five issues nothing at once and is proved in one step, which the
//! bounded context writes; the collection, which takes the payment and attempts the reward at once,
//! the course held and the accreditation, which certify each member of a list at once, the voucher
//! raised, which is written and posted at once, and the fees billed, each charged and posted at
//! once, are proved by hand in `verus!` and named from the bounded context.

pub mod book;
pub mod booking;
pub mod context;
pub mod course;
pub mod member;
pub mod rack;
pub mod scenarios;
pub mod till;
pub mod values;
pub mod yard;
