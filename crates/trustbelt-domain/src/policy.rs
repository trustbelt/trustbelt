//! Policies: what the policy of an event issues.

use vstd::prelude::*;

verus! {

/// Why a command to one of the context's own aggregates is not carried out at once.
///
/// Carrying it out at once is the rule. Putting it off is an exception a reaction states, with
/// its reason.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deferral {
    /// The aggregate it goes to is written by so many commands that taking it into this one would
    /// make them all collide.
    HotAggregate,
    /// The event leads to a number of commands that has no bound.
    UnboundedFanOut,
}

/// What the policy of an event issues. The set is closed: a reaction can issue nothing else.
///
/// A reaction carries out at once only internal commands, and puts off only external commands,
/// which may start a chain.
pub enum Then<Internal, External, Request> {
    /// An internal command of this context, carried out now, in the same unit of work. If it is
    /// rejected, the whole command that led here is rejected.
    Now(Internal),
    /// An internal command of this context, carried out now, whose rejection is expected: when it
    /// is rejected it leaves no trace and the rest goes on.
    Attempt(Internal),
    /// A request to an external system or to the clock. It is written to the outbox with the
    /// command's other writes, and its answer comes back later as a command of its own.
    Outside(Request),
    /// An external command of this context put off to a unit of work of its own, for the stated
    /// reason.
    Later(External, Deferral),
}

/// What the policy of an event issues, in two stretches one after the other: the code of a row of
/// `policies` that joins fixed things and a thing for each element of a list.
pub fn in_turn<T>(first: Vec<T>, second: Vec<T>) -> (both: Vec<T>)
    ensures
        both@ == first@ + second@,
{
    let mut both = first;
    let mut second = second;
    both.append(&mut second);
    both
}

} // verus!
