//! Processes: aggregates that move towards an end over time, through branches and bounded loops.

use crate::aggregate::Aggregate;
use crate::decider::Decider;
#[cfg(verus_only)]
use crate::decider::{event_of, rejected_by};
use vstd::prelude::*;

verus! {

/// An aggregate that is a process: its value is where the process stands.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as a process, but is no process",
    note = "`aggregate!` writes `Process` for an aggregate that gives `terminal: <states>` and `steps left`, as the shop's `Order` does; an aggregate with `terminal: none`, or a type no `aggregate!` declares, is no process"
)]
pub trait Process: Aggregate {
    /// How far the process is from its end: the most events still to come, which `steps left` of
    /// `aggregate!` gives. A process in a terminal state has rank 0.
    spec fn rank(&self) -> nat;

    /// Whether the process is in a terminal state: a `match` on the aggregate that names every
    /// state, with a literal `true` or `false` in each arm.
    spec fn terminal(&self) -> bool;

    /// The process is in a terminal state exactly where its rank is 0.
    proof fn terminal_exactly_at_rank_zero(self)
        requires
            self.consistent(),
        ensures
            (self.rank() == 0) == self.terminal(),
    ;
}

/// A decision that moves a process.
///
/// Whenever something happens the process gets closer to its end, so every loop is bounded and a
/// process in a terminal state stays there.
#[diagnostic::on_unimplemented(
    message = "`{Self}` decides for a process, but is not a step of it",
    note = "`aggregate!` writes `Step` for each command its `handles` names when the aggregate is a process; name `{Self}` there, as the shop's `Order` does with `handles: PlaceOrder, RecordPayment,`"
)]
pub trait Step: Decider where <Self as Decider>::Aggregate: Process {
    proof fn advances(aggregate: Self::Aggregate, command: Self, event: Self::Event)
        requires
            aggregate.consistent(),
            Self::decided(&aggregate, &command) == Ok::<Option<Self::Event>, Self::Error>(
                Some(event),
            ),
        ensures
            aggregate.evolved(Self::aggregate_event(event)).rank() < aggregate.rank(),
    ;
}

/// A process in a terminal state takes no further events from any of its steps.
pub proof fn lemma_terminal_is_final<D: Step>(aggregate: D::Aggregate, command: D) where
    <D as Decider>::Aggregate: Process,

    requires
        aggregate.consistent(),
        aggregate.terminal(),
        !rejected_by::<D>(&aggregate, &command),
    ensures
        event_of::<D>(&aggregate, &command) is None,
{
    aggregate.terminal_exactly_at_rank_zero();
    if let Ok(Some(event)) = D::decided(&aggregate, &command) {
        D::advances(aggregate, command, event);
    }
}

} // verus!
