//! Aggregates and their events: what a bounded context remembers, and what happens to it.
//!
//! An event of an aggregate is an event of one of the commands it handles: the events of an
//! aggregate are the sum of the events of those commands, so an aggregate's event needs no
//! declaration of its own.

use vstd::prelude::*;

verus! {

/// The invariant of an aggregate none of whose states states one, and of a bounded context with
/// `invariants: none`.
///
/// Verus takes no type without a value, so this one has a value: it names no invariant, and an
/// aggregate or a context whose invariant it is refuses nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoInvariant;

/// One unit of consistency: an aggregate, or a process and where it stands.
///
/// It is `Copy`, as every value of a domain is, so that a unit of work can decide on a copy and
/// keep the original.
///
/// An aggregate changes only by its events. `evolved` is the model of that change and `evolve` the
/// code proved equal to it, so an event and the aggregate after it cannot disagree.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is used as an aggregate, but no `aggregate!` block declares it",
    note = "an `aggregate!` block writes `Aggregate` for its aggregate; write one for `{Self}` with the commands it handles (`handles`), its states and the invariant of each (`invariant`), the value each invariant refuses (`refuses`), `initial`, `terminal`, `steps left` and `may become`, as the shop's `aggregate!` for `Order` does; or name an aggregate that has an `aggregate!` block"
)]
pub trait Aggregate: Sized + Copy {
    /// Everything that can happen to this aggregate: one variant for each command it handles,
    /// holding that command's event.
    type Event;

    /// The aggregate before anything happened to it.
    spec fn initial() -> Self;

    /// The invariants of its states: an enum of the domain with one variant for each state that
    /// states an invariant, of the state's name, none carrying anything; the frame's `NoInvariant`
    /// for an aggregate none of whose states states one.
    type Invariant;

    /// What is true of every value of this aggregate that is ever stored: every invariant kept
    /// (`consistent_is_every_invariant_kept`).
    spec fn consistent(&self) -> bool;

    /// Whether this value is of the state that states the invariant.
    spec fn of_state(&self, invariant: Self::Invariant) -> bool;

    /// Whether this value keeps the invariant: a value of another state keeps it.
    spec fn keeps(&self, invariant: Self::Invariant) -> bool;

    /// Whether `after` may follow `self`: which state may follow which, and what no event may
    /// change.
    spec fn transition(&self, after: &Self) -> bool;

    /// The aggregate after an event.
    spec fn evolved(self, event: Self::Event) -> Self;

    /// For each invariant, a value of its state that breaks it. Data, not a proof. A `match` on
    /// the invariant with `Some(value)` in every arm; `None` only for `NoInvariant`, the invariant
    /// of an aggregate whose every value is consistent.
    spec fn refused_example(invariant: Self::Invariant) -> Option<Self>;

    /// The aggregate before anything happened to it, as code.
    fn new() -> (aggregate: Self)
        ensures
            aggregate == Self::initial(),
    ;

    /// The aggregate after an event, as code.
    fn evolve(self, event: &Self::Event) -> (after: Self)
        ensures
            after == self.evolved(*event),
    ;

    proof fn initial_is_consistent()
        ensures
            Self::initial().consistent(),
    ;

    proof fn evolved_is_a_transition(self, event: Self::Event)
        ensures
            self.transition(&self.evolved(event)),
    ;

    proof fn transition_is_reflexive(self)
        ensures
            self.transition(&self),
    ;

    proof fn transition_is_transitive(self, middle: Self, last: Self)
        requires
            self.transition(&middle),
            middle.transition(&last),
        ensures
            self.transition(&last),
    ;

    /// A value is consistent exactly where it keeps the invariant of each state.
    proof fn consistent_is_every_invariant_kept(self)
        ensures
            self.consistent() <==> forall|invariant: Self::Invariant| #[trigger]
                self.keeps(invariant),
    ;

    /// Each invariant says something: its example is of its state and breaks it, so an invariant
    /// that refuses nothing of its state does not verify; or, for `NoInvariant`, every value is
    /// consistent.
    proof fn refused_example_is_refused(invariant: Self::Invariant)
        ensures
            match Self::refused_example(invariant) {
                Some(example) => example.of_state(invariant) && !example.keeps(invariant),
                None => forall|aggregate: Self| aggregate.consistent(),
            },
    ;
}

} // verus!
