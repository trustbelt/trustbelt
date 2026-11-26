//! What the actor of a command is told: the domain decides it, and no store or application does.

#[cfg(verus_only)]
use crate::context::BoundedContext;
use vstd::prelude::*;

verus! {

/// What the actor of a command is told. The domain decides it; a store never does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply<Rejection, Waiting> {
    /// The command was rejected, and why. Nothing changed.
    Rejected(Rejection),
    /// Everything the command asked for is done.
    Done,
    /// The command was carried out and something is still awaited.
    Waiting(Waiting),
}

/// The reply to a command that was carried out: what its actor still waits for in the context
/// the chain left (`BoundedContext::awaited`), or `Done`. `Working::awaiting` gives it as code.
pub open spec fn reply_to<B: BoundedContext>(context: B, routed: B::External) -> Reply<
    B::Rejection,
    B::Waiting,
> {
    match context.awaited(&routed) {
        Some(waiting) => Reply::Waiting(waiting),
        None => Reply::Done,
    }
}

} // verus!
