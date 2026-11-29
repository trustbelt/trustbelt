//! What a domain gives the conformance run: its types, the reference store it starts from, how
//! its aggregates are compared, how its commands are drawn, and the names of what must happen.

use core::fmt::Debug;
use proptest::strategy::BoxedStrategy;
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{Tries, Values};
use trustbelt_domain::context::Sound;
use trustbelt_domain::work::Over;
use trustbelt_domain::work::{Held, Whole};

/// The port that holds a domain's whole bounded context in memory (`ShopInMemory`): what the run
/// compares of the aggregates, read from every store alike (`port::Inspect::whole`).
pub type WholeOf<M> = <<M as Model>::Working as Over>::Port;

/// A command and who sends it.
#[derive(Clone, Copy, Debug)]
pub struct Call<Actor, External> {
    pub actor: Actor,
    pub routed: External,
}

/// Something the coverage of a run cannot reach, and why.
#[derive(Clone, Copy, Debug)]
pub struct Unreachable {
    /// The name as the coverage writes it, such as `turned away: untrue`.
    pub what: &'static str,
    /// Why no sequence of operations from the outside reaches it.
    pub why: &'static str,
}

/// A domain, as the conformance run sees it. It is written once for each domain, in a plain crate
/// beside the domain crate, since a domain crate holds no test.
pub trait Model: 'static {
    type Context: Sound<
            External = Self::External,
            Actor = Self::Actor,
            DomainEvent = Self::DomainEvent,
            Request = Self::Request,
            Rejection = Self::Rejection,
            Waiting = Self::Waiting,
        >;
    /// The working set of the reference store: over the port that holds the context in memory
    /// (`ShopWorking<ShopInMemory>`). A store under test may have another, over a port of its own,
    /// of the same bounded context.
    type Working: Whole<Context = Self::Context> + Held + Values;
    type External: Copy + Debug + PartialEq + 'static;
    type Actor: Copy + Debug + PartialEq + 'static;
    type DomainEvent: Debug;
    type Request: Copy + Debug;
    type Rejection: Copy + Debug + PartialEq;
    type Waiting: Copy + Debug + PartialEq;
    /// What the run compares of the aggregates two stores hold.
    type Seen: Debug + PartialEq;
    /// What the generator remembers of the commands it drew, to draw the next ones.
    type Plan: Clone + Debug + 'static;

    /// How many times `execute` carries a command out again after a conflict.
    const TRIES: Tries;

    /// Every actor, so that the run can send a command under an identifier used before by another
    /// actor.
    const ACTORS: &'static [Self::Actor];

    /// The name of every kind of external command; each must be carried out in the coverage run.
    const KINDS: &'static [&'static str];

    /// What the coverage run is excused from, each with its reason. This list is the only excuse.
    const UNREACHABLE: &'static [Unreachable];

    /// The reference store every run starts from. A store under test starts holding the same.
    fn reference() -> Memory<Self::Working>;

    /// What the run compares of the aggregates a store holds, read whole in memory.
    fn seen(whole: &WholeOf<Self>) -> Self::Seen;

    /// What the generator knows before the first command.
    fn plan() -> Self::Plan;

    /// A command an actor sends. Draw commands that make long chains, and also actors without the
    /// permit and facts that are untrue.
    fn draw(plan: &Self::Plan) -> BoxedStrategy<Call<Self::Actor, Self::External>>;

    /// What the generator learns from a command it drew.
    fn planned(plan: &mut Self::Plan, call: &Call<Self::Actor, Self::External>);

    /// The answers the outside may give to a request, each a command that answers it
    /// (`BoundedContext::answers`, the request's `answered by`); none when nothing answers it, or
    /// where the model draws no answer to it. The run picks one, and fails on one that does not
    /// answer the request.
    fn answers(request: &Self::Request) -> Vec<Call<Self::Actor, Self::External>>;

    /// The kind of an external command, one of `KINDS`.
    fn kind(routed: &Self::External) -> &'static str;
}
