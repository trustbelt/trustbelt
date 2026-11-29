//! A pair of bounded contexts carried out in memory: the working set of a pair (`BothWorking`),
//! made of the working sets of its two contexts and the code of what ties them (`Knit`), and the
//! code of a question about one context wherever it stands in a whole of several (`Asks`,
//! `Reaches`, `Locates`).
//!
//! The working set of a pair is a working set like any other (`Working`, `Over`, `Whole`), so a
//! store, the reference store in memory and `work::carry` take it as they take the working set of
//! one context: a command of either side and everything it leads to at once, in both contexts, is
//! one unit of work, proved to be the pair's `carried`. It is `Joinable` and `Completes` itself,
//! so that a pair stands on the right of another.

use crate::both::{
    Both, Either, EventOfBoth, ExternalOfBoth, Finds, Here, InternalOfBoth, Last, Link, Open,
    RejectionOfBoth, ThenOf, ThenOfBoth, There, Untied,
};
#[cfg(verus_only)]
use crate::both::{then_left, then_right, thens_left, thens_right};
use crate::context::{BoundedContext, Routed};
use crate::policy::Then;
use crate::work::{
    ActorOf, Completes, DomainEventOf, ExternalOf, Held, InternalOf, Joinable, Over, RequestOf,
    Whole, Working,
};
use vstd::prelude::*;

verus! {

/// What the policy of an event of the context of a working set issues.
pub type ThenOfWorking<W> = Then<InternalOf<W>, ExternalOf<W>, RequestOf<W>>;

/// A question asked of the working set of one context about the context its store showed when
/// the unit of work was opened, what a fact is checked against; asking changes nothing.
pub trait Asks<WC: Working>: Sized {
    /// What the question gets back.
    type Answer;

    /// The answer, as a formula of the context the store showed.
    spec fn answer(self, shown: WC::Context) -> Self::Answer;

    /// The answer, asked through the working set.
    fn ask(self, working: &mut WC) -> (answer: Self::Answer)
        ensures
            answer == self.answer(old(working).opened_on()),
            final(working).view() == old(working).view(),
            final(working).opened_on() == old(working).opened_on(),
    ;
}

/// The code of `Finds`: the working set of the context found in the working set of the whole,
/// asked a question there, and an internal command of that context issued as one of the whole.
#[diagnostic::on_unimplemented(
    message = "the tie's locator `{Self}` does not find `{WC}` in `{WT}`",
    note = "a tie stands in a pair only beside the contexts it names after `to`, where the locators of `joins` find them: drive the working set the `joins` writes, `<Joined>Working` over a port of each context, in the order of `joins` (`trustbelt docs blocks tie joins`), and never name a pair of a tie by hand"
)]
pub trait Reaches<WC: Working, WT: Working>: Finds<WC::Context, WT::Context> where
    WC::Context: Open,
    WT::Context: Open,
 {
    /// The question asked of the context found, as the store of the whole showed it.
    fn ask<Q: Asks<WC>>(whole: &mut WT, question: Q) -> (answer: Q::Answer)
        ensures
            answer == question.answer(Self::part(old(whole).opened_on())),
            final(whole).view() == old(whole).view(),
            final(whole).opened_on() == old(whole).opened_on(),
    ;

    /// An internal command of the context found, as one of the whole (`Finds::internal`).
    fn lifted(command: InternalOf<WC>) -> (lifted: InternalOf<WT>)
        ensures
            lifted == Self::internal(command),
    ;
}

/// The working set a locator (`Last`, `Here`, `There`) finds in the working set of a whole: what
/// the code of a tie asks its questions of, named by the locator and the whole alone, so that a
/// tie's code is written for the working set of the context it reads over any port of it.
pub trait Locates<WT> {
    /// The working set found.
    type Found;
}

impl<WC> Locates<WC> for Last {
    type Found = WC;
}

impl<WA, WB, K> Locates<BothWorking<WA, WB, K>> for Here {
    type Found = WA;
}

impl<WA, WB, K, F: Locates<WB>> Locates<BothWorking<WA, WB, K>> for There<F> {
    type Found = F::Found;
}

/// The code of a tie between two contexts (`both::Tie`), each part proved equal to its formula:
/// what an event of the left issues into the right, and the facts a command of the left carries
/// about the right, checked against what the store of the right showed and read there.
pub trait Knit<WA: Completes, WB: Working>: Link<WA::Context, WB::Context> where
    WA::Context: Open,
    WB::Context: Open,
 {
    /// What the event of the left issues into the right (`Tie::then_left`).
    fn issues(happened: &DomainEventOf<WA>) -> (then: Vec<ThenOfWorking<WB>>)
        ensures
            then@ =~= Self::then_left(*happened),
    ;

    /// Whether what a command of the left says of the right is true of what the store of the
    /// right showed when the unit of work was opened (`Tie::fact`).
    fn checks(right: &mut WB, routed: &ExternalOf<WA>) -> (truthful: bool)
        ensures
            truthful == Self::fact(old(right).opened_on(), *routed),
            final(right).view() == old(right).view(),
            final(right).opened_on() == old(right).opened_on(),
    ;

    /// The command of the left, with each field a fact says read: those of the left's own facts
    /// from the left (`Completes::complete`), those the tie states of the right from the right,
    /// each from what its store showed, and every other field as it came.
    fn completes(left: &mut WA, right: &mut WB, routed: ExternalOf<WA>) -> (read: ExternalOf<WA>)
        ensures
            WA::sent_alike(read, routed),
            old(left).opened_on().truthful(&read),
            Self::fact(old(right).opened_on(), read),
            final(left).view() == old(left).view(),
            final(left).opened_on() == old(left).opened_on(),
            final(right).view() == old(right).view(),
            final(right).opened_on() == old(right).opened_on(),
    ;
}

/// The code of two contexts side by side that nothing ties: nothing issued into the right, no
/// fact of the left about it, and each command of the left completed by the left alone. Only a
/// left that is `Whole` stands untied, a context no tie states a fact of: a tied one stands in a
/// pair only with its own tie, which checks its facts.
impl<WA: Completes + Whole, WB: Working> Knit<WA, WB> for Untied where
    WA::Context: Open,
    WB::Context: Open,
 {
    fn issues(_happened: &DomainEventOf<WA>) -> (then: Vec<ThenOfWorking<WB>>) {
        Vec::new()
    }

    fn checks(_right: &mut WB, _routed: &ExternalOf<WA>) -> (truthful: bool) {
        true
    }

    fn completes(left: &mut WA, _right: &mut WB, routed: ExternalOf<WA>) -> (read: ExternalOf<WA>) {
        left.complete(routed)
    }
}

/// The ports of two contexts side by side: what the working set of a pair is made over.
pub struct BothPort<PA, PB> {
    pub left: PA,
    pub right: PB,
}

/// The working sets of two contexts side by side, tied by `K`: the working set of the pair
/// `Both<WA::Context, WB::Context, K>`. Each side sees, writes and reads what its own working set
/// does; the pair sees both.
pub struct BothWorking<WA, WB, K> {
    pub left: WA,
    pub right: WB,
    pub tie: core::marker::PhantomData<K>,
}

/// What the policy of an event of the left issues, as the pair's.
fn lifted_left<A: BoundedContext, B: BoundedContext>(thens: Vec<ThenOf<A>>) -> (lifted: Vec<
    ThenOfBoth<A, B>,
>)
    ensures
        lifted@ =~= thens_left::<A, B>(thens@),
{
    let ghost all = thens@;
    let mut thens = thens;
    let mut lifted: Vec<ThenOfBoth<A, B>> = Vec::new();
    while !thens.is_empty()
        invariant
            all.len() == lifted@.len() + thens@.len(),
            forall|at: int|
                0 <= at < lifted@.len() ==> #[trigger] lifted@[at] == then_left::<A, B>(all[at]),
            forall|at: int|
                0 <= at < thens@.len() ==> #[trigger] thens@[at] == all[lifted@.len() + at],
        decreases thens.len(),
    {
        let ghost before = thens@;
        let then = thens.remove(0);
        assert(then == all[lifted@.len() as int]);
        assert forall|at: int| 0 <= at < thens@.len() implies #[trigger] thens@[at] == all[(
        lifted@.len() + 1) + at] by {
            assert(thens@[at] == before[at + 1]);
        }
        let one = match then {
            Then::Now(command) => Then::Now(Either::Left(command)),
            Then::Attempt(command) => Then::Attempt(Either::Left(command)),
            Then::Outside(request) => Then::Outside(Either::Left(request)),
            Then::Later(command, why) => Then::Later(Either::Left(command), why),
        };
        lifted.push(one);
    }
    lifted
}

/// What the policy of an event of the right, or the tie of an event of the left, issues into
/// the right, as the pair's.
fn lifted_right<A: BoundedContext, B: BoundedContext>(thens: Vec<ThenOf<B>>) -> (lifted: Vec<
    ThenOfBoth<A, B>,
>)
    ensures
        lifted@ =~= thens_right::<A, B>(thens@),
{
    let ghost all = thens@;
    let mut thens = thens;
    let mut lifted: Vec<ThenOfBoth<A, B>> = Vec::new();
    while !thens.is_empty()
        invariant
            all.len() == lifted@.len() + thens@.len(),
            forall|at: int|
                0 <= at < lifted@.len() ==> #[trigger] lifted@[at] == then_right::<A, B>(all[at]),
            forall|at: int|
                0 <= at < thens@.len() ==> #[trigger] thens@[at] == all[lifted@.len() + at],
        decreases thens.len(),
    {
        let ghost before = thens@;
        let then = thens.remove(0);
        assert(then == all[lifted@.len() as int]);
        assert forall|at: int| 0 <= at < thens@.len() implies #[trigger] thens@[at] == all[(
        lifted@.len() + 1) + at] by {
            assert(thens@[at] == before[at + 1]);
        }
        let one = match then {
            Then::Now(command) => Then::Now(Either::Right(command)),
            Then::Attempt(command) => Then::Attempt(Either::Right(command)),
            Then::Outside(request) => Then::Outside(Either::Right(request)),
            Then::Later(command, why) => Then::Later(Either::Right(command), why),
        };
        lifted.push(one);
    }
    lifted
}

/// A command of either side is applied by that side's working set, the other as it was; the
/// policy of an event of the left is its own, then what the tie issues into the right
/// (`Knit::issues`); the facts of a command of the left are the left's own and the tie's, each
/// checked against what its store showed.
impl<WA, WB, K> Working for BothWorking<WA, WB, K> where
    WA: Joinable + Completes,
    WB: Joinable + Completes,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    type Context = Both<WA::Context, WB::Context, K>;

    type Writes = (WA::Writes, WB::Writes);

    open spec fn view(&self) -> Self::Context {
        Both { left: self.left.view(), right: self.right.view(), link: arbitrary() }
    }

    open spec fn opened_on(&self) -> Self::Context {
        Both { left: self.left.opened_on(), right: self.right.opened_on(), link: arbitrary() }
    }

    open spec fn written_over(opened_on: Self::Context, writes: Self::Writes) -> Self::Context {
        Both {
            left: WA::written_over(opened_on.left, writes.0),
            right: WB::written_over(opened_on.right, writes.1),
            link: opened_on.link,
        }
    }

    fn apply(
        &mut self,
        routed: &Routed<
            ExternalOfBoth<WA::Context, WB::Context>,
            InternalOfBoth<WA::Context, WB::Context>,
        >,
    ) -> (applied: Result<
        Option<EventOfBoth<WA::Context, WB::Context>>,
        RejectionOfBoth<WA::Context, WB::Context>,
    >) {
        match routed {
            Routed::External(command) => self.apply_sent(command),
            Routed::Internal(command) => self.apply_issued(command),
        }
    }

    fn react(happened: &EventOfBoth<WA::Context, WB::Context>) -> (then: Vec<
        ThenOfBoth<WA::Context, WB::Context>,
    >) {
        match happened {
            Either::Left(event) => {
                let mut own = lifted_left::<WA::Context, WB::Context>(WA::react(event));
                let mut across = lifted_right::<WA::Context, WB::Context>(K::issues(event));
                own.append(&mut across);
                own
            },
            Either::Right(event) => lifted_right::<WA::Context, WB::Context>(WB::react(event)),
        }
    }

    fn checks(&mut self, routed: &ExternalOfBoth<WA::Context, WB::Context>) -> (truthful: bool) {
        match *routed {
            Either::Left(command) => {
                if self.left.checks(&command) {
                    K::checks(&mut self.right, &command)
                } else {
                    false
                }
            },
            Either::Right(command) => self.right.checks(&command),
        }
    }

    fn permits(
        actor: &Either<ActorOf<WA>, ActorOf<WB>>,
        routed: &ExternalOfBoth<WA::Context, WB::Context>,
    ) -> (permitted: bool) {
        match actor {
            Either::Left(who) => match *routed {
                Either::Left(command) => WA::permits(who, &command),
                Either::Right(_) => false,
            },
            Either::Right(who) => match *routed {
                Either::Right(command) => WB::permits(who, &command),
                Either::Left(_) => false,
            },
        }
    }

    fn answering(
        request: &Either<RequestOf<WA>, RequestOf<WB>>,
        routed: &ExternalOfBoth<WA::Context, WB::Context>,
    ) -> (answers: bool) {
        match request {
            Either::Left(asked) => match *routed {
                Either::Left(command) => WA::answering(asked, &command),
                Either::Right(_) => false,
            },
            Either::Right(asked) => match *routed {
                Either::Right(command) => WB::answering(asked, &command),
                Either::Left(_) => false,
            },
        }
    }

    fn awaiting(&mut self, routed: &ExternalOfBoth<WA::Context, WB::Context>) -> (waiting: Option<
        Either<<WA::Context as BoundedContext>::Waiting, <WB::Context as BoundedContext>::Waiting>,
    >) {
        match *routed {
            Either::Left(command) => match self.left.awaiting(&command) {
                Some(waiting) => {
                    let lifted = Either::Left(waiting);
                    Some(lifted)
                },
                None => None,
            },
            Either::Right(command) => match self.right.awaiting(&command) {
                Some(waiting) => {
                    let lifted = Either::Right(waiting);
                    Some(lifted)
                },
                None => None,
            },
        }
    }

    fn same_command(
        first: &ExternalOfBoth<WA::Context, WB::Context>,
        second: &ExternalOfBoth<WA::Context, WB::Context>,
    ) -> (same: bool) {
        match *first {
            Either::Left(one) => match *second {
                Either::Left(other) => WA::same_command(&one, &other),
                Either::Right(_) => false,
            },
            Either::Right(one) => match *second {
                Either::Right(other) => WB::same_command(&one, &other),
                Either::Left(_) => false,
            },
        }
    }

    fn same_actor(
        first: &Either<ActorOf<WA>, ActorOf<WB>>,
        second: &Either<ActorOf<WA>, ActorOf<WB>>,
    ) -> (same: bool) {
        match first {
            Either::Left(one) => match second {
                Either::Left(other) => WA::same_actor(one, other),
                Either::Right(_) => false,
            },
            Either::Right(one) => match second {
                Either::Right(other) => WB::same_actor(one, other),
                Either::Left(_) => false,
            },
        }
    }

    fn kept_aside(&self) -> (aside: Self::Writes) {
        (self.left.kept_aside(), self.right.kept_aside())
    }

    fn back_to(&mut self, aside: Self::Writes) {
        let (left, right) = aside;
        self.left.back_to(left);
        self.right.back_to(right);
    }
}

impl<WA, WB, K> Joinable for BothWorking<WA, WB, K> where
    WA: Joinable + Completes,
    WB: Joinable + Completes,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    fn apply_sent(&mut self, routed: &ExternalOfBoth<WA::Context, WB::Context>) -> (applied: Result<
        Option<EventOfBoth<WA::Context, WB::Context>>,
        RejectionOfBoth<WA::Context, WB::Context>,
    >) {
        match *routed {
            Either::Left(command) => match self.left.apply_sent(&command) {
                Ok(Some(event)) => Ok(Some(Either::Left(event))),
                Ok(None) => Ok(None),
                Err(why) => Err(Either::Left(why)),
            },
            Either::Right(command) => match self.right.apply_sent(&command) {
                Ok(Some(event)) => Ok(Some(Either::Right(event))),
                Ok(None) => Ok(None),
                Err(why) => Err(Either::Right(why)),
            },
        }
    }

    fn apply_issued(&mut self, routed: &InternalOfBoth<WA::Context, WB::Context>) -> (applied:
        Result<
        Option<EventOfBoth<WA::Context, WB::Context>>,
        RejectionOfBoth<WA::Context, WB::Context>,
    >) {
        match routed {
            Either::Left(command) => match self.left.apply_issued(command) {
                Ok(Some(event)) => Ok(Some(Either::Left(event))),
                Ok(None) => Ok(None),
                Err(why) => Err(Either::Left(why)),
            },
            Either::Right(command) => match self.right.apply_issued(command) {
                Ok(Some(event)) => Ok(Some(Either::Right(event))),
                Ok(None) => Ok(None),
                Err(why) => Err(Either::Right(why)),
            },
        }
    }
}

/// A command of the left is completed by the tie (`Knit::completes`), one of the right by the
/// right.
impl<WA, WB, K> Completes for BothWorking<WA, WB, K> where
    WA: Joinable + Completes,
    WB: Joinable + Completes,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    open spec fn sent_alike(
        first: ExternalOfBoth<WA::Context, WB::Context>,
        second: ExternalOfBoth<WA::Context, WB::Context>,
    ) -> bool {
        match (first, second) {
            (Either::Left(one), Either::Left(other)) => WA::sent_alike(one, other),
            (Either::Right(one), Either::Right(other)) => WB::sent_alike(one, other),
            (Either::Left(_), Either::Right(_)) | (Either::Right(_), Either::Left(_)) => false,
        }
    }

    fn complete(&mut self, routed: ExternalOfBoth<WA::Context, WB::Context>) -> (read:
        ExternalOfBoth<WA::Context, WB::Context>) {
        match routed {
            Either::Left(command) => Either::Left(
                K::completes(&mut self.left, &mut self.right, command),
            ),
            Either::Right(command) => Either::Right(self.right.complete(command)),
        }
    }
}

/// Made over the ports of both sides, and giving each its writes.
impl<WA, WB, K> Over for BothWorking<WA, WB, K> where
    WA: Joinable + Completes + Over,
    WB: Joinable + Completes + Over,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    type Port = BothPort<WA::Port, WB::Port>;

    open spec fn shows(port: &Self::Port) -> Self::Context {
        Both { left: WA::shows(&port.left), right: WB::shows(&port.right), link: arbitrary() }
    }

    fn over(port: Self::Port) -> (working: Self) {
        BothWorking {
            left: WA::over(port.left),
            right: WB::over(port.right),
            tie: core::marker::PhantomData,
        }
    }

    fn written(self) -> (port: Self::Port) {
        BothPort { left: self.left.written(), right: self.right.written() }
    }
}

/// A pair is a whole a store drives: its left stands with the tie that checks the facts stated
/// of it (`Untied` only for a left that is `Whole`), and its right is a whole itself, a context
/// no tie states a fact of or the pair of the contexts after, so that no tied context is driven
/// but joined with its own tie.
impl<WA, WB, K> Whole for BothWorking<WA, WB, K> where
    WA: Joinable + Completes,
    WB: Joinable + Completes + Whole,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {

}

impl<WA, WB, K> Held for BothWorking<WA, WB, K> where
    WA: Joinable + Completes + Held,
    WB: Joinable + Completes + Held,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    fn initial() -> (port: Self::Port) {
        BothPort { left: WA::initial(), right: WB::initial() }
    }

    fn copied(port: &Self::Port) -> (copy: Self::Port) {
        BothPort { left: WA::copied(&port.left), right: WB::copied(&port.right) }
    }
}

impl<WC: Working> Reaches<WC, WC> for Last where WC::Context: Open {
    fn ask<Q: Asks<WC>>(whole: &mut WC, question: Q) -> (answer: Q::Answer) {
        question.ask(whole)
    }

    fn lifted(command: InternalOf<WC>) -> (lifted: InternalOf<WC>) {
        command
    }
}

impl<WA, WB, K> Reaches<WA, BothWorking<WA, WB, K>> for Here where
    WA: Joinable + Completes,
    WB: Joinable + Completes,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
 {
    fn ask<Q: Asks<WA>>(whole: &mut BothWorking<WA, WB, K>, question: Q) -> (answer: Q::Answer) {
        question.ask(&mut whole.left)
    }

    fn lifted(command: InternalOf<WA>) -> (lifted: InternalOfBoth<WA::Context, WB::Context>) {
        Either::Left(command)
    }
}

impl<WA, WB, K, WC, F> Reaches<WC, BothWorking<WA, WB, K>> for There<F> where
    WA: Joinable + Completes,
    WB: Joinable + Completes,
    WA::Context: Open,
    WB::Context: Open,
    K: Knit<WA, WB>,
    WC: Working,
    WC::Context: Open,
    F: Reaches<WC, WB>,
 {
    fn ask<Q: Asks<WC>>(whole: &mut BothWorking<WA, WB, K>, question: Q) -> (answer: Q::Answer) {
        F::ask(&mut whole.right, question)
    }

    fn lifted(command: InternalOf<WC>) -> (lifted: InternalOfBoth<WA::Context, WB::Context>) {
        Either::Right(F::lifted(command))
    }
}

} // verus!
