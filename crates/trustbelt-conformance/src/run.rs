//! The conformance run: the same random sequence of operations on a store under test and on the
//! reference `Memory`, compared after each operation.

use crate::coverage::{
    ANSWERED, ANSWERED_AGAIN, Coverage, DELIVERED, DELIVERED_BEYOND, REJECTED, REPEATED,
    REPLY_STORED_BETWEEN, REUSED, SENT_AGAIN, SENT_BY_ANOTHER_ACTOR, TAKEN_BETWEEN,
    TAKEN_FROM_ANOTHER_ACTOR, TURNED_AWAY_CONFLICT, TURNED_AWAY_NO_REQUEST,
    TURNED_AWAY_NOT_AN_ANSWER, TURNED_AWAY_NOT_PERMITTED, TURNED_AWAY_RESERVED, TURNED_AWAY_TAKEN,
    TURNED_AWAY_UNTRUE, UNTRUE_ON_A_REPEAT, carried,
};
use crate::model::{Call, Model, WholeOf};
use crate::operation::{Alongside, Generation, Operation, OperationOf, Trouble};
use crate::port::{self, Between, Inspect, Misbehaving, Under};
use core::fmt::Debug;
use core::ops::{Range, RangeInclusive};
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner};
use proptest_state_machine::ReferenceStateMachine;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Outgoing, Place, Sent, Store, Unavailable};
use trustbelt_domain::work::Working;

/// How a run is drawn: which seeds, how many sequences for each, and how long each is.
#[derive(Clone, Debug)]
pub struct Settings {
    /// Each seed draws its own sequences; the same seed draws the same ones.
    pub seeds: Range<u64>,
    /// How many sequences each seed draws.
    pub cases: u32,
    /// How many operations a sequence has.
    pub length: RangeInclusive<usize>,
}

/// A sequence on which the store under test and the reference differ, shrunk.
#[derive(Clone, Debug)]
pub struct Failure {
    /// The seed that drew it.
    pub seed: u64,
    /// The first difference, and the shrunk sequence.
    pub message: String,
}

/// The reply or failure of `execute` or `answer` for the domain `M`.
pub type Answer<M> = Result<Decided<<M as Model>::Rejection, <M as Model>::Waiting>, Unavailable>;

/// The reference store of the domain `M`.
pub type Reference<M> = Memory<<M as Model>::Working>;

/// What one operation did, as a program sees it.
#[derive(Debug, PartialEq)]
struct Did<R, W> {
    /// What `execute` or `answer` answered.
    answer: Option<Result<Decided<R, W>, Unavailable>>,
    /// What the command carried out in between was answered.
    between: Option<Result<Decided<R, W>, Unavailable>>,
    /// How many writes were asked for.
    writes: u32,
    /// How many attempts were begun (`open`).
    attempts: u32,
    /// How many units of work the store handed out and nothing ended, over the whole sequence.
    left_open: u32,
    /// What was delivered, written with `Debug`.
    delivered: Option<String>,
    /// Why nothing was done.
    idle: Option<&'static str>,
}

impl<R, W> Did<R, W> {
    fn nothing() -> Self {
        Did {
            answer: None,
            between: None,
            writes: 0,
            attempts: 0,
            left_open: 0,
            delivered: None,
            idle: None,
        }
    }
}

/// What a store kept of a command: its actor, its command and the reply.
type Kept<C, E, R, W> = (C, E, Decided<R, W>);

/// What a store holds after an operation, as a program reads it.
#[derive(Debug, PartialEq)]
struct Holds<Seen, C, E, R, W> {
    aggregates: Seen,
    /// What was kept of each identifier used so far, in the order of first use.
    replies: Vec<Option<Kept<C, E, R, W>>>,
    journal: Vec<String>,
    /// Every entry of the outbox, each under the reference's place, written with `Debug`, and
    /// whether it was delivered.
    outbox: Vec<(Place, String, Sent)>,
}

/// How an operation uses its identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Doing {
    Send,
    Resend,
    Reuse,
    OtherActor,
    Reserved,
    Answer,
    /// A delivered request answered with a command drawn as an actor's.
    Misanswer,
}

/// Under which identifier the command in between is carried out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    /// One of its own.
    Elsewhere,
    /// The operation's own, with the operation's own command and actor.
    Twin,
    /// The operation's own, with another command.
    Rival,
}

/// An operation with every pick read: what is done to both stores.
#[derive(Clone, Copy, Debug)]
enum Step<Actor, External> {
    Execute {
        doing: Doing,
        under: Under,
        call: Call<Actor, External>,
        conflicts: u8,
        between: Option<(Under, Call<Actor, External>, Side)>,
    },
    /// The entry at this place, which the reference gave as one not delivered; none when every
    /// entry was delivered.
    Deliver(Option<Place>),
    DeliverBeyond(u8),
    AnswerBeyond {
        past: u8,
        call: Call<Actor, External>,
    },
    Idle(&'static str),
}

type StepOf<M> = Step<<M as Model>::Actor, <M as Model>::External>;
type CallOf<M> = Call<<M as Model>::Actor, <M as Model>::External>;
type DidOf<M> = Did<<M as Model>::Rejection, <M as Model>::Waiting>;
type KeptOf<M> = Kept<
    <M as Model>::Actor,
    <M as Model>::External,
    <M as Model>::Rejection,
    <M as Model>::Waiting,
>;
/// A delivered request's place, and its answers.
type Delivered<M> = (Place, Vec<CallOf<M>>);
type HoldsOf<M> = Holds<
    <M as Model>::Seen,
    <M as Model>::Actor,
    <M as Model>::External,
    <M as Model>::Rejection,
    <M as Model>::Waiting,
>;

/// The first identifier an actor sends under: the first half of a UUID, and zero, so that the run
/// holds identifiers that do not fit in 64 bits.
const SENT_FROM: u128 = 0x0192_5f3a_7c1e_7a4b_0000_0000_0000_0000;

/// What the run remembers between operations.
struct Log<M: Model> {
    /// Every identifier used, with the call it was first used for.
    used: Vec<(Under, CallOf<M>)>,
    /// Every delivered request that has answers: its place and its answers.
    answerable: Vec<(Place, Vec<CallOf<M>>)>,
    /// The place of every delivered request.
    delivered: Vec<Place>,
    /// The number of the next identifier an actor gives.
    next: u64,
}

impl<M: Model> Log<M> {
    fn new() -> Self {
        Log {
            used: Vec::new(),
            answerable: Vec::new(),
            delivered: Vec::new(),
            next: 0,
        }
    }

    fn fresh(&mut self) -> CommandId {
        let id = CommandId::Sent(SENT_FROM + u128::from(self.next));
        self.next += 1;
        id
    }

    fn between(
        &mut self,
        trouble: &Trouble<M::Actor, M::External>,
        under: Under,
        call: CallOf<M>,
    ) -> Option<(Under, CallOf<M>, Side)> {
        match trouble.between {
            None => None,
            Some(Alongside::Other(other)) => {
                Some((Under::Command(self.fresh()), other, Side::Elsewhere))
            }
            Some(Alongside::Twin) => Some((under, call, Side::Twin)),
            Some(Alongside::Rival(other)) => Some((under, other, Side::Rival)),
        }
    }

    fn picked(&self, pick: usize) -> Option<(Under, CallOf<M>)> {
        self.used.get(pick % self.used.len().max(1)).copied()
    }

    fn resolve(&mut self, operation: &OperationOf<M>) -> StepOf<M> {
        match *operation {
            Operation::Send { call, trouble } => {
                let under = Under::Command(self.fresh());
                Step::Execute {
                    doing: Doing::Send,
                    under,
                    call,
                    conflicts: trouble.conflicts,
                    between: self.between(&trouble, under, call),
                }
            }
            Operation::Resend { pick } => match self.picked(pick) {
                Some((under, call)) => Step::Execute {
                    doing: Doing::Resend,
                    under,
                    call,
                    conflicts: 0,
                    between: None,
                },
                None => Step::Idle("nothing to send again"),
            },
            Operation::Reuse { pick, call } => match self.picked(pick) {
                Some((under, _)) => Step::Execute {
                    doing: Doing::Reuse,
                    under,
                    call,
                    conflicts: 0,
                    between: None,
                },
                None => Step::Idle("no identifier to reuse"),
            },
            Operation::OtherActor { pick, actor } => {
                let Some((under, call)) = self.picked(pick) else {
                    return Step::Idle("no identifier to send again");
                };
                let actors = M::ACTORS.len();
                let other = (0..actors)
                    .map(|offset| M::ACTORS[(actor + offset) % actors])
                    .find(|other| *other != call.actor);
                match other {
                    Some(other) => Step::Execute {
                        doing: Doing::OtherActor,
                        under,
                        call: Call {
                            actor: other,
                            routed: call.routed,
                        },
                        conflicts: 0,
                        between: None,
                    },
                    None => Step::Idle("the domain has one actor"),
                }
            }
            Operation::Reserved { place, call } => Step::Execute {
                doing: Doing::Reserved,
                under: Under::Command(CommandId::Answer(Place(u64::from(place)))),
                call,
                conflicts: 0,
                between: None,
            },
            // The place is the reference's choice, read when the step is done (`case`).
            Operation::Deliver => Step::Deliver(None),
            Operation::DeliverBeyond { past } => Step::DeliverBeyond(past),
            Operation::Answer {
                pick,
                choice,
                trouble,
            } => {
                // Only a request not answered yet: an answer sent again is a `Resend`.
                let open: Vec<(Under, CallOf<M>)> = self
                    .answerable
                    .iter()
                    .map(|(place, answers)| {
                        (Under::Answer(*place), answers[choice % answers.len()])
                    })
                    .filter(|(under, _)| !self.used.iter().any(|(used, _)| used == under))
                    .collect();
                match open.get(pick % open.len().max(1)) {
                    Some(&(under, call)) => Step::Execute {
                        doing: Doing::Answer,
                        under,
                        call,
                        conflicts: trouble.conflicts,
                        between: self.between(&trouble, under, call),
                    },
                    None => Step::Idle("no delivered request waits for its answer"),
                }
            }
            Operation::AnswerBeyond { past, call } => Step::AnswerBeyond { past, call },
            Operation::Misanswer { pick, call } => {
                match self.delivered.get(pick % self.delivered.len().max(1)) {
                    Some(&place) => Step::Execute {
                        doing: Doing::Misanswer,
                        under: Under::Answer(place),
                        call,
                        conflicts: 0,
                        between: None,
                    },
                    None => Step::Idle("no request was delivered"),
                }
            }
        }
    }
}

/// Does a step to one store, its places already its own (`Places::here`): gives what it did, and
/// for a delivery the answers to the request delivered.
fn perform<M: Model, S>(
    store: &mut Misbehaving<S>,
    step: &StepOf<M>,
) -> (DidOf<M>, Option<Vec<CallOf<M>>>)
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    store.calm();
    let mut did = Did::nothing();
    let mut delivered = None;
    match *step {
        Step::Execute {
            doing: _,
            under,
            call,
            conflicts,
            between,
        } => {
            store.conflicting(conflicts);
            if let Some((other, other_call, _)) = between {
                store.between(Between {
                    under: other,
                    actor: other_call.actor,
                    routed: other_call.routed,
                    tries: M::TRIES,
                });
            }
            did.answer = Some(port::carry_out(
                store,
                under,
                &call.actor,
                &call.routed,
                M::TRIES,
            ));
            did.writes = store.writes();
            did.attempts = store.attempts();
            did.between = store.calm();
        }
        Step::Deliver(Some(place)) => {
            if let Some(outgoing) = store.entry(place) {
                did.delivered = Some(format!("{outgoing:?}"));
                delivered = Some(match outgoing {
                    Outgoing::Request(request) => M::answers(&request),
                    Outgoing::Later(..) => Vec::new(),
                });
            }
            port::deliver(store, place);
        }
        Step::Deliver(None) => did.idle = Some("every entry was delivered"),
        Step::DeliverBeyond(past) => {
            let place = port::beyond(store, past);
            port::deliver(store, place);
        }
        Step::AnswerBeyond { past, call } => {
            let place = port::beyond(store, past);
            did.answer = Some(port::answer_at(
                store,
                place,
                &call.actor,
                &call.routed,
                M::TRIES,
            ));
            did.writes = store.writes();
            did.attempts = store.attempts();
            store.calm();
        }
        Step::Idle(why) => did.idle = Some(why),
    }
    did.left_open = store.left_open();
    (did, delivered)
}

/// The places of the store under test matched to the reference's, commit by commit: each store
/// gives its own places, and the entries one command wrote are matched by what they hold.
struct Places {
    /// The reference's place of each entry, and the store under test's place of the same entry.
    tested: BTreeMap<Place, Place>,
}

impl Places {
    fn new() -> Self {
        Places {
            tested: BTreeMap::new(),
        }
    }

    /// The store under test's place of the entry at a reference's place; a place the reference
    /// gave no entry stays as it is.
    fn here(&self, place: Place) -> Place {
        self.tested.get(&place).copied().unwrap_or(place)
    }

    /// The reference's place of the entry at a place of the store under test.
    fn there(&self, place: Place) -> Option<Place> {
        self.tested
            .iter()
            .find(|(_, tested)| **tested == place)
            .map(|(reference, _)| *reference)
    }

    /// The step with each reference's place made the store under test's.
    fn localize<M: Model>(&self, step: &StepOf<M>) -> StepOf<M> {
        let under = |under: Under| match under {
            Under::Answer(place) => Under::Answer(self.here(place)),
            Under::Command(id) => Under::Command(id),
        };
        match *step {
            Step::Execute {
                doing,
                under: own,
                call,
                conflicts,
                between,
            } => Step::Execute {
                doing,
                under: under(own),
                call,
                conflicts,
                between: between.map(|(other, call, side)| (under(other), call, side)),
            },
            Step::Deliver(place) => Step::Deliver(place.map(|place| self.here(place))),
            Step::DeliverBeyond(_) | Step::AnswerBeyond { past: _, call: _ } | Step::Idle(_) => {
                *step
            }
        }
    }

    /// Matches the entries both stores wrote since the last match, by what they hold: fails when
    /// they did not write the same.
    fn matched<M: Model, S, T>(&mut self, reference: &S, tested: &T) -> Result<(), String>
    where
        S: Inspect,
        T: Inspect,
        S::Working: Working<Context = M::Context>,
        T::Working: Working<Context = M::Context>,
    {
        let mut new: BTreeMap<String, (Vec<Place>, Vec<Place>)> = BTreeMap::new();
        for (place, written, _) in port::outbox(reference) {
            if !self.tested.contains_key(&place) {
                new.entry(written).or_default().0.push(place);
            }
        }
        for (place, written, _) in port::outbox(tested) {
            if self.there(place).is_none() {
                new.entry(written).or_default().1.push(place);
            }
        }
        for (written, (theirs, ours)) in new {
            if theirs.len() != ours.len() {
                return Err(format!(
                    "the outboxes differ: the reference wrote {} entries {written}, the store \
                     under test {}",
                    theirs.len(),
                    ours.len()
                ));
            }
            self.tested.extend(theirs.into_iter().zip(ours));
        }
        Ok(())
    }
}

/// What a store kept of a command, as the run compares it.
fn kept<M: Model, S>(store: &mut S, id: CommandId) -> Option<KeptOf<M>>
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    port::replied(store, id).map(|receipt| (receipt.actor, receipt.routed, receipt.decided))
}

/// Reads everything a program can read of a store; `there` gives the reference's place of each
/// of its places, and `here` the store's place of each of the reference's.
fn read<M: Model, S>(
    store: &mut S,
    used: &[(Under, CallOf<M>)],
    here: &dyn Fn(Place) -> Place,
    there: &dyn Fn(Place) -> Option<Place>,
) -> Result<HoldsOf<M>, String>
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    let mut journal = Vec::new();
    store.journal(&mut |happened| journal.push(format!("{happened:?}")));
    let mut outbox = Vec::new();
    for (place, written, sent) in port::outbox(store) {
        let Some(reference) = there(place) else {
            return Err(format!(
                "the entry {written} at {place:?} matches none of the reference's"
            ));
        };
        outbox.push((reference, written, sent));
    }
    outbox.sort_by_key(|(place, _, _)| *place);
    let local = |id: CommandId| match id {
        CommandId::Answer(place) => CommandId::Answer(here(place)),
        CommandId::Later(place) => CommandId::Later(here(place)),
        CommandId::Sent(_) => id,
    };
    // Whatever the store gives as one not delivered must be so.
    if let Some(place) = store.undelivered() {
        let waiting = outbox
            .iter()
            .any(|(reference, _, sent)| here(*reference) == place && *sent == Sent::Waiting);
        if !waiting {
            return Err(format!(
                "`undelivered` gave {place:?}, which holds no entry waiting to be delivered"
            ));
        }
    } else if outbox.iter().any(|(_, _, sent)| *sent == Sent::Waiting) {
        return Err("`undelivered` gave none, and an entry waits to be delivered".to_owned());
    }
    Ok(Holds {
        aggregates: M::seen(&store.whole()),
        replies: used
            .iter()
            .map(|(under, _)| kept::<M, S>(store, local(under.id())))
            .collect(),
        journal,
        outbox,
    })
}

/// Fails when a reading of the store under test differs from the reference's.
fn compare<T: Debug + PartialEq>(what: &str, reference: &T, tested: &T) -> Result<(), String> {
    if reference == tested {
        Ok(())
    } else {
        Err(format!(
            "{what} differ: the reference gave {reference:?}, the store under test gave {tested:?}"
        ))
    }
}

/// Fails at the first thing a program sees differently in the two stores.
fn same<M: Model>(
    (did, holds): &(DidOf<M>, HoldsOf<M>),
    (other_did, other_holds): &(DidOf<M>, HoldsOf<M>),
) -> Result<(), String> {
    compare("the answers", &did.answer, &other_did.answer)?;
    compare(
        "the answers to the command in between",
        &did.between,
        &other_did.between,
    )?;
    compare("the writes asked for", &did.writes, &other_did.writes)?;
    compare("the attempts begun", &did.attempts, &other_did.attempts)?;
    compare(
        "the units of work left open",
        &did.left_open,
        &other_did.left_open,
    )?;
    compare(
        "the entries delivered",
        &did.delivered,
        &other_did.delivered,
    )?;
    compare("why nothing was done", &did.idle, &other_did.idle)?;
    compare("the aggregates", &holds.aggregates, &other_holds.aggregates)?;
    compare("the replies", &holds.replies, &other_holds.replies)?;
    compare("the journals", &holds.journal, &other_holds.journal)?;
    compare("the outboxes", &holds.outbox, &other_holds.outbox)
}

/// Fails unless `holds`, with `why`.
fn expect(holds: bool, why: impl FnOnce() -> String) -> Result<(), String> {
    if holds { Ok(()) } else { Err(why()) }
}

/// Fails when what `execute` or `answer` answered on the reference is not what the contract makes
/// of what the store kept of the identifier before (`before`) and after (`after`) the operation,
/// or when a unit of work was left open. The reference is compared with nothing here: this is
/// what holds `execute` itself, which both stores share.
///
/// The command in between comes at the first write and is followed by a repeat (`Tries` is above
/// zero in every model), so a reply stored for the identifier is always read by a later attempt.
fn oracle<M: Model>(
    step: &StepOf<M>,
    answers: Option<bool>,
    before: Option<KeptOf<M>>,
    after: Option<KeptOf<M>>,
    did: &DidOf<M>,
) -> Result<(), String> {
    expect(did.left_open == 0, || {
        format!(
            "{} units of work were left open: each one `open` hands out must end in `commit`, \
             `reject` or `abandon`",
            did.left_open
        )
    })?;
    let Some(outcome) = did.answer else {
        return Ok(());
    };
    let (doing, under, call) = match *step {
        Step::Execute {
            doing,
            under,
            call,
            conflicts: _,
            between: _,
        } => (doing, under, call),
        Step::AnswerBeyond { past: _, call: _ } => {
            return expect(outcome == Err(Unavailable::NoRequest), || {
                format!("an answer to a place past the outbox was answered {outcome:?}")
            });
        }
        Step::Deliver(_) | Step::DeliverBeyond(_) | Step::Idle(_) => return Ok(()),
    };
    if let Under::Command(CommandId::Answer(_)) = under {
        return expect(
            outcome == Err(Unavailable::ReservedForAnswers) && after == before,
            || {
                format!(
                    "an actor sent an identifier reserved for answers and was answered \
                     {outcome:?}, and what was kept went from {before:?} to {after:?}"
                )
            },
        );
    }
    if let Under::Answer(place) = under {
        if doing == Doing::Answer {
            expect(answers == Some(true), || {
                format!(
                    "the model's answer {call:?} to the request at {place:?} does not answer it: \
                     `Model::answers` gives only commands its `answered by` names"
                )
            })?;
        }
        if answers == Some(false) {
            return expect(
                outcome == Err(Unavailable::NotAnAnswer) && after == before,
                || {
                    format!(
                        "a command that does not answer the request at {place:?} was answered \
                         {outcome:?}, and what was kept went from {before:?} to {after:?}"
                    )
                },
            );
        }
    }
    if let Some(earlier) = &before {
        expect(after.as_ref() == Some(earlier), || {
            format!("a stored reply changed: {earlier:?} became {after:?}")
        })?;
    }
    let permitted = M::Working::permits(&call.actor, &call.routed);
    match outcome {
        Err(Unavailable::NotPermitted) => {
            return expect(!permitted && after == before, || {
                format!(
                    "answered `NotPermitted` to an actor that {} the permit, and what was kept \
                     went from {before:?} to {after:?}",
                    if permitted { "holds" } else { "lacks" }
                )
            });
        }
        Err(
            Unavailable::Untrue
            | Unavailable::Conflict
            | Unavailable::IdentifierTaken
            | Unavailable::ReservedForAnswers
            | Unavailable::NoRequest
            | Unavailable::NotAnAnswer,
        )
        | Ok(Decided::Rejected(_) | Decided::Nothing { .. } | Decided::Happened { .. }) => {}
    }
    expect(permitted, || {
        format!("an actor without the permit was answered {outcome:?}")
    })?;
    match after {
        Some((actor, routed, reply)) if actor == call.actor && routed == call.routed => {
            expect(outcome == Ok(reply), || {
                format!(
                    "the command has the reply {reply:?} under its identifier and was answered \
                     {outcome:?}"
                )
            })
        }
        Some(other) => expect(outcome == Err(Unavailable::IdentifierTaken), || {
            format!(
                "the identifier holds another command's reply ({other:?}) and was answered \
                 {outcome:?}"
            )
        }),
        // An answer the domain rejected, or decided as nothing, is told and not kept.
        None if matches!(under, Under::Answer(_)) && outcome.is_ok() => Ok(()),
        None => expect(
            outcome == Err(Unavailable::Untrue) || outcome == Err(Unavailable::Conflict),
            || format!("nothing was kept of the command and it was answered {outcome:?}"),
        ),
    }
}

/// Counts what `execute` or `answer` failed with, and whether the command was attempted again.
fn tally_failure<M: Model>(coverage: &mut Coverage, answer: &Answer<M>, attempts: u32) {
    match answer {
        Ok(Decided::Rejected(_) | Decided::Nothing { .. } | Decided::Happened { .. }) => {}
        Err(Unavailable::NotPermitted) => coverage.saw(TURNED_AWAY_NOT_PERMITTED),
        Err(Unavailable::Untrue) => {
            coverage.saw(TURNED_AWAY_UNTRUE);
            if attempts > 1 {
                coverage.saw(UNTRUE_ON_A_REPEAT);
            }
        }
        Err(Unavailable::Conflict) => coverage.saw(TURNED_AWAY_CONFLICT),
        Err(Unavailable::IdentifierTaken) => coverage.saw(TURNED_AWAY_TAKEN),
        Err(Unavailable::ReservedForAnswers) => coverage.saw(TURNED_AWAY_RESERVED),
        Err(Unavailable::NoRequest) => coverage.saw(TURNED_AWAY_NO_REQUEST),
        Err(Unavailable::NotAnAnswer) => coverage.saw(TURNED_AWAY_NOT_AN_ANSWER),
    }
    if attempts > 1 {
        coverage.saw(REPEATED);
    }
}

/// Counts the reply to a command carried out for the first time: its kind, or that it was
/// rejected. The run counts no reason: the reason is the domain's, which the run compares with
/// the reference's, and each error of a command has its example, proved, in its `command!`.
fn tally_reply<M: Model>(coverage: &mut Coverage, routed: &M::External, answer: &Answer<M>) {
    match answer {
        Ok(Decided::Rejected(_)) => coverage.saw(REJECTED),
        Ok(Decided::Nothing { .. } | Decided::Happened { .. }) => {
            coverage.saw(&carried(M::kind(routed)))
        }
        Err(_) => {}
    }
}

/// Counts what a step did on the reference, and remembers what later operations may pick.
fn learn<M: Model>(
    log: &mut Log<M>,
    coverage: &mut Coverage,
    step: &StepOf<M>,
    did: &DidOf<M>,
    delivered: Option<Delivered<M>>,
    after: &Option<KeptOf<M>>,
) {
    match *step {
        Step::Execute {
            doing,
            under,
            call,
            conflicts: _,
            between,
        } => {
            let Some(answer) = &did.answer else {
                return;
            };
            if let (Some((other, other_call, side)), Some(other_answer)) = (between, &did.between) {
                match side {
                    Side::Elsewhere => {
                        log.used.push((other, other_call));
                        tally_failure::<M>(coverage, other_answer, 1);
                        tally_reply::<M>(coverage, &other_call.routed, other_answer);
                    }
                    Side::Twin => {
                        if other_answer.is_ok() && answer == other_answer {
                            coverage.saw(REPLY_STORED_BETWEEN);
                        }
                    }
                    Side::Rival => {
                        if other_answer.is_ok() && *answer == Err(Unavailable::IdentifierTaken) {
                            coverage.saw(TAKEN_BETWEEN);
                        }
                    }
                }
            }
            tally_failure::<M>(coverage, answer, did.attempts);
            if let (Err(Unavailable::IdentifierTaken), Some((actor, _, _))) = (answer, after)
                && *actor != call.actor
            {
                coverage.saw(TAKEN_FROM_ANOTHER_ACTOR);
            }
            match doing {
                Doing::Send | Doing::Answer => {
                    log.used.push((under, call));
                    if doing == Doing::Answer {
                        coverage.saw(ANSWERED);
                    }
                    tally_reply::<M>(coverage, &call.routed, answer);
                }
                Doing::Resend => {
                    coverage.saw(SENT_AGAIN);
                    if let (Under::Answer(_), Ok(_)) = (under, answer) {
                        coverage.saw(ANSWERED_AGAIN);
                    }
                }
                Doing::Reuse => coverage.saw(REUSED),
                Doing::OtherActor => coverage.saw(SENT_BY_ANOTHER_ACTOR),
                Doing::Reserved => {}
                // A command that answers the request, carried out for the first time, is used as
                // an answer is; any other changed nothing.
                Doing::Misanswer => {
                    let first = !log.used.iter().any(|(used, _)| *used == under);
                    if first && after.is_some() {
                        log.used.push((under, call));
                        coverage.saw(ANSWERED);
                        tally_reply::<M>(coverage, &call.routed, answer);
                    }
                }
            }
        }
        Step::Deliver(_) => {
            if let Some((place, answers)) = delivered {
                coverage.saw(DELIVERED);
                log.delivered.push(place);
                if !answers.is_empty() {
                    log.answerable.push((place, answers));
                }
            }
        }
        Step::DeliverBeyond(_) => coverage.saw(DELIVERED_BEYOND),
        Step::AnswerBeyond { past: _, call: _ } => {
            if let Some(answer) = &did.answer {
                tally_failure::<M>(coverage, answer, did.attempts);
            }
        }
        Step::Idle(_) => {}
    }
}

/// For a command carried out as the answer to the request at a place, whether it answers that
/// request; `None` for any other step, and where no request stands at the place.
fn answering<M: Model, S>(store: &mut S, step: &StepOf<M>) -> Option<bool>
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    match *step {
        Step::Execute {
            doing: _,
            under: Under::Answer(place),
            call,
            conflicts: _,
            between: _,
        } => port::answers_at(store, place, &call.routed),
        Step::Execute {
            doing: _,
            under: Under::Command(_),
            call: _,
            conflicts: _,
            between: _,
        }
        | Step::Deliver(_)
        | Step::DeliverBeyond(_)
        | Step::AnswerBeyond { past: _, call: _ }
        | Step::Idle(_) => None,
    }
}

/// The identifier whose reply an operation may read or write.
fn touched<M: Model>(step: &StepOf<M>) -> Option<CommandId> {
    match step {
        Step::Execute {
            doing: _,
            under,
            call: _,
            conflicts: _,
            between: _,
        } => Some(under.id()),
        Step::Deliver(_)
        | Step::DeliverBeyond(_)
        | Step::AnswerBeyond { past: _, call: _ }
        | Step::Idle(_) => None,
    }
}

/// Runs one sequence on a fresh store under test and a fresh reference.
fn case<M: Model, S>(
    operations: &[OperationOf<M>],
    seen: Option<&Arc<AtomicUsize>>,
    under_test: &impl Fn() -> S,
    coverage: &mut Coverage,
) -> Result<(), String>
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    let mut reference = Misbehaving::new(M::reference());
    let mut tested = Misbehaving::new(under_test());
    let mut log = Log::<M>::new();
    let mut places = Places::new();
    let same_place = |place: Place| place;
    let known = |place: Place| Some(place);
    places.matched::<M, _, _>(&reference, &tested)?;
    let first = read::<M, _>(&mut reference, &log.used, &same_place, &known)
        .map_err(|wrong| format!("before any operation, the reference: {wrong}"))?;
    let other = read::<M, _>(
        &mut tested,
        &log.used,
        &|place| places.here(place),
        &|place| places.there(place),
    )
    .map_err(|wrong| format!("before any operation: {wrong}"))?;
    same::<M>(&(Did::nothing(), first), &(Did::nothing(), other))
        .map_err(|difference| format!("before any operation: {difference}"))?;
    for (index, operation) in operations.iter().enumerate() {
        if let Some(seen) = seen {
            seen.fetch_add(1, Ordering::SeqCst);
        }
        let mut step = log.resolve(operation);
        if let Step::Deliver(_) = step {
            step = Step::Deliver(reference.undelivered());
        }
        let id = touched::<M>(&step);
        let before = id.and_then(|id| kept::<M, _>(&mut reference, id));
        let answers = answering::<M, _>(&mut reference, &step);
        let (did, delivered) = perform::<M, _>(&mut reference, &step);
        let (other_did, _) = perform::<M, _>(&mut tested, &places.localize::<M>(&step));
        let after = id.and_then(|id| kept::<M, _>(&mut reference, id));
        oracle::<M>(&step, answers, before, after, &did).map_err(|wrong| {
            format!("at operation {index}, {step:?}: the reference broke the contract: {wrong}")
        })?;
        let delivered = match (step, delivered) {
            (Step::Deliver(Some(place)), Some(answers)) => Some((place, answers)),
            _ => None,
        };
        learn(&mut log, coverage, &step, &did, delivered, &after);
        let at = |wrong: String| format!("at operation {index}, {step:?}: {wrong}");
        places.matched::<M, _, _>(&reference, &tested).map_err(at)?;
        let expected = (
            did,
            read::<M, _>(&mut reference, &log.used, &same_place, &known).map_err(at)?,
        );
        let actual = (
            other_did,
            read::<M, _>(
                &mut tested,
                &log.used,
                &|place| places.here(place),
                &|place| places.there(place),
            )
            .map_err(at)?,
        );
        same::<M>(&expected, &actual).map_err(at)?;
    }
    Ok(())
}

/// The bytes of the generator's seed.
fn seeded(seed: u64) -> [u8; 32] {
    let mut bytes = [0_u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    bytes
}

/// Runs the same random sequences of operations on a store under test and on the reference store
/// of `M`, and compares after each operation everything a program can observe: what `execute` or
/// `answer` answered and what the command carried out in between was answered, how many writes
/// and attempts it asked for, how many units of work were left open, which place was delivered,
/// every aggregate the store holds, as it gives them whole for the run (`Inspect::whole`), what was
/// kept of every identifier used so far (the actor, the command and the reply), the journal, and
/// the outbox: each entry under the place the reference gave it, matched commit by commit by what
/// it holds, since each store gives its own places, and whether it was delivered; and that what
/// `undelivered` gives waits to be delivered.
///
/// It also holds the reference to what the contract makes of each answer (`oracle`): an
/// identifier reserved for answers is refused, a reply kept under the identifier is given to the
/// same actor with the same command and `IdentifierTaken` answered to anyone else, a reply stored
/// by another writer between two attempts is answered and never `Conflict`, an answer to a place
/// past the outbox is `NoRequest`, and every unit of work ends. This is what holds `execute` and
/// `answer`, which both stores share.
///
/// Both stores are wrapped in `Misbehaving` and armed alike, so the run reaches the repeat after
/// a conflict. `under_test` makes a fresh store for each sequence, holding what `M::reference`
/// holds; its working set may be another than the reference's, over a port of its own, of the
/// same bounded context. Fails with the first sequence that differs, shrunk; gives what the run made happen.
pub fn run<M: Model, S>(
    settings: &Settings,
    under_test: impl Fn() -> S,
) -> Result<Coverage, Failure>
where
    S: Inspect<Whole = WholeOf<M>>,
    S::Working: Working<Context = M::Context>,
{
    let mut total = Coverage::new();
    for seed in settings.seeds.clone() {
        let config = Config {
            cases: settings.cases,
            failure_persistence: None,
            ..Config::default()
        };
        let rng = TestRng::from_seed(RngAlgorithm::ChaCha, &seeded(seed));
        let mut runner = TestRunner::new_with_rng(config, rng);
        let strategy = Generation::<M>::sequential_strategy(settings.length.clone());
        let coverage = RefCell::new(Coverage::new());
        let outcome = runner.run(&strategy, |(_, operations, seen)| {
            let mut counted = Coverage::new();
            let result = case::<M, S>(&operations, seen.as_ref(), &under_test, &mut counted);
            coverage.borrow_mut().add(&counted);
            result.map_err(TestCaseError::fail)
        });
        match outcome {
            Ok(()) => total.add(&coverage.borrow()),
            Err(TestError::Fail(reason, (_, operations, _))) => {
                let listed: Vec<String> = operations
                    .iter()
                    .enumerate()
                    .map(|(index, operation)| format!("  {index}: {operation:?}"))
                    .collect();
                return Err(Failure {
                    seed,
                    message: format!("{reason}\nshrunk sequence:\n{}", listed.join("\n")),
                });
            }
            Err(TestError::Abort(reason)) => {
                return Err(Failure {
                    seed,
                    message: format!("the run stopped: {reason}"),
                });
            }
        }
    }
    Ok(total)
}
