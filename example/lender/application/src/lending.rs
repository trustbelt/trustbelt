//! The lender's application: the store, the outside with the world in it, and a named method for
//! everything the world may ask of the lender, each proved to be one step of the bounded context
//! in the frame's terms.
//!
//! An adapter (a controller, a command line, a consumer of a queue) establishes who is acting and
//! calls a method here with what that actor said, under the number the actor chose for it. The
//! method reads the rest of the world, says the command, and sends it through the frame under
//! `CommandId::Sent` of that number, so no adapter can hand in an identifier kept for answers; the
//! frame reads the facts on the unit of work and checks the permit. The method decides nothing:
//! what happens is the domain's.

use crate::outside::LenderOutside;
#[cfg(verus_only)]
use crate::reads::application_of;
use crate::reads::{ApplicationView, FreshReads};
use crate::said::{
    Accepting, Adjusting, Applying, Deciding, Expiring, RecordingKyc, RecordingScore, Registering,
    Repaying,
};
use crate::systems::{Clock, CreditBureau, KycProvider, Notices, Payments};
use crate::world::LenderWorld;
#[cfg(verus_only)]
use lender_domain::application::expire::Expire;
#[cfg(verus_only)]
use lender_domain::application::record_kyc::RecordKyc;
#[cfg(verus_only)]
use lender_domain::application::record_score::RecordScore;
#[cfg(verus_only)]
use lender_domain::context::External;
use lender_domain::context::{Actor, LenderPort, LenderWorking, Request};
use lender_domain::facts::{Bureau, Decision, Kyc};
use lender_domain::value_objects::{
    Adjustment, ApplicationId, LoanId, Paise, PanDigest, PersonId, StaffId,
};
use trustbelt_domain::application::{Delivery, deliver_next, give_up, send, send_answer};
#[cfg(verus_only)]
use trustbelt_domain::application::{
    Said, answered, delivered_from, handed, lemma_sent_from_same, sent,
};
#[cfg(verus_only)]
use trustbelt_domain::context::BoundedContext;
use trustbelt_domain::store::{CommandId, ReplyOf, Store, Tries, Unavailable};
#[cfg(verus_only)]
use trustbelt_domain::store::{ContextOf, Stored, lemma_moved_transitive, moved, same};
#[cfg(verus_only)]
use trustbelt_domain::work::{ActorOf, ExternalOf};
use vstd::prelude::*;

verus! {

/// What sending a command an actor sent under its number did to the store, as `send` promises it
/// for `CommandId::Sent` of that number: the command was sent (`sent`) from a store others may
/// have moved since the call, and from the store at the call itself where it has one writer,
/// which never answers `Conflict`.
pub open spec fn did_send<S: Store, C: Said<S::Working>>(
    before: &S,
    after: &S,
    id: u128,
    actor: ActorOf<S::Working>,
    said: &C,
    outcome: Result<ReplyOf<S>, Unavailable>,
) -> bool {
    &&& exists|at: S|
        #![trigger moved(before, &at)]
        moved(before, &at) && sent(&at, after, CommandId::Sent(id), actor, said, outcome)
    &&& before.alone() ==> sent(before, after, CommandId::Sent(id), actor, said, outcome) && outcome
        != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
}

/// What answering the request at a place did from a store, it did from any store with nothing
/// changed before it.
proof fn lemma_answered_from_same<S: Store, C: Said<S::Working>>(
    before: &S,
    at: &S,
    after: &S,
    place: u64,
    actor: ActorOf<S::Working>,
    said: &C,
    outcome: Result<ReplyOf<S>, Unavailable>,
)
    requires
        same(before, at),
        answered(at, after, place, actor, said, outcome),
    ensures
        answered(before, after, place, actor, said, outcome),
{
    if place < at.outbox().len() && !(exists|routed: ExternalOf<S::Working>| #[trigger]
        said.completes(routed) && !<ContextOf<S> as BoundedContext>::answers(
            at.outbox()[place as int],
            routed,
        )) {
        lemma_sent_from_same(before, at, after, CommandId::Answer(place), actor, said, outcome);
    }
}

/// The lender's application: the store, the world and the systems outside, and how many times a
/// command is carried out again after a conflict.
pub struct Lending<S, Wd, Kp, Cb, Ck, Nt, Py> {
    pub store: S,
    pub outside: LenderOutside<Wd, Kp, Cb, Ck, Nt, Py>,
    pub tries: Tries,
}

impl<
    R: LenderPort,
    S: Store<Working = LenderWorking<R>>,
    Wd: LenderWorld,
    Kp: KycProvider,
    Cb: CreditBureau,
    Ck: Clock,
    Nt: Notices,
    Py: Payments,
> Lending<S, Wd, Kp, Cb, Ck, Nt, Py> {
    /// The store's context is sound, and no unit of work is open: what the frame requires to send
    /// a command, and what every method here leaves.
    pub open spec fn ready(&self) -> bool {
        self.store.context().sound() && !self.store.busy()
    }

    /// The system registers a person (`Register`, sent by the system), with the digest of their
    /// PAN; whether someone holds the PAN already is a fact the unit of work reads. It reads
    /// nothing of the world.
    pub fn register(
        &mut self,
        id: u128,
        actor: Actor,
        person: PersonId,
        pan: PanDigest,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Registering|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.person == person && said.pan == pan && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Registering { person, pan };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// A borrower applies for a loan (`Apply`, sent by a borrower, for themself): how much they
    /// ask. It reads of the world the most the lender lends on one application, the day, and how
    /// long the KYC provider has to answer.
    pub fn apply(
        &mut self,
        id: u128,
        actor: Actor,
        application: ApplicationId,
        applicant: PersonId,
        asked: Paise,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Applying|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.application == application && said.applicant == applicant && said.asked
                    == asked && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Applying {
            application,
            applicant,
            asked,
            maximum: self.outside.world.maximum(),
            today: self.outside.world.today(),
            wait: self.outside.world.kyc_wait(),
        };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// An underwriter decides an application the score did not settle (`Decide`, sent by an
    /// underwriter, as themself). It reads of the world the day, and how long the applicant has
    /// to accept an offer.
    pub fn decide(
        &mut self,
        id: u128,
        actor: Actor,
        application: ApplicationId,
        by: StaffId,
        decision: Decision,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Deciding|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.application == application && said.by == by && said.decision == decision
                    && did_send(&old(self).store, &final(self).store, id, actor, &said, outcome),
    {
        let said = Deciding {
            application,
            by,
            decision,
            today: self.outside.world.today(),
            wait: self.outside.world.acceptance_wait(),
        };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// The applicant accepts the offer of an application (`AcceptOffer`, sent by a borrower, for
    /// themself). It reads of the world the day; whether they have a loan open, and whether the
    /// book has room for the loan's entry, are facts the unit of work reads.
    pub fn accept_offer(
        &mut self,
        id: u128,
        actor: Actor,
        application: ApplicationId,
        by: PersonId,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Accepting|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.application == application && said.by == by && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Accepting { application, by, today: self.outside.world.today() };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// The borrower repays some or all of a loan (`Repay`, sent by a borrower, for themself).
    /// Whether the book has room for the repayment's entry is a fact the unit of work reads. It
    /// reads nothing of the world.
    pub fn repay(
        &mut self,
        id: u128,
        actor: Actor,
        loan: LoanId,
        by: PersonId,
        amount: Paise,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Repaying|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.loan == loan && said.by == by && said.amount == amount && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Repaying { loan, by, amount };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// An accountant enters the owners' money by hand (`Adjust`, sent by an accountant, as
    /// themself): paid in or taken out, and how much. It reads nothing of the world.
    pub fn adjust(
        &mut self,
        id: u128,
        actor: Actor,
        by: StaffId,
        adjustment: Adjustment,
        amount: Paise,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Adjusting|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.by == by && said.adjustment == adjustment && said.amount == amount && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Adjusting { by, adjustment, amount };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }

    /// The KYC provider answers later, about the documents of the application whose request
    /// stands at `place` (`RecordKyc`, sent by the system, in answer to `AskKyc`). The
    /// application is the one the request names. It reads of the world the day, and how long the
    /// next party has to answer. A place that holds no request is refused (`NoRequest`), and so
    /// is one whose request is not `AskKyc` (`NotAnAnswer`), each changing nothing.
    pub fn kyc_answered(&mut self, place: u64, actor: Actor, answer: Kyc) -> (outcome: Result<
        ReplyOf<S>,
        Unavailable,
    >)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: RecordingKyc, at: S|
                #![trigger answered(&at, &final(self).store, place, actor, &said, outcome)]
                {
                    &&& said.answer == answer
                    &&& moved(&old(self).store, &at)
                    &&& answered(
                        &at,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    )
                    // The application is the one the request at the place names.
                    &&& place < at.outbox().len() && at.outbox()[place as int] is AskKyc
                        ==> said.application == at.outbox()[place as int]->AskKyc_0
                    &&& old(self).store.alone() ==> answered(
                        &old(self).store,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    ) && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
                },
    {
        let ghost called = self.store;
        let (held, key) = match self.store.request(place) {
            None => (false, None),
            Some(request) => match *request {
                Request::AskKyc(application) => (true, Some(application)),
                Request::AskBureau(..)
                | Request::AskUnderwriter(..)
                | Request::WakeOn(..)
                | Request::TellApplicant(..)
                | Request::PayOut(..)
                | Request::TellBorrower(..) => (true, None),
            },
        };
        let ghost read = self.store;
        let today = self.outside.world.today();
        let wait = self.outside.world.wait_after_kyc();
        match key {
            Some(application) => {
                let said = RecordingKyc { application, answer, today, wait };
                let outcome = send_answer(&mut self.store, place, &actor, &said, self.tries);
                proof {
                    let at = choose|at: S|
                        #![trigger moved(&read, &at)]
                        moved(&read, &at) && answered(
                            &at,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    lemma_moved_transitive(&called, &read, &at);
                    assert(at.outbox()[place as int] == read.outbox()[place as int]);
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
            None => {
                let outcome = if held {
                    Err(Unavailable::NotAnAnswer)
                } else {
                    Err(Unavailable::NoRequest)
                };
                proof {
                    let said = RecordingKyc { application: arbitrary(), answer, today, wait };
                    let routed = External::RecordKyc(
                        said.application,
                        RecordKyc { answer, today, wait },
                    );
                    assert(<RecordingKyc as Said<LenderWorking<R>>>::completes(&said, routed));
                    assert(answered(&read, &self.store, place, actor, &said, outcome));
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
        }
    }

    /// The credit bureau answers later, about the applicant of the application whose request
    /// stands at `place` (`RecordScore`, sent by the system, in answer to `AskBureau`). The
    /// application is the one the request names. It reads of the world the two thresholds of the
    /// score, the day, and how long the next party has to answer. A place that holds no request is
    /// refused (`NoRequest`), and so is one whose request is not `AskBureau` (`NotAnAnswer`), each
    /// changing nothing.
    pub fn bureau_answered(&mut self, place: u64, actor: Actor, answer: Bureau) -> (outcome: Result<
        ReplyOf<S>,
        Unavailable,
    >)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: RecordingScore, at: S|
                #![trigger answered(&at, &final(self).store, place, actor, &said, outcome)]
                {
                    &&& said.answer == answer
                    &&& moved(&old(self).store, &at)
                    &&& answered(
                        &at,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    )
                    // The application is the one the request at the place names.
                    &&& place < at.outbox().len() && at.outbox()[place as int] is AskBureau
                        ==> said.application == at.outbox()[place as int]->AskBureau_0
                    &&& old(self).store.alone() ==> answered(
                        &old(self).store,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    ) && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
                },
    {
        let ghost called = self.store;
        let (held, key) = match self.store.request(place) {
            None => (false, None),
            Some(request) => match *request {
                Request::AskBureau(application) => (true, Some(application)),
                Request::AskKyc(..)
                | Request::AskUnderwriter(..)
                | Request::WakeOn(..)
                | Request::TellApplicant(..)
                | Request::PayOut(..)
                | Request::TellBorrower(..) => (true, None),
            },
        };
        let ghost read = self.store;
        let offer_from = self.outside.world.offer_from();
        let refer_from = self.outside.world.refer_from();
        let today = self.outside.world.today();
        let wait = self.outside.world.wait_after_score();
        match key {
            Some(application) => {
                let said = RecordingScore {
                    application,
                    answer,
                    offer_from,
                    refer_from,
                    today,
                    wait,
                };
                let outcome = send_answer(&mut self.store, place, &actor, &said, self.tries);
                proof {
                    let at = choose|at: S|
                        #![trigger moved(&read, &at)]
                        moved(&read, &at) && answered(
                            &at,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    lemma_moved_transitive(&called, &read, &at);
                    assert(at.outbox()[place as int] == read.outbox()[place as int]);
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
            None => {
                let outcome = if held {
                    Err(Unavailable::NotAnAnswer)
                } else {
                    Err(Unavailable::NoRequest)
                };
                proof {
                    let said = RecordingScore {
                        application: arbitrary(),
                        answer,
                        offer_from,
                        refer_from,
                        today,
                        wait,
                    };
                    let routed = External::RecordScore(
                        said.application,
                        RecordScore { answer, offer_from, refer_from, today, wait },
                    );
                    assert(<RecordingScore as Said<LenderWorking<R>>>::completes(&said, routed));
                    assert(answered(&read, &self.store, place, actor, &said, outcome));
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
        }
    }

    /// The clock wakes the application whose request stands at `place` on its day (`Expire`,
    /// sent by the system, in answer to `WakeOn`). The application is the one the request names.
    /// It reads of the world the day: an application woken before its due day changes nothing. A
    /// place that holds no request is refused (`NoRequest`), and so is one whose request is not
    /// `WakeOn` (`NotAnAnswer`), each changing nothing.
    pub fn woken(&mut self, place: u64, actor: Actor) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Expiring, at: S|
                #![trigger answered(&at, &final(self).store, place, actor, &said, outcome)]
                {
                    &&& moved(&old(self).store, &at)
                    &&& answered(
                        &at,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    )
                    // The application is the one the request at the place names.
                    &&& place < at.outbox().len() && at.outbox()[place as int] is WakeOn
                        ==> said.application == at.outbox()[place as int]->WakeOn_0
                    &&& old(self).store.alone() ==> answered(
                        &old(self).store,
                        &final(self).store,
                        place,
                        actor,
                        &said,
                        outcome,
                    ) && outcome != Err::<ReplyOf<S>, Unavailable>(Unavailable::Conflict)
                },
    {
        let ghost called = self.store;
        let (held, key) = match self.store.request(place) {
            None => (false, None),
            Some(request) => match *request {
                Request::WakeOn(application, ..) => (true, Some(application)),
                Request::AskKyc(..)
                | Request::AskBureau(..)
                | Request::AskUnderwriter(..)
                | Request::TellApplicant(..)
                | Request::PayOut(..)
                | Request::TellBorrower(..) => (true, None),
            },
        };
        let ghost read = self.store;
        let today = self.outside.world.today();
        match key {
            Some(application) => {
                let said = Expiring { application, today };
                let outcome = send_answer(&mut self.store, place, &actor, &said, self.tries);
                proof {
                    let at = choose|at: S|
                        #![trigger moved(&read, &at)]
                        moved(&read, &at) && answered(
                            &at,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    lemma_moved_transitive(&called, &read, &at);
                    assert(at.outbox()[place as int] == read.outbox()[place as int]);
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
            None => {
                let outcome = if held {
                    Err(Unavailable::NotAnAnswer)
                } else {
                    Err(Unavailable::NoRequest)
                };
                proof {
                    let said = Expiring { application: arbitrary(), today };
                    let routed = External::Expire(said.application, Expire { today });
                    assert(<Expiring as Said<LenderWorking<R>>>::completes(&said, routed));
                    assert(answered(&read, &self.store, place, actor, &said, outcome));
                    if called.alone() {
                        lemma_answered_from_same(
                            &called,
                            &read,
                            &self.store,
                            place,
                            actor,
                            &said,
                            outcome,
                        );
                    }
                }
                outcome
            },
        }
    }

    /// One step of delivering the outbox: the next request not yet delivered is marked delivered
    /// if its answer was carried out already, and is otherwise handed to the outside, and what it
    /// did is carried out (`deliver_next`). When and how often it is called is the adapter's
    /// business: a loop, a timer, or a worker that waits for new requests.
    pub fn deliver(&mut self) -> (delivery: Delivery<ReplyOf<S>>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            handed::<S, LenderOutside<Wd, Kp, Cb, Ck, Nt, Py>>(
                &old(self).store,
                &final(self).store,
                delivery,
            ),
    {
        deliver_next(&mut self.store, &mut self.outside, self.tries)
    }

    /// Gives the request at `place` up: it is marked delivered though nothing answered it, for an
    /// adapter that decided it will never pass, a request no system will take among them
    /// (`give_up`).
    pub fn give_up(&mut self, place: u64)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            delivered_from(&old(self).store, &final(self).store, place),
    {
        give_up(&mut self.store, place)
    }
}

impl<
    R: LenderPort,
    S: Store<Working = LenderWorking<R>> + FreshReads<R>,
    Wd: LenderWorld,
    Kp: KycProvider,
    Cb: CreditBureau,
    Ck: Clock,
    Nt: Notices,
    Py: Payments,
> Lending<S, Wd, Kp, Cb, Ck, Nt, Py> {
    /// What a person acting as `actor` is shown of the application `id`, read from the store
    /// itself, whose reads are fresh (`FreshReads`): what it shows is the store's latest, and the
    /// store is left as it was, so a command may be sent next.
    pub fn application_of(&mut self, actor: Actor, id: ApplicationId) -> (seen: Option<
        ApplicationView,
    >)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            seen == application_of(old(self).store.context(), actor, id),
            same(&old(self).store, &final(self).store),
    {
        let ghost before = self.store;
        proof {
            before.shows_the_store();
        }
        let seen = self.store.application_of(actor, id);
        proof {
            before.read_keeps_the_store(&self.store);
        }
        seen
    }
}

} // verus!
