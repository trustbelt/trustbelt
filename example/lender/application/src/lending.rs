//! The lender's application: the store, the outside with the world in it, and a named method for
//! everything the world may ask of the lender.
//!
//! An adapter (a controller, a command line, a consumer of a queue) establishes who is acting and
//! calls a method here with what that actor said, under the number the actor chose for it. The
//! method reads the rest of the world, says the command, and sends it under `CommandId::Sent` of
//! that number, so no adapter can hand in an identifier kept for the outbox; the unit of work reads
//! the facts and the permit is checked. The method decides nothing: what happens is the domain's.

use crate::outside::LenderOutside;
use crate::reads::{ApplicationView, LenderReads};
use crate::said::{
    Accepting, Adjusting, Applying, Deciding, Expiring, RecordingKyc, RecordingScore, Registering,
    Repaying,
};
use crate::systems::{Clock, CreditBureau, KycProvider, Notices, Payments};
use crate::world::LenderWorld;
use lender_domain::context::{Actor, LenderPort, LenderWorking, Request};
use lender_domain::facts::{Bureau, Decision, Kyc};
use lender_domain::value_objects::{
    Adjustment, ApplicationId, LoanId, Paise, PanDigest, PersonId, StaffId,
};
use trustbelt_application::application::{
    Delivery, Said, deliver_at, deliver_next, give_up, send, send_answer,
};
use trustbelt_application::store::{
    CommandId, DecidedOf, Outcome, Outgoing, Place, Store, Tries, Unavailable,
};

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
> Lending<S, Wd, Kp, Cb, Ck, Nt, Py>
{
    /// Sends what an actor said under the number they chose.
    fn sent(
        &mut self,
        id: u128,
        actor: Actor,
        said: &impl Said<LenderWorking<R>>,
    ) -> Outcome<S::Working> {
        send(
            &mut self.store,
            CommandId::Sent(id),
            &actor,
            said,
            self.tries,
        )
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
    ) -> Outcome<S::Working> {
        self.sent(id, actor, &Registering { person, pan })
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
    ) -> Outcome<S::Working> {
        let world = &self.outside.world;
        let said = Applying {
            application,
            applicant,
            asked,
            maximum: world.maximum(),
            today: world.today(),
            wait: world.kyc_wait(),
        };
        self.sent(id, actor, &said)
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
    ) -> Outcome<S::Working> {
        let world = &self.outside.world;
        let said = Deciding {
            application,
            by,
            decision,
            today: world.today(),
            wait: world.acceptance_wait(),
        };
        self.sent(id, actor, &said)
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
    ) -> Outcome<S::Working> {
        let today = self.outside.world.today();
        self.sent(
            id,
            actor,
            &Accepting {
                application,
                by,
                today,
            },
        )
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
    ) -> Outcome<S::Working> {
        self.sent(id, actor, &Repaying { loan, by, amount })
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
    ) -> Outcome<S::Working> {
        self.sent(
            id,
            actor,
            &Adjusting {
                by,
                adjustment,
                amount,
            },
        )
    }

    /// The application the request at `place` names, where it is a request `wanted` gives one for;
    /// `Err` with why not otherwise: no request there (`NoRequest`), or another request
    /// (`NotAnAnswer`). The key of an answer is taken from its request, never from the system
    /// that answers.
    fn named(
        &mut self,
        place: Place,
        wanted: fn(Request) -> Option<ApplicationId>,
    ) -> Result<ApplicationId, Unavailable> {
        match self.store.entry(place) {
            Some(Outgoing::Request(request)) => wanted(request).ok_or(Unavailable::NotAnAnswer),
            Some(Outgoing::Later(..)) | None => Err(Unavailable::NoRequest),
        }
    }

    /// The KYC provider answers later, about the documents of the application whose request
    /// stands at `place` (`RecordKyc`, sent by the system, in answer to `AskKyc`). It reads of the
    /// world the day, and how long the next party has to answer.
    pub fn kyc_answered(&mut self, place: Place, actor: Actor, answer: Kyc) -> Outcome<S::Working> {
        let application = self.named(place, |request| match request {
            Request::AskKyc(application) => Some(application),
            Request::AskBureau(..)
            | Request::AskUnderwriter(..)
            | Request::WakeOn(..)
            | Request::TellApplicant(..)
            | Request::PayOut(..)
            | Request::TellBorrower(..) => None,
        })?;
        let world = &self.outside.world;
        let said = RecordingKyc {
            application,
            answer,
            today: world.today(),
            wait: world.wait_after_kyc(),
        };
        send_answer(&mut self.store, place, &actor, &said, self.tries)
    }

    /// The credit bureau answers later, about the applicant of the application whose request
    /// stands at `place` (`RecordScore`, sent by the system, in answer to `AskBureau`). It reads of
    /// the world the scores the lender offers and refers from, the day, and how long the next
    /// party has to answer.
    pub fn bureau_answered(
        &mut self,
        place: Place,
        actor: Actor,
        answer: Bureau,
    ) -> Outcome<S::Working> {
        let application = self.named(place, |request| match request {
            Request::AskBureau(application) => Some(application),
            Request::AskKyc(..)
            | Request::AskUnderwriter(..)
            | Request::WakeOn(..)
            | Request::TellApplicant(..)
            | Request::PayOut(..)
            | Request::TellBorrower(..) => None,
        })?;
        let world = &self.outside.world;
        let said = RecordingScore {
            application,
            answer,
            offer_from: world.offer_from(),
            refer_from: world.refer_from(),
            today: world.today(),
            wait: world.wait_after_score(),
        };
        send_answer(&mut self.store, place, &actor, &said, self.tries)
    }

    /// The clock wakes the application whose request stands at `place` (`Expire`, sent by the
    /// system, in answer to `WakeOn`). It reads of the world the day. A wake-up before the due day
    /// changes nothing, so it is told and not kept: a later wake-up at the same place acts.
    pub fn woken(&mut self, place: Place, actor: Actor) -> Outcome<S::Working> {
        let application = self.named(place, |request| match request {
            Request::WakeOn(application, _) => Some(application),
            Request::AskKyc(..)
            | Request::AskBureau(..)
            | Request::AskUnderwriter(..)
            | Request::TellApplicant(..)
            | Request::PayOut(..)
            | Request::TellBorrower(..) => None,
        })?;
        let today = self.outside.world.today();
        send_answer(
            &mut self.store,
            place,
            &actor,
            &Expiring { application, today },
            self.tries,
        )
    }

    /// One step of delivering the outbox: one entry not delivered, delivered (`deliver_next`).
    /// When and how often it is called is the adapter's business: a loop, a timer, or a worker
    /// that waits for new entries.
    pub fn deliver(&mut self) -> Delivery<DecidedOf<S::Working>> {
        deliver_next(&mut self.store, &mut self.outside, self.tries)
    }

    /// Delivers the entry at `place`, delivered before or not (`deliver_at`).
    pub fn deliver_at(&mut self, place: Place) -> Delivery<DecidedOf<S::Working>> {
        deliver_at(&mut self.store, &mut self.outside, place, self.tries)
    }

    /// Gives the request at `place` up: it is marked delivered though nothing answered it, for an
    /// adapter that decided it will never pass (`give_up`).
    pub fn give_up(&mut self, place: Place) {
        give_up(&mut self.store, place);
    }
}

impl<S: LenderReads, Wd, Kp, Cb, Ck, Nt, Py> Lending<S, Wd, Kp, Cb, Ck, Nt, Py> {
    /// What a person acting as `actor` is shown of the application `id`, read from the store.
    pub fn application_of(&mut self, actor: Actor, id: ApplicationId) -> Option<ApplicationView> {
        self.store.application_of(actor, id)
    }
}
