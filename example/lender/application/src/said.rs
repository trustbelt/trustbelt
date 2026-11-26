//! What each sender says of an external command of the lender, and what the application read of
//! the world when it was said.
//!
//! Each command has a struct here: its key, the fields its sender chose, and the fields read of the
//! world, but never a fact, which the unit of work reads. `says` compares the key and the sender's
//! fields alone, so a command sent again on another day is the same command and gets the reply it
//! got the first time; `completes` compares the fields read of the world too, whatever the facts
//! hold (`FieldsFromFacts::sent_alike`, where the command has a fact); `complete` reads the facts
//! on the unit of work (`ReadsFacts::read_facts`, which `bounded_context!` writes), and a command
//! with no fact is complete as it is said.
//!
//! | Command | The sender says | Read of the world | Facts, read |
//! |---|---|---|---|
//! | `Registering` | `pan` | | `taken` |
//! | `Applying` | `applicant`, `asked` | `maximum`, `today`, `wait` | |
//! | `RecordingKyc` | `answer` | `today`, `wait` | |
//! | `RecordingScore` | `answer` | `offer_from`, `refer_from`, `today`, `wait` | |
//! | `Deciding` | `by`, `decision` | `today`, `wait` | |
//! | `Accepting` | `by` | `today` | `open_loans`, `room` |
//! | `Expiring` | | `today` | |
//! | `Repaying` | `by`, `amount` | | `room` |
//! | `Adjusting` | `by`, `adjustment`, `amount` | | |
//!
//! `AnsweredAtOnce` is what the systems outside may answer at once, when a request is handed to
//! them: the KYC provider's answer or the bureau's.

use lender_domain::application::accept_offer::AcceptOffer;
use lender_domain::application::apply::Apply;
use lender_domain::application::decide::Decide;
use lender_domain::application::expire::Expire;
use lender_domain::application::record_kyc::RecordKyc;
use lender_domain::application::record_score::RecordScore;
#[cfg(verus_only)]
use lender_domain::context::Request;
use lender_domain::context::{External, Lender};
use lender_domain::facts::{BookRoom, Bureau, Decision, Kyc, OpenLoans, PanUse};
use lender_domain::ledger::Adjust;
use lender_domain::loan::repay::Repay;
use lender_domain::person::Register;
use lender_domain::value_objects::{
    Adjustment, ApplicationId, Day, Days, LoanId, Paise, PanDigest, PersonId, Score, StaffId,
};
use trustbelt_domain::application::Said;
#[cfg(verus_only)]
use trustbelt_domain::decider::FieldsFromFacts;
use trustbelt_domain::work::{ReadsFacts, Working};
use vstd::prelude::*;

verus! {

/// What the system says when it registers a person: who, and the digest of their PAN. Whether
/// the PAN is taken is a fact.
#[derive(Clone, Copy, Debug)]
pub struct Registering {
    pub person: PersonId,
    pub pan: PanDigest,
}

impl Registering {
    /// The command as it was said, with nothing read: whether the PAN is taken is as it comes
    /// (`Free`) until the unit of work reads it.
    pub open spec fn as_said(&self) -> Register {
        Register { pan: self.pan, taken: PanUse::Free }
    }

    /// `as_said`, as code.
    fn said(&self) -> (command: Register)
        ensures
            command == self.as_said(),
    {
        Register { pan: self.pan, taken: PanUse::Free }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<Register>> Said<W> for Registering {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::Register(person, command) && person == self.person && command.pan
            == self.pan
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed matches External::Register(person, command) && person == self.person
            && command.sent_alike(self.as_said())
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Register(person, command) => person == self.person && command.pan == self.pan,
            External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Register(self.person, self.said())
    }

    fn complete(&self, working: &mut W) -> (routed: External) {
        External::Register(self.person, working.read_facts(&self.person, self.said()))
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What a borrower says when they apply: the application, who applies and how much they ask;
/// with the most the lender lends, the day, and how long the KYC provider has, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct Applying {
    pub application: ApplicationId,
    pub applicant: PersonId,
    pub asked: Paise,
    pub maximum: Paise,
    pub today: Day,
    pub wait: Days,
}

impl<W: Working<Context = Lender>> Said<W> for Applying {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::Apply(application, command) && application == self.application
            && command.applicant == self.applicant && command.asked == self.asked
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::Apply(
            self.application,
            Apply {
                applicant: self.applicant,
                asked: self.asked,
                maximum: self.maximum,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Apply(application, command) => application == self.application
                && command.applicant == self.applicant && command.asked == self.asked,
            External::Register(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Apply(
            self.application,
            Apply {
                applicant: self.applicant,
                asked: self.asked,
                maximum: self.maximum,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <Applying as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What the KYC provider says of the documents of an application: its answer; with the day, and
/// how long the next party has, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct RecordingKyc {
    pub application: ApplicationId,
    pub answer: Kyc,
    pub today: Day,
    pub wait: Days,
}

impl<W: Working<Context = Lender>> Said<W> for RecordingKyc {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::RecordKyc(application, command) && application == self.application
            && command.answer == self.answer
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::RecordKyc(
            self.application,
            RecordKyc { answer: self.answer, today: self.today, wait: self.wait },
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::RecordKyc(application, command) => application == self.application
                && command.answer == self.answer,
            External::Register(..)
            | External::Apply(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::RecordKyc(
            self.application,
            RecordKyc { answer: self.answer, today: self.today, wait: self.wait },
        )
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <RecordingKyc as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What the credit bureau says of the applicant of an application: its answer; with the two
/// thresholds of the score, the day, and how long the next party has, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct RecordingScore {
    pub application: ApplicationId,
    pub answer: Bureau,
    pub offer_from: Score,
    pub refer_from: Score,
    pub today: Day,
    pub wait: Days,
}

impl<W: Working<Context = Lender>> Said<W> for RecordingScore {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::RecordScore(application, command) && application
            == self.application && command.answer == self.answer
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::RecordScore(
            self.application,
            RecordScore {
                answer: self.answer,
                offer_from: self.offer_from,
                refer_from: self.refer_from,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::RecordScore(application, command) => application == self.application
                && command.answer == self.answer,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::RecordScore(
            self.application,
            RecordScore {
                answer: self.answer,
                offer_from: self.offer_from,
                refer_from: self.refer_from,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <RecordingScore as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What an underwriter says of an application: who decides, and the decision; with the day, and
/// how long the applicant has to accept an offer, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct Deciding {
    pub application: ApplicationId,
    pub by: StaffId,
    pub decision: Decision,
    pub today: Day,
    pub wait: Days,
}

impl<W: Working<Context = Lender>> Said<W> for Deciding {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::Decide(application, command) && application == self.application
            && command.by == self.by && command.decision == self.decision
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::Decide(
            self.application,
            Decide { by: self.by, decision: self.decision, today: self.today, wait: self.wait },
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Decide(application, command) => application == self.application && command.by
                == self.by && command.decision == self.decision,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Decide(
            self.application,
            Decide { by: self.by, decision: self.decision, today: self.today, wait: self.wait },
        )
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <Deciding as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What a borrower says when they accept the offer of an application: who accepts; with the day,
/// read of the world. Whether they have a loan open, and whether the book has room for the loan's
/// entry, are facts.
#[derive(Clone, Copy, Debug)]
pub struct Accepting {
    pub application: ApplicationId,
    pub by: PersonId,
    pub today: Day,
}

impl Accepting {
    /// The command as it was said, with nothing read: whether the borrower has a loan open and
    /// whether the book has room are as they come (`HasNone`, `HasRoom`) until the unit of work
    /// reads them.
    pub open spec fn as_said(&self) -> AcceptOffer {
        AcceptOffer {
            by: self.by,
            today: self.today,
            open_loans: OpenLoans::HasNone,
            room: BookRoom::HasRoom,
        }
    }

    /// `as_said`, as code.
    fn said(&self) -> (command: AcceptOffer)
        ensures
            command == self.as_said(),
    {
        AcceptOffer {
            by: self.by,
            today: self.today,
            open_loans: OpenLoans::HasNone,
            room: BookRoom::HasRoom,
        }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<AcceptOffer>> Said<W> for Accepting {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::AcceptOffer(application, command) && application
            == self.application && command.by == self.by
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed matches External::AcceptOffer(application, command) && application
            == self.application && command.sent_alike(self.as_said())
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::AcceptOffer(application, command) => application == self.application
                && command.by == self.by,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::AcceptOffer(self.application, self.said())
    }

    fn complete(&self, working: &mut W) -> (routed: External) {
        External::AcceptOffer(self.application, working.read_facts(&self.application, self.said()))
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What the clock says when it wakes an application: nothing but which; with the day, read of the
/// world.
#[derive(Clone, Copy, Debug)]
pub struct Expiring {
    pub application: ApplicationId,
    pub today: Day,
}

impl<W: Working<Context = Lender>> Said<W> for Expiring {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::Expire(application, ..) && application == self.application
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::Expire(self.application, Expire { today: self.today })
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Expire(application, ..) => application == self.application,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Repay(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Expire(self.application, Expire { today: self.today })
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <Expiring as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What a borrower says when they repay a loan: who repays, and how much. Whether the book has
/// room for the repayment's entry is a fact.
#[derive(Clone, Copy, Debug)]
pub struct Repaying {
    pub loan: LoanId,
    pub by: PersonId,
    pub amount: Paise,
}

impl Repaying {
    /// The command as it was said, with nothing read: whether the book has room is as it comes
    /// (`HasRoom`) until the unit of work reads it.
    pub open spec fn as_said(&self) -> Repay {
        Repay { by: self.by, amount: self.amount, room: BookRoom::HasRoom }
    }

    /// `as_said`, as code.
    fn said(&self) -> (command: Repay)
        ensures
            command == self.as_said(),
    {
        Repay { by: self.by, amount: self.amount, room: BookRoom::HasRoom }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<Repay>> Said<W> for Repaying {
    open spec fn says(&self, routed: External) -> bool {
        routed matches External::Repay(loan, command) && loan == self.loan && command.by == self.by
            && command.amount == self.amount
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed matches External::Repay(loan, command) && loan == self.loan && command.sent_alike(
            self.as_said(),
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Repay(loan, command) => loan == self.loan && command.by == self.by
                && command.amount == self.amount,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Adjust(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Repay(self.loan, self.said())
    }

    fn complete(&self, working: &mut W) -> (routed: External) {
        External::Repay(self.loan, working.read_facts(&self.loan, self.said()))
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What an accountant says when they enter the owners' money by hand: who enters it, which way it
/// moves, and how much. The book has no key: it is an aggregate alone.
#[derive(Clone, Copy, Debug)]
pub struct Adjusting {
    pub by: StaffId,
    pub adjustment: Adjustment,
    pub amount: Paise,
}

impl<W: Working<Context = Lender>> Said<W> for Adjusting {
    open spec fn says(&self, routed: External) -> bool {
        routed == External::Adjust(
            Adjust { by: self.by, adjustment: self.adjustment, amount: self.amount },
        )
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::Adjust(
            Adjust { by: self.by, adjustment: self.adjustment, amount: self.amount },
        )
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match *routed {
            External::Adjust(command) => command.by == self.by && command.adjustment
                == self.adjustment && command.amount == self.amount,
            External::Register(..)
            | External::Apply(..)
            | External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::AcceptOffer(..)
            | External::Expire(..)
            | External::Repay(..) => false,
        }
    }

    fn unread(&self) -> (routed: External) {
        External::Adjust(Adjust { by: self.by, adjustment: self.adjustment, amount: self.amount })
    }

    fn complete(&self, _working: &mut W) -> (routed: External) {
        <Adjusting as Said<W>>::unread(self)
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

/// What a system outside answers at once, when a request is handed to it: the KYC provider's
/// answer about an application's documents, or the bureau's about its applicant.
#[derive(Clone, Copy, Debug)]
pub enum AnsweredAtOnce {
    Kyc(RecordingKyc),
    Score(RecordingScore),
}

impl<W: Working<Context = Lender>> Said<W> for AnsweredAtOnce {
    open spec fn says(&self, routed: External) -> bool {
        match *self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::says(&said, routed),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::says(&said, routed),
        }
    }

    open spec fn completes(&self, routed: External) -> bool {
        match *self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::completes(&said, routed),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::completes(&said, routed),
        }
    }

    proof fn completion_says(&self, routed: External) {
        match *self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::completion_says(&said, routed),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::completion_says(
                &said,
                routed,
            ),
        }
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::said_in(said, routed),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::said_in(said, routed),
        }
    }

    fn unread(&self) -> (routed: External) {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::unread(said),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::unread(said),
        }
    }

    fn complete(&self, working: &mut W) -> (routed: External) {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::complete(said, working),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::complete(said, working),
        }
    }

    proof fn completions_answer_alike(&self, first: External, second: External, request: Request) {
    }
}

} // verus!
