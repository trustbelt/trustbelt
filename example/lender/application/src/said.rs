//! What each sender says of an external command of the lender, and what the application read of
//! the world when it was said.
//!
//! Each command has a struct here: its key, the fields its sender chose, and the fields read of the
//! world, but never a fact, which the unit of work reads. `says` compares the key and the sender's
//! fields alone, so a command sent again on another day is the same command and gets the reply it
//! got the first time; `complete` reads the facts on the unit of work (`ReadsFacts::read_facts`,
//! which `bounded_context!` writes), and a command with no fact is complete as it is said.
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
use lender_domain::context::{External, Lender};
use lender_domain::facts::{BookRoom, Bureau, Decision, Kyc, OpenLoans, PanUse};
use lender_domain::ledger::Adjust;
use lender_domain::loan::repay::Repay;
use lender_domain::person::Register;
use lender_domain::value_objects::{
    Adjustment, ApplicationId, Day, Days, LoanId, Paise, PanDigest, PersonId, Score, StaffId,
};
use trustbelt_application::application::Said;
use trustbelt_domain::work::{ReadsFacts, Working};

/// What the system says when it registers a person: who, and the digest of their PAN. Whether
/// the PAN is taken is a fact.
#[derive(Clone, Copy, Debug)]
pub struct Registering {
    pub person: PersonId,
    pub pan: PanDigest,
}

impl Registering {
    /// The command as it was said: whether the PAN is taken is as it comes (`Free`) until the unit
    /// of work reads it.
    fn said(&self) -> Register {
        Register {
            pan: self.pan,
            taken: PanUse::Free,
        }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<Register>> Said<W> for Registering {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Register(person, command)
            if person == self.person && command.pan == self.pan)
    }

    fn unread(&self) -> External {
        External::Register(self.person, self.said())
    }

    fn complete(&self, working: &mut W) -> External {
        External::Register(self.person, working.read_facts(&self.person, self.said()))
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
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Apply(application, command)
            if application == self.application
                && command.applicant == self.applicant
                && command.asked == self.asked)
    }

    fn unread(&self) -> External {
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

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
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
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::RecordKyc(application, command)
            if application == self.application && command.answer == self.answer)
    }

    fn unread(&self) -> External {
        External::RecordKyc(
            self.application,
            RecordKyc {
                answer: self.answer,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
    }
}

/// What the credit bureau says of the applicant of an application: its answer; with the scores
/// the lender offers and refers from, the day, and how long the next party has, read of the world.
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
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::RecordScore(application, command)
            if application == self.application && command.answer == self.answer)
    }

    fn unread(&self) -> External {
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

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
    }
}

/// What an underwriter says when they decide an application: who decides, and what; with the day,
/// and how long the applicant has to accept an offer, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct Deciding {
    pub application: ApplicationId,
    pub by: StaffId,
    pub decision: Decision,
    pub today: Day,
    pub wait: Days,
}

impl<W: Working<Context = Lender>> Said<W> for Deciding {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Decide(application, command)
            if application == self.application
                && command.by == self.by
                && command.decision == self.decision)
    }

    fn unread(&self) -> External {
        External::Decide(
            self.application,
            Decide {
                by: self.by,
                decision: self.decision,
                today: self.today,
                wait: self.wait,
            },
        )
    }

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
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
    /// The command as it was said: whether the borrower has a loan open and whether the book has
    /// room are as they come (`HasNone`, `HasRoom`) until the unit of work reads them.
    fn said(&self) -> AcceptOffer {
        AcceptOffer {
            by: self.by,
            today: self.today,
            open_loans: OpenLoans::HasNone,
            room: BookRoom::HasRoom,
        }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<AcceptOffer>> Said<W> for Accepting {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::AcceptOffer(application, command)
            if application == self.application && command.by == self.by)
    }

    fn unread(&self) -> External {
        External::AcceptOffer(self.application, self.said())
    }

    fn complete(&self, working: &mut W) -> External {
        External::AcceptOffer(
            self.application,
            working.read_facts(&self.application, self.said()),
        )
    }
}

/// What the clock says when it wakes an application: nothing but which application, from its
/// request; with the day, read of the world.
#[derive(Clone, Copy, Debug)]
pub struct Expiring {
    pub application: ApplicationId,
    pub today: Day,
}

impl<W: Working<Context = Lender>> Said<W> for Expiring {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Expire(application, _) if application == self.application)
    }

    fn unread(&self) -> External {
        External::Expire(self.application, Expire { today: self.today })
    }

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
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
    /// The command as it was said: whether the book has room is as it comes (`HasRoom`) until the
    /// unit of work reads it.
    fn said(&self) -> Repay {
        Repay {
            by: self.by,
            amount: self.amount,
            room: BookRoom::HasRoom,
        }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<Repay>> Said<W> for Repaying {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Repay(loan, command)
            if loan == self.loan && command.by == self.by && command.amount == self.amount)
    }

    fn unread(&self) -> External {
        External::Repay(self.loan, self.said())
    }

    fn complete(&self, working: &mut W) -> External {
        External::Repay(self.loan, working.read_facts(&self.loan, self.said()))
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
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::Adjust(command)
            if command.by == self.by
                && command.adjustment == self.adjustment
                && command.amount == self.amount)
    }

    fn unread(&self) -> External {
        External::Adjust(Adjust {
            by: self.by,
            adjustment: self.adjustment,
            amount: self.amount,
        })
    }

    fn complete(&self, _working: &mut W) -> External {
        <Self as Said<W>>::unread(self)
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
    fn says(&self, routed: &External) -> bool {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::says(said, routed),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::says(said, routed),
        }
    }

    fn unread(&self) -> External {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::unread(said),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::unread(said),
        }
    }

    fn complete(&self, working: &mut W) -> External {
        match self {
            AnsweredAtOnce::Kyc(said) => <RecordingKyc as Said<W>>::complete(said, working),
            AnsweredAtOnce::Score(said) => <RecordingScore as Said<W>>::complete(said, working),
        }
    }
}
