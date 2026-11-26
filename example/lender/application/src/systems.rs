//! The systems outside the lender, and the clock: a trait for each, with a named method for each
//! request it carries out, and a reference in memory that a controller in memory and its tests
//! drive.
//!
//! | Request | Carried out by | What comes back |
//! |---|---|---|
//! | `AskKyc` | `KycProvider::check_documents` | the answer at once, or later, or not now |
//! | `AskBureau` | `CreditBureau::score` | the answer at once, or later, or not now |
//! | `AskUnderwriter` | nobody: the underwriters' queue | taken at once |
//! | `WakeOn` | `Clock::wake_on` | taken, or not now |
//! | `TellApplicant` | `Notices::tell_applicant` | taken, or not now |
//! | `PayOut` | `Payments::pay_out` | taken, or not now |
//! | `TellBorrower` | `Notices::tell_borrower` | taken, or not now |
//!
//! Each method takes the place of the request in the outbox. Delivery is at least once, so a
//! system may be asked again at the same place: the place names the request, and a system asked
//! twice at one place does it once. None of them has a condition: they are the world.

use lender_domain::facts::{Bureau, Kyc};
use lender_domain::value_objects::{ApplicationId, Day, LoanId, Notice, Paise};
use trustbelt_application::store::Place;

/// What a system that answers did with a request: answered at once, with what it said; took it,
/// and the answer comes later, sent in answer to the request's place; or could not take it now,
/// and is asked again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answering<Answer> {
    Answered(Answer),
    Taken,
    NotNow,
}

/// What a system that only takes a request did with it: took it, or could not take it now, and is
/// asked again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taking {
    Taken,
    NotNow,
}

/// The KYC provider, which checks an applicant's documents.
pub trait KycProvider {
    /// Checks the documents of the applicant of an application (`AskKyc`).
    fn check_documents(&mut self, place: Place, application: ApplicationId) -> Answering<Kyc>;
}

/// The credit bureau, which reports an applicant's score.
pub trait CreditBureau {
    /// Reports the score of the applicant of an application, or that it knows nothing of them
    /// (`AskBureau`).
    fn score(&mut self, place: Place, application: ApplicationId) -> Answering<Bureau>;
}

/// The clock, which wakes an application on a day. It answers nothing at once: on the day, the
/// application sends `Expire` in answer to the request's place (`Lending::woken`).
pub trait Clock {
    /// Wakes an application on this day (`WakeOn`).
    fn wake_on(&mut self, place: Place, application: ApplicationId, day: Day) -> Taking;
}

/// The notices the lender sends a person. A notice answers nothing: an applicant told of an offer
/// accepts it with a command of their own.
pub trait Notices {
    /// Tells the applicant of an application (`TellApplicant`).
    fn tell_applicant(
        &mut self,
        place: Place,
        application: ApplicationId,
        notice: Notice,
    ) -> Taking;

    /// Tells the borrower of a loan (`TellBorrower`).
    fn tell_borrower(&mut self, place: Place, loan: LoanId, notice: Notice) -> Taking;
}

/// The payments, which move money out of the lender's bank account.
pub trait Payments {
    /// Pays the principal of a loan out to the borrower's bank account (`PayOut`).
    fn pay_out(&mut self, place: Place, loan: LoanId, amount: Paise) -> Taking;
}

/// The KYC provider in memory: it records each application it was asked about, at its place, and
/// does what a test told it to do next, every time until told otherwise.
pub struct KycInMemory {
    pub asked: Vec<(u64, ApplicationId)>,
    pub next: Answering<Kyc>,
}

impl KycProvider for KycInMemory {
    fn check_documents(&mut self, place: Place, application: ApplicationId) -> Answering<Kyc> {
        self.asked.push((place.0, application));
        self.next
    }
}

/// The credit bureau in memory: it records each application it was asked about, at its place,
/// and does what a test told it to do next, every time until told otherwise.
pub struct BureauInMemory {
    pub asked: Vec<(u64, ApplicationId)>,
    pub next: Answering<Bureau>,
}

impl CreditBureau for BureauInMemory {
    fn score(&mut self, place: Place, application: ApplicationId) -> Answering<Bureau> {
        self.asked.push((place.0, application));
        self.next
    }
}

/// The clock in memory: it records each wake-up it was asked for, at its place, and does what a
/// test told it to do next. It wakes nothing by itself: a test sends `Lending::woken` for the
/// place when it says the day has come.
pub struct ClockInMemory {
    pub asked: Vec<(u64, ApplicationId, Day)>,
    pub next: Taking,
}

impl Clock for ClockInMemory {
    fn wake_on(&mut self, place: Place, application: ApplicationId, day: Day) -> Taking {
        self.asked.push((place.0, application, day));
        self.next
    }
}

/// The notices in memory: they record each notice to an applicant and to a borrower, at its
/// place, and do what a test told them to do next.
pub struct NoticesInMemory {
    pub to_applicants: Vec<(u64, ApplicationId, Notice)>,
    pub to_borrowers: Vec<(u64, LoanId, Notice)>,
    pub next: Taking,
}

impl Notices for NoticesInMemory {
    fn tell_applicant(
        &mut self,
        place: Place,
        application: ApplicationId,
        notice: Notice,
    ) -> Taking {
        self.to_applicants.push((place.0, application, notice));
        self.next
    }

    fn tell_borrower(&mut self, place: Place, loan: LoanId, notice: Notice) -> Taking {
        self.to_borrowers.push((place.0, loan, notice));
        self.next
    }
}

/// The payments in memory: they record each payment out, at its place, and do what a test told
/// them to do next.
pub struct PaymentsInMemory {
    pub asked: Vec<(u64, LoanId, Paise)>,
    pub next: Taking,
}

impl Payments for PaymentsInMemory {
    fn pay_out(&mut self, place: Place, loan: LoanId, amount: Paise) -> Taking {
        self.asked.push((place.0, loan, amount));
        self.next
    }
}
