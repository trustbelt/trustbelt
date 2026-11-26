//! The scenarios of the lender, proved on concrete values.
//!
//! Each scenario is a bounded context, a command sent by an actor, and what carrying it out gives:
//! the bounded context after, what happened, what was sent out, what was put off and the reply; or
//! the error that rejects it, or that its fact is untrue, or that its actor may not send it.
//! What a store does with that is plain Rust around the domain, which the conformance run compares
//! with the reference: a rejected command changes no aggregate, a command whose actor has no permit
//! or whose fact is untrue is turned away and writes nothing, and a command sent twice is carried
//! out once.

// What the scenarios name exists only in specifications and proofs.
#[cfg(verus_only)]
use crate::application::accept_offer::{AcceptOffer, AcceptOfferError, AcceptOfferEvent};
#[cfg(verus_only)]
use crate::application::aggregate::{
    AcceptedApplication, Application, ApplicationEvent, AwaitingDecisionApplication,
    AwaitingKycApplication, DeclinedApplication, ExpiredApplication, OfferedApplication,
    ScoringApplication,
};
#[cfg(verus_only)]
use crate::application::apply::{Apply, ApplyEvent};
#[cfg(verus_only)]
use crate::application::decide::{Decide, DecideEvent};
#[cfg(verus_only)]
use crate::application::expire::{Expire, ExpireEvent};
#[cfg(verus_only)]
use crate::application::record_kyc::{RecordKyc, RecordKycEvent};
#[cfg(verus_only)]
use crate::application::record_score::{RecordScore, RecordScoreEvent};
#[cfg(verus_only)]
use crate::context::{
    Actor, Awaited, DomainEvent, External, Lender, Rejection, Request, group_context,
};
#[cfg(verus_only)]
use crate::facts::{BookRoom, Bureau, Decision, Kyc, OpenLoans, PanUse};
#[cfg(verus_only)]
use crate::ledger::{Adjust, AdjustError, AdjustEvent, Book, BookEvent, PostEvent};
#[cfg(verus_only)]
use crate::loan::aggregate::{ClosedLoan, Loan, LoanEvent, OutstandingLoan};
#[cfg(verus_only)]
use crate::loan::open::OpenLoanEvent;
#[cfg(verus_only)]
use crate::loan::repay::{Repay, RepayError, RepayEvent};
#[cfg(verus_only)]
use crate::person::{
    Person, PersonEvent, Register, RegisterError, RegisterEvent, RegisteredPerson,
};
#[cfg(verus_only)]
use crate::value_objects::{
    Account, Adjustment, ApplicationId, Attempts, Day, Days, DigestHalf, LoanId, Notice, Paise,
    PanDigest, PersonId, Score, StaffId, Terms, Total, Turnover,
};
use trustbelt_macros::scenario;

// The road to a loan: register, apply, pass KYC, get a score, accept.

scenario! {
    /// The system registers the person, whose PAN is free.
    registering_records_the_person {
        let pan = PanDigest { high: DigestHalf(11), low: DigestHalf(22) };
        given:   initial,
        when:    System sends Register(PersonId(1)) { pan, taken: PanUse::Free },
        then:    Lender { people: { PersonId(1) => Person::Registered { pan } } },
        events:  [Person(PersonId(1)): Register::Registered { pan }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// The person applies: the application waits for the KYC provider until day 107.
    applying_asks_the_kyc_provider {
        let asked = Paise(5000000);
        given:   after registering_records_the_person,
        when:    Borrower(PersonId(1)) sends Apply(ApplicationId(10)) {
            applicant: PersonId(1), asked, maximum: Paise(50000000), today: Day(100), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(10) => Application::AwaitingKyc { applicant: PersonId(1), asked, attempts: Attempts(3), due: Day(107) },
            },
        },
        events:  [Application(ApplicationId(10)): Apply::Applied { applicant: PersonId(1), asked, due: Day(107) }],
        outside: [
            TellApplicant(ApplicationId(10), Notice::ApplicationReceived),
            AskKyc(ApplicationId(10)),
            WakeOn(ApplicationId(10), Day(107)),
        ],
        reply:   Waiting(AwaitingKyc(ApplicationId(10), Day(107))),
    }
}

scenario! {
    /// The documents are verified: the bureau is asked, and must answer by day 103.
    verified_documents_ask_the_bureau {
        given:   after applying_asks_the_kyc_provider,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) },
        then:    Lender {
            applications: { ApplicationId(10) => Application::Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) } },
        },
        events:  [Application(ApplicationId(10)): RecordKyc::Verified { due: Day(103) }],
        outside: [AskBureau(ApplicationId(10)), WakeOn(ApplicationId(10), Day(103))],
        reply:   Waiting(Scoring(ApplicationId(10), Day(103))),
    }
}

scenario! {
    /// A good score makes an offer of what was asked, open until day 109.
    a_good_score_makes_an_offer {
        let asked = Paise(5000000);
        given:   after verified_documents_ask_the_bureau,
        when:    System sends RecordScore(ApplicationId(10)) {
            answer: Bureau::Scored { score: Score(800) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(10) => Application::Offered {
                    applicant: PersonId(1), asked, terms: Terms { principal: asked }, due: Day(109),
                },
            },
        },
        events:  [Application(ApplicationId(10)): RecordScore::OfferedForGoodScore { due: Day(109) }],
        outside: [TellApplicant(ApplicationId(10), Notice::OfferMade), WakeOn(ApplicationId(10), Day(109))],
        reply:   Waiting(Offered(ApplicationId(10), Day(109))),
    }
}

scenario! {
    /// Accepting the offer opens the loan and posts it in the same unit of work, and asks for the
    /// pay-out and then the borrower's notice, in that order. Nothing more is awaited.
    accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work {
        let loan  = LoanId { application: ApplicationId(10) };
        let terms = Terms { principal: Paise(5000000) };
        given:   after a_good_score_makes_an_offer,
        when:    Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(10)) {
            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,
        },
        then:    Lender {
            applications: { ApplicationId(10) => Application::Accepted { applicant: PersonId(1), terms } },
            loans: { loan => Loan::Outstanding { borrower: PersonId(1), principal: Paise(5000000), outstanding: Paise(5000000) } },
            opened: [loan],
            book: Book {
                cash: Turnover { debit: Total(0), credit: Total(5000000) },
                receivable: Turnover { debit: Total(5000000), credit: Total(0) },
                ..before
            },
        },
        events:  [
            Application(ApplicationId(10)): AcceptOffer::Accepted { borrower: PersonId(1), terms },
            Loan(loan): OpenLoan::Opened { borrower: PersonId(1), principal: Paise(5000000) },
            Book: Post::Posted { debit: Account::LoansReceivable, credit: Account::Cash, amount: Paise(5000000) },
        ],
        outside: [PayOut(loan, Paise(5000000)), TellBorrower(loan, Notice::LoanOpened)],
        reply:   Done,
    }
}

scenario! {
    /// An underwriter approves a referred application: what was asked is offered, open until day
    /// 111.
    an_underwriter_approves_a_referred_application {
        let asked = Paise(5000000);
        given:   after a_middling_score_asks_an_underwriter,
        when:    Underwriter(StaffId(7)) sends Decide(ApplicationId(10)) {
            by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(10) => Application::Offered {
                    applicant: PersonId(1), asked, terms: Terms { principal: asked }, due: Day(111),
                },
            },
        },
        events:  [Application(ApplicationId(10)): Decide::Approved { by: StaffId(7), due: Day(111) }],
        outside: [TellApplicant(ApplicationId(10), Notice::OfferMade), WakeOn(ApplicationId(10), Day(111))],
        reply:   Waiting(Offered(ApplicationId(10), Day(111))),
    }
}

scenario! {
    /// The KYC provider did not answer before day 107: the clock's wake-up on that day, the due
    /// day, ends the application, which keeps who applied and what they asked, and the applicant
    /// is told.
    an_application_the_kyc_provider_did_not_answer_expires {
        given:   after applying_asks_the_kyc_provider,
        when:    System sends Expire(ApplicationId(10)) { today: Day(107) },
        then:    Lender { applications: { ApplicationId(10) => Application::Expired { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): Expire::Expired],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationExpired)],
        reply:   Done,
    }
}

// Repaying the loan.

scenario! {
    /// A repayment of twenty thousand rupees is posted to the book in the same command; thirty
    /// thousand rupees remain owed.
    a_repayment_posts_to_the_book_in_the_same_command {
        let loan = LoanId { application: ApplicationId(10) };
        given:   after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work,
        when:    Borrower(PersonId(1)) sends Repay(loan) { by: PersonId(1), amount: Paise(2000000), room: BookRoom::HasRoom },
        then:    Lender {
            loans: { loan => Loan::Outstanding { outstanding: Paise(3000000), ..before } },
            book: Book {
                cash: Turnover { debit: Total(2000000), credit: Total(5000000) },
                receivable: Turnover { debit: Total(5000000), credit: Total(2000000) },
                ..before
            },
        },
        events:  [
            Loan(loan): Repay::RepaidInPart { amount: Paise(2000000) },
            Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(2000000) },
        ],
        outside: [TellBorrower(loan, Notice::RepaymentReceived)],
        reply:   Done,
    }
}

scenario! {
    /// Paying the thirty thousand rupees left closes the loan, which owes nothing, and the book
    /// shows nothing owed.
    paying_everything_closes_the_loan {
        let loan = LoanId { application: ApplicationId(10) };
        given:   after a_repayment_posts_to_the_book_in_the_same_command,
        when:    Borrower(PersonId(1)) sends Repay(loan) { by: PersonId(1), amount: Paise(3000000), room: BookRoom::HasRoom },
        then:    Lender {
            loans: { loan => Loan::Closed { borrower: PersonId(1), principal: Paise(5000000), owed: Paise(0) } },
            book: Book {
                cash: Turnover { debit: Total(5000000), credit: Total(5000000) },
                receivable: Turnover { debit: Total(5000000), credit: Total(5000000) },
                ..before
            },
        },
        events:  [
            Loan(loan): Repay::RepaidInFull { amount: Paise(3000000) },
            Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(3000000) },
        ],
        outside: [TellBorrower(loan, Notice::RepaymentReceived), TellBorrower(loan, Notice::LoanClosed)],
        reply:   Done,
    }
}

scenario! {
    /// A repayment of ten thousand rupees leaves forty thousand owed, and the book shows it repaid.
    a_repayment_in_part_leaves_the_rest_owed {
        let loan = LoanId { application: ApplicationId(10) };
        given:   after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work,
        when:    Borrower(PersonId(1)) sends Repay(loan) { by: PersonId(1), amount: Paise(1000000), room: BookRoom::HasRoom },
        then:    Lender {
            loans: { loan => Loan::Outstanding { outstanding: Paise(4000000), ..before } },
            book: Book {
                cash: Turnover { debit: Total(1000000), credit: Total(5000000) },
                receivable: Turnover { debit: Total(5000000), credit: Total(1000000) },
                ..before
            },
        },
        events:  [
            Loan(loan): Repay::RepaidInPart { amount: Paise(1000000) },
            Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(1000000) },
        ],
        outside: [TellBorrower(loan, Notice::RepaymentReceived)],
        reply:   Done,
    }
}

scenario! {
    /// Repaying forty thousand rupees when thirty thousand are owed is rejected, and the error
    /// carries what is owed.
    repaying_more_than_is_owed_is_rejected {
        given:    after a_repayment_posts_to_the_book_in_the_same_command,
        when:     Borrower(PersonId(1)) sends Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(4000000), room: BookRoom::HasRoom },
        rejected: Repay::MoreThanOwed { owed: Paise(3000000) },
    }
}

// A second application while the loan of the first is open.

scenario! {
    /// The person applies again while the loan is open.
    applying_again_with_an_open_loan {
        let asked = Paise(5000000);
        given:   after accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work,
        when:    Borrower(PersonId(1)) sends Apply(ApplicationId(20)) {
            applicant: PersonId(1), asked, maximum: Paise(50000000), today: Day(100), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(20) => Application::AwaitingKyc { applicant: PersonId(1), asked, attempts: Attempts(3), due: Day(107) },
            },
        },
        events:  [Application(ApplicationId(20)): Apply::Applied { applicant: PersonId(1), asked, due: Day(107) }],
        outside: [
            TellApplicant(ApplicationId(20), Notice::ApplicationReceived),
            AskKyc(ApplicationId(20)),
            WakeOn(ApplicationId(20), Day(107)),
        ],
        reply:   Waiting(AwaitingKyc(ApplicationId(20), Day(107))),
    }
}

scenario! {
    /// The second application passes KYC.
    the_second_application_passes_kyc {
        given:   after applying_again_with_an_open_loan,
        when:    System sends RecordKyc(ApplicationId(20)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) },
        then:    Lender {
            applications: { ApplicationId(20) => Application::Scoring { applicant: PersonId(1), asked: Paise(5000000), due: Day(103) } },
        },
        events:  [Application(ApplicationId(20)): RecordKyc::Verified { due: Day(103) }],
        outside: [AskBureau(ApplicationId(20)), WakeOn(ApplicationId(20), Day(103))],
        reply:   Waiting(Scoring(ApplicationId(20), Day(103))),
    }
}

scenario! {
    /// The second application is offered, while the loan of the first is open.
    the_second_application_is_offered {
        let asked = Paise(5000000);
        given:   after the_second_application_passes_kyc,
        when:    System sends RecordScore(ApplicationId(20)) {
            answer: Bureau::Scored { score: Score(800) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(20) => Application::Offered {
                    applicant: PersonId(1), asked, terms: Terms { principal: asked }, due: Day(109),
                },
            },
        },
        events:  [Application(ApplicationId(20)): RecordScore::OfferedForGoodScore { due: Day(109) }],
        outside: [TellApplicant(ApplicationId(20), Notice::OfferMade), WakeOn(ApplicationId(20), Day(109))],
        reply:   Waiting(Offered(ApplicationId(20), Day(109))),
    }
}

scenario! {
    /// Accepting the second offer, telling truly that the person has an open loan, is rejected:
    /// the offer rejects a person with an open loan.
    accepting_an_offer_while_the_applicant_has_an_open_loan_is_rejected {
        given:    after the_second_application_is_offered,
        when:     Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {
            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasOne, room: BookRoom::HasRoom,
        },
        rejected: AcceptOffer::HasOpenLoan,
    }
}

scenario! {
    /// Accepting the second offer with the untrue fact that the person has no open loan is turned
    /// away before any step.
    accepting_an_offer_with_the_untrue_fact_of_no_open_loan_is_turned_away {
        given: after the_second_application_is_offered,
        when:  Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {
            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,
        },
        untrue,
    }
}

// The other ways of an application, each a scenario of its own, so that what the policy of each
// of their events issues is stated (the rule `reached`).

scenario! {
    /// A poor score declines the application, and the applicant is told.
    a_poor_score_declines_the_application {
        given:   after verified_documents_ask_the_bureau,
        when:    System sends RecordScore(ApplicationId(10)) {
            answer: Bureau::Scored { score: Score(500) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7),
        },
        then:    Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): RecordScore::DeclinedForPoorScore],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)],
        reply:   Done,
    }
}

scenario! {
    /// A middling score sends the application to an underwriter, who has until day 109.
    a_middling_score_asks_an_underwriter {
        given:   after verified_documents_ask_the_bureau,
        when:    System sends RecordScore(ApplicationId(10)) {
            answer: Bureau::Scored { score: Score(700) }, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(10) => Application::AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(109) },
            },
        },
        events:  [Application(ApplicationId(10)): RecordScore::ReferredForMiddlingScore { due: Day(109) }],
        outside: [AskUnderwriter(ApplicationId(10)), WakeOn(ApplicationId(10), Day(109))],
        reply:   Waiting(AwaitingDecision(ApplicationId(10), Day(109))),
    }
}

scenario! {
    /// No record at the bureau sends the application to an underwriter, who has until day 109.
    no_record_at_the_bureau_asks_an_underwriter {
        given:   after verified_documents_ask_the_bureau,
        when:    System sends RecordScore(ApplicationId(10)) {
            answer: Bureau::NoRecord, offer_from: Score(750), refer_from: Score(650), today: Day(102), wait: Days(7),
        },
        then:    Lender {
            applications: {
                ApplicationId(10) => Application::AwaitingDecision { applicant: PersonId(1), asked: Paise(5000000), due: Day(109) },
            },
        },
        events:  [Application(ApplicationId(10)): RecordScore::ReferredForNoRecord { due: Day(109) }],
        outside: [AskUnderwriter(ApplicationId(10)), WakeOn(ApplicationId(10), Day(109))],
        reply:   Waiting(AwaitingDecision(ApplicationId(10), Day(109))),
    }
}

scenario! {
    /// Documents that do not match the applicant decline the application, and the applicant is
    /// told.
    documents_that_do_not_match_decline_the_application {
        given:   after applying_asks_the_kyc_provider,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Mismatch, today: Day(101), wait: Days(2) },
        then:    Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): RecordKyc::DeclinedForMismatch],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)],
        reply:   Done,
    }
}

scenario! {
    /// An underwriter declines a referred application, and the applicant is told.
    an_underwriter_declines_a_referred_application {
        given:   after a_middling_score_asks_an_underwriter,
        when:    Underwriter(StaffId(7)) sends Decide(ApplicationId(10)) {
            by: StaffId(7), decision: Decision::Decline, today: Day(104), wait: Days(7),
        },
        then:    Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): Decide::Declined { by: StaffId(7) }],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)],
        reply:   Done,
    }
}

scenario! {
    /// An offer still open on its due day expires when the clock wakes it that day, and the
    /// applicant is told.
    an_offer_on_its_due_day_expires {
        given:   after a_good_score_makes_an_offer,
        when:    System sends Expire(ApplicationId(10)) { today: Day(109) },
        then:    Lender { applications: { ApplicationId(10) => Application::Expired { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): Expire::Expired],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationExpired)],
        reply:   Done,
    }
}

// Unreadable documents.

scenario! {
    /// Unreadable documents, while attempts remain, ask for them again by day 103: the first time.
    unreadable_documents_ask_for_them_again {
        given:   after applying_asks_the_kyc_provider,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) },
        then:    Lender {
            applications: { ApplicationId(10) => Application::AwaitingKyc { attempts: Attempts(2), due: Day(103), ..before } },
        },
        events:  [Application(ApplicationId(10)): RecordKyc::AskedAgain { due: Day(103) }],
        outside: [
            TellApplicant(ApplicationId(10), Notice::SendKycAgain),
            AskKyc(ApplicationId(10)),
            WakeOn(ApplicationId(10), Day(103)),
        ],
        reply:   Waiting(AwaitingKyc(ApplicationId(10), Day(103))),
    }
}

scenario! {
    /// Unreadable documents ask for them again the second time, with one attempt left after.
    unreadable_documents_ask_for_them_again_a_second_time {
        given:   after unreadable_documents_ask_for_them_again,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) },
        then:    Lender { applications: { ApplicationId(10) => Application::AwaitingKyc { attempts: Attempts(1), ..before } } },
        events:  [Application(ApplicationId(10)): RecordKyc::AskedAgain { due: Day(103) }],
        outside: [
            TellApplicant(ApplicationId(10), Notice::SendKycAgain),
            AskKyc(ApplicationId(10)),
            WakeOn(ApplicationId(10), Day(103)),
        ],
        reply:   Waiting(AwaitingKyc(ApplicationId(10), Day(103))),
    }
}

scenario! {
    /// Unreadable documents on the last attempt decline the application, and the applicant is told;
    /// nobody is asked for the documents again.
    unreadable_documents_on_the_last_attempt_decline_the_application {
        given:   after unreadable_documents_ask_for_them_again_a_second_time,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Unreadable, today: Day(101), wait: Days(2) },
        then:    Lender { applications: { ApplicationId(10) => Application::Declined { applicant: PersonId(1), asked: Paise(5000000) } } },
        events:  [Application(ApplicationId(10)): RecordKyc::DeclinedOnLastAttempt],
        outside: [TellApplicant(ApplicationId(10), Notice::ApplicationDeclined)],
        reply:   Done,
    }
}

scenario! {
    /// A late answer changes nothing, and the application stays declined.
    a_late_answer_changes_nothing {
        given:   after unreadable_documents_on_the_last_attempt_decline_the_application,
        when:    System sends RecordKyc(ApplicationId(10)) { answer: Kyc::Verified, today: Day(101), wait: Days(2) },
        then:    nothing,
        events:  [],
        outside: [],
        reply:   Done,
    }
}

// The book by hand: an accountant's manual entry, which moves no money a loan owes.

scenario! {
    /// The owners pay capital in, and an accountant enters it by hand: cash and capital grow by the
    /// amount, loans receivable stays as it was, and nothing more is awaited.
    an_accountant_enters_capital_paid_in {
        given:   initial,
        when:    Accountant(StaffId(3)) sends Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) },
        then:    Lender {
            book: Book {
                cash: Turnover { debit: Total(10000000), credit: Total(0) },
                capital: Turnover { debit: Total(0), credit: Total(10000000) },
                ..before
            },
        },
        events:  [Book: Adjust::CapitalPaidIn { by: StaffId(3), amount: Paise(10000000) }],
        outside: [],
        reply:   Done,
    }
}

scenario! {
    /// A manual entry that would pass the largest total is rejected, and the book stays as it was.
    a_manual_entry_that_would_overflow_the_book_is_rejected {
        given:    supposing Lender {
            book: Book {
                cash: Turnover { debit: Total::MOST, credit: Total(0) },
                receivable: Turnover { debit: Total(0), credit: Total(0) },
                capital: Turnover { debit: Total(0), credit: Total::MOST },
            },
            rest: empty,
        },
        when:     Accountant(StaffId(3)) sends Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(1) },
        rejected: Adjust::TurnoverFull,
    }
}

// Who may act, and what is true.

scenario! {
    /// A borrower cannot enter anything in the book by hand: only an accountant may.
    a_borrower_cannot_adjust_the_book {
        when: Borrower(PersonId(1)) sends Adjust { by: StaffId(3), adjustment: Adjustment::CapitalWithdrawn, amount: Paise(10000000) },
        unauthorized,
    }
}

scenario! {
    /// An applicant cannot decide their own application: only an underwriter may send a decision.
    an_applicant_cannot_decide_their_own_application {
        when: Borrower(PersonId(1)) sends Decide(ApplicationId(10)) {
            by: StaffId(7), decision: Decision::Approve, today: Day(104), wait: Days(7),
        },
        unauthorized,
    }
}

scenario! {
    /// A borrower cannot accept an offer in another person's name: the permit holds the person
    /// the command names, not only the role.
    another_borrower_cannot_accept_in_the_applicants_name {
        when: Borrower(PersonId(2)) sends AcceptOffer(ApplicationId(10)) {
            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,
        },
        unauthorized,
    }
}

scenario! {
    /// Registering another person with the PAN already registered, as free, is untrue.
    registering_a_pan_already_registered_as_free_is_untrue {
        given: after registering_records_the_person,
        when:  System sends Register(PersonId(2)) { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) }, taken: PanUse::Free },
        untrue,
    }
}

scenario! {
    /// Registering another person with the PAN already registered, telling truly that it is taken,
    /// is rejected: a PAN belongs to one person.
    registering_a_pan_already_registered_as_taken_is_rejected {
        given:    after registering_records_the_person,
        when:     System sends Register(PersonId(2)) { pan: PanDigest { high: DigestHalf(11), low: DigestHalf(22) }, taken: PanUse::Taken },
        rejected: Register::PanTaken,
    }
}
