//! A loan from registering to a repayment, and what the process does on the way.

use crate::given::{
    ACCEPTING, APPLICATION, APPLYING, ASK_KYC, ASKED, KYC_DUE, PAN, PERSON, REGISTERING, REPAYING,
    SYSTEM, TELL_APPLICANT, UNDERWRITER, WAKE_ON, apply, borrower, borrowing, deliver_all, lender,
    offered, register, registered, today, waiting,
};
use lender_application::controller::{Answer, BureauSays, Message, Party, Shown, Told, Verdict};
use lender_application::said::Accepting;
use lender_application::systems::Answering;
use lender_domain::application::accept_offer::{AcceptOffer, AcceptOfferEvent};
use lender_domain::application::aggregate::{Application, ApplicationEvent, DeclinedApplication};
use lender_domain::application::apply::ApplyEvent;
use lender_domain::application::record_kyc::RecordKycEvent;
use lender_domain::application::record_score::RecordScoreEvent;
use lender_domain::context::{
    Actor, DomainEvent, External, LenderInMemory, LenderWorking, Rejection, Request,
};
use lender_domain::facts::{BookRoom, Bureau, Kyc, OpenLoans};
use lender_domain::ledger::{Book, BookEvent, PostEvent};
use lender_domain::loan::aggregate::{ClosedLoan, Loan, LoanEvent, OutstandingLoan};
use lender_domain::loan::open::OpenLoanEvent;
use lender_domain::loan::repay::RepayEvent;
use lender_domain::person::{PersonEvent, RegisterEvent};
use lender_domain::value_objects::{
    Account, ApplicationId, Day, DigestHalf, LoanId, Notice, Paise, PanDigest, PersonId, Score,
    Terms, Total, Turnover,
};
use trustbelt_application::application::Said;
use trustbelt_application::store::{CommandId, Opened, Store};
use trustbelt_application::store::{Decided, Place};

const ID: ApplicationId = ApplicationId(APPLICATION);

const LOAN: LoanId = LoanId { application: ID };

/// What a repayment repays: ten thousand rupees.
const REPAID: u64 = 1_000_000;

fn deliver(controller: &mut lender_application::controller::Controller) -> Answer {
    controller.handle(SYSTEM, Message::Deliver)
}

fn turnover(debit: u64, credit: u64) -> Turnover {
    Turnover {
        debit: Total(u128::from(debit)),
        credit: Total(u128::from(credit)),
    }
}

#[test]
fn a_loan_goes_from_registering_the_person_to_a_repayment_step_by_step() {
    let mut lender = lender();
    let pan = PanDigest {
        high: DigestHalf(PAN.0),
        low: DigestHalf(PAN.1),
    };

    // The system registers the person: nothing is asked of the outside.
    let registered = lender.handle(SYSTEM, register(REGISTERING, PERSON, PAN));
    assert_eq!(registered, Answer::Command(Told::Done));
    assert!(lender.requests().is_empty());

    // They apply on day 100, and are told the application waits for the KYC provider until 107.
    let applied = lender.handle(borrower(PERSON), apply(APPLYING, APPLICATION, PERSON));
    assert_eq!(applied, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    assert_eq!(
        lender.requests(),
        vec![
            Request::TellApplicant(ID, Notice::ApplicationReceived),
            Request::AskKyc(ID),
            Request::WakeOn(ID, Day(KYC_DUE)),
        ]
    );
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::InReview {
            by: Party::KycProvider,
            asked: ASKED,
            due: KYC_DUE,
        })
    );

    // The first step of delivery tells the applicant.
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    assert_eq!(
        lender.lending.outside.notices.to_applicants,
        vec![(TELL_APPLICANT, ID, Notice::ApplicationReceived)]
    );
    assert!(lender.delivered(TELL_APPLICANT));

    // The next asks the KYC provider, which answers at once on day 101: the answer is carried out
    // under the request's place, and the bureau is awaited until 103.
    today(&mut lender, 101);
    lender.lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    assert_eq!(
        deliver(&mut lender),
        Answer::AnsweredAtOnce {
            place: ASK_KYC,
            told: Told::Waiting {
                application: APPLICATION,
                on: Party::CreditBureau,
                until: 103,
            },
        }
    );
    assert_eq!(lender.lending.outside.kyc.asked, vec![(ASK_KYC, ID)]);
    assert!(lender.delivered(ASK_KYC));
    let answer = lender
        .store()
        .replies
        .get(&CommandId::Answer(Place(ASK_KYC)));
    assert_eq!(
        answer.map(|kept| (kept.actor, kept.decided)),
        Some((
            Actor::System,
            Decided::Happened {
                awaited: Some(lender_domain::context::Awaited::Scoring(ID, Day(103)))
            }
        ))
    );
    assert_eq!(
        lender.requests()[3..],
        [Request::AskBureau(ID), Request::WakeOn(ID, Day(103))]
    );
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::InReview {
            by: Party::CreditBureau,
            asked: ASKED,
            due: 103,
        })
    );

    // The next asks the clock to wake the application on day 107.
    assert_eq!(deliver(&mut lender), Answer::Taken { place: WAKE_ON });
    assert_eq!(
        lender.lending.outside.clock.asked,
        vec![(WAKE_ON, ID, Day(KYC_DUE))]
    );

    // The bureau takes its request, and answers later, on day 102: a good score makes an offer
    // open until 109.
    assert_eq!(deliver(&mut lender), Answer::Taken { place: 3 });
    assert_eq!(lender.lending.outside.bureau.asked, vec![(3, ID)]);
    today(&mut lender, 102);
    let scored = lender.handle(
        SYSTEM,
        Message::BureauAnswered {
            place: 3,
            answer: BureauSays::Scored { score: 800 },
        },
    );
    assert_eq!(scored, waiting(APPLICATION, Party::Applicant, 109));
    assert_eq!(
        lender.requests()[5..],
        [
            Request::TellApplicant(ID, Notice::OfferMade),
            Request::WakeOn(ID, Day(109)),
        ]
    );
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::Offered {
            principal: ASKED,
            due: 109,
        })
    );

    // The rest is handed over: two wake-ups and the applicant told of the offer.
    assert_eq!(
        deliver_all(&mut lender),
        vec![
            Answer::Taken { place: 4 },
            Answer::Taken { place: 5 },
            Answer::Taken { place: 6 },
        ]
    );
    assert_eq!(
        lender.lending.outside.clock.asked,
        vec![
            (WAKE_ON, ID, Day(KYC_DUE)),
            (4, ID, Day(103)),
            (6, ID, Day(109)),
        ]
    );
    assert_eq!(
        lender.lending.outside.notices.to_applicants[1..],
        [(5, ID, Notice::OfferMade)]
    );

    // The borrower accepts on day 105: the loan is opened and its entry posted in the same
    // command, and the payout and the borrower's notice are asked for.
    today(&mut lender, 105);
    let accepted = lender.handle(
        borrower(PERSON),
        Message::AcceptOffer {
            id: ACCEPTING,
            application: APPLICATION,
            by: PERSON,
        },
    );
    assert_eq!(accepted, Answer::Command(Told::Done));
    assert_eq!(
        lender.store().held.loans.get(&LOAN),
        Some(&Loan::Outstanding(OutstandingLoan {
            borrower: PersonId(PERSON),
            principal: Paise(ASKED),
            outstanding: Paise(ASKED),
        }))
    );
    assert_eq!(
        lender.store().held.book,
        Book {
            cash: turnover(0, ASKED),
            receivable: turnover(ASKED, 0),
            capital: turnover(0, 0),
        }
    );
    assert_eq!(
        lender.requests()[7..],
        [
            Request::PayOut(LOAN, Paise(ASKED)),
            Request::TellBorrower(LOAN, Notice::LoanOpened),
        ]
    );
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::Accepted { principal: ASKED })
    );

    // The payout is handed to the payments, and the borrower told.
    assert_eq!(deliver(&mut lender), Answer::Taken { place: 7 });
    assert_eq!(
        lender.lending.outside.payments.asked,
        vec![(7, LOAN, Paise(ASKED))]
    );
    assert_eq!(deliver(&mut lender), Answer::Taken { place: 8 });
    assert_eq!(
        lender.lending.outside.notices.to_borrowers,
        vec![(8, LOAN, Notice::LoanOpened)]
    );

    // A repayment: the loan owes the rest, the book is posted, and the borrower told.
    let repaid = lender.handle(
        borrower(PERSON),
        Message::Repay {
            id: REPAYING,
            loan: APPLICATION,
            by: PERSON,
            amount: REPAID,
        },
    );
    assert_eq!(repaid, Answer::Command(Told::Done));
    assert_eq!(
        lender.store().held.loans.get(&LOAN),
        Some(&Loan::Outstanding(OutstandingLoan {
            borrower: PersonId(PERSON),
            principal: Paise(ASKED),
            outstanding: Paise(ASKED - REPAID),
        }))
    );
    assert_eq!(
        lender.store().held.book,
        Book {
            cash: turnover(REPAID, ASKED),
            receivable: turnover(ASKED, REPAID),
            capital: turnover(0, 0),
        }
    );
    assert_eq!(deliver_all(&mut lender), vec![Answer::Taken { place: 9 }]);
    assert_eq!(
        lender.lending.outside.notices.to_borrowers[1..],
        [(9, LOAN, Notice::RepaymentReceived)]
    );

    // What happened, in order, each once; and a reply kept for each command and each answer.
    assert_eq!(
        lender.store().journal,
        vec![
            DomainEvent::Person(
                PersonId(PERSON),
                PersonEvent::Register(RegisterEvent::Registered { pan })
            ),
            DomainEvent::Application(
                ID,
                ApplicationEvent::Apply(ApplyEvent::Applied {
                    applicant: PersonId(PERSON),
                    asked: Paise(ASKED),
                    due: Day(KYC_DUE),
                })
            ),
            DomainEvent::Application(
                ID,
                ApplicationEvent::RecordKyc(RecordKycEvent::Verified { due: Day(103) })
            ),
            DomainEvent::Application(
                ID,
                ApplicationEvent::RecordScore(RecordScoreEvent::OfferedForGoodScore {
                    due: Day(109)
                })
            ),
            DomainEvent::Application(
                ID,
                ApplicationEvent::AcceptOffer(AcceptOfferEvent::Accepted {
                    borrower: PersonId(PERSON),
                    terms: Terms {
                        principal: Paise(ASKED)
                    },
                })
            ),
            DomainEvent::Loan(
                LOAN,
                LoanEvent::OpenLoan(OpenLoanEvent::Opened {
                    borrower: PersonId(PERSON),
                    principal: Paise(ASKED),
                })
            ),
            DomainEvent::Book(BookEvent::Post(PostEvent::Posted {
                debit: Account::LoansReceivable,
                credit: Account::Cash,
                amount: Paise(ASKED),
            })),
            DomainEvent::Loan(
                LOAN,
                LoanEvent::Repay(RepayEvent::RepaidInPart {
                    amount: Paise(REPAID)
                })
            ),
            DomainEvent::Book(BookEvent::Post(PostEvent::Posted {
                debit: Account::Cash,
                credit: Account::LoansReceivable,
                amount: Paise(REPAID),
            })),
        ]
    );
    assert_eq!(
        lender.store().replies.keys().copied().collect::<Vec<_>>(),
        vec![
            CommandId::Sent(REGISTERING),
            CommandId::Sent(APPLYING),
            CommandId::Sent(ACCEPTING),
            CommandId::Sent(REPAYING),
            CommandId::Answer(Place(ASK_KYC)),
            CommandId::Answer(Place(3)),
        ]
    );
    assert!((0..10).all(|place| lender.delivered(place)));
}

#[test]
fn repaying_all_that_is_owed_closes_the_loan_and_the_borrower_is_told_twice() {
    let mut lender = borrowing();
    let repaid = lender.handle(
        borrower(PERSON),
        Message::Repay {
            id: REPAYING,
            loan: APPLICATION,
            by: PERSON,
            amount: ASKED,
        },
    );
    assert_eq!(repaid, Answer::Command(Told::Done));
    assert_eq!(
        lender.store().held.loans.get(&LOAN),
        Some(&Loan::Closed(ClosedLoan {
            borrower: PersonId(PERSON),
            principal: Paise(ASKED),
            owed: Paise(0),
        }))
    );
    let sent = lender.requests().len();
    assert_eq!(
        lender.requests()[sent - 2..],
        [
            Request::TellBorrower(LOAN, Notice::RepaymentReceived),
            Request::TellBorrower(LOAN, Notice::LoanClosed),
        ]
    );
}

#[test]
fn repaying_more_than_is_owed_is_rejected_and_nothing_changes() {
    let mut lender = borrowing();
    let journal = lender.store().journal.len();
    let outbox = lender.requests().len();
    let book = lender.store().held.book;
    let repaid = lender.handle(
        borrower(PERSON),
        Message::Repay {
            id: REPAYING,
            loan: APPLICATION,
            by: PERSON,
            amount: ASKED + 1,
        },
    );
    assert_eq!(repaid, Answer::Command(Told::Rejected));
    // The rejection is kept under its identifier, and nothing else changed.
    assert_eq!(lender.store().journal.len(), journal);
    assert_eq!(lender.requests().len(), outbox);
    assert_eq!(lender.store().held.book, book);
    assert_eq!(
        lender
            .store()
            .replies
            .get(&CommandId::Sent(REPAYING))
            .map(|kept| kept.decided),
        Some(Decided::Rejected(lender_domain::context::Rejection::Repay(
            lender_domain::loan::repay::RepayError::MoreThanOwed { owed: Paise(ASKED) }
        )))
    );
    assert_eq!(
        lender.store().held.loans.get(&LOAN),
        Some(&Loan::Outstanding(OutstandingLoan {
            borrower: PersonId(PERSON),
            principal: Paise(ASKED),
            outstanding: Paise(ASKED),
        }))
    );
}

#[test]
fn a_borrower_with_an_open_loan_who_accepts_another_offer_is_rejected() {
    let mut lender = borrowing();
    offered(&mut lender, 5, 20);
    let journal = lender.store().journal.len();
    let outbox = lender.requests().len();
    let accepted = lender.handle(
        borrower(PERSON),
        Message::AcceptOffer {
            id: 6,
            application: 20,
            by: PERSON,
        },
    );
    assert_eq!(accepted, Answer::Command(Told::Rejected));
    // The application read the fact itself: the borrower has an open loan, and the domain
    // rejects them for it.
    let kept = lender.store().replies.get(&CommandId::Sent(6));
    assert!(
        matches!(
            kept.map(|kept| kept.routed),
            Some(External::AcceptOffer(
                ApplicationId(20),
                lender_domain::application::accept_offer::AcceptOffer {
                    open_loans: lender_domain::facts::OpenLoans::HasOne,
                    ..
                }
            ))
        ),
        "{kept:?}"
    );
    assert_eq!(lender.store().journal.len(), journal);
    assert_eq!(lender.requests().len(), outbox);
    assert_eq!(lender.store().held.loans.keys(), vec![LOAN]);
    assert!(matches!(
        lender.store().held.applications.get(&ApplicationId(20)),
        Some(Application::Offered(_))
    ));
}

/// A command with a fact is completed by reading it, on the unit of work the store opens: nothing
/// is listed and nothing tried. Said with nothing read, an acceptance holds `HasNone`; completed on
/// a store where the borrower has a loan open, it holds `HasOne`, and that is the command the
/// controller's acceptance carries out, keeps and has rejected.
#[test]
fn an_acceptance_is_completed_by_reading_its_facts_and_the_command_kept_says_the_loan_is_open() {
    let mut lender = borrowing();
    offered(&mut lender, 5, 20);
    let said = Accepting {
        application: ApplicationId(20),
        by: PersonId(PERSON),
        today: lender.lending.outside.world.today,
    };
    let unread = <Accepting as Said<LenderWorking<LenderInMemory>>>::unread(&said);
    assert!(
        matches!(
            unread,
            External::AcceptOffer(
                _,
                AcceptOffer {
                    open_loans: OpenLoans::HasNone,
                    ..
                }
            )
        ),
        "{unread:?}"
    );
    let Opened::Working(mut working) = lender.lending.store.open(CommandId::Sent(6)) else {
        panic!("no reply is kept under 6");
    };
    let read = said.complete(&mut working);
    lender.lending.store.abandon(working);
    let open = External::AcceptOffer(
        ApplicationId(20),
        AcceptOffer {
            by: PersonId(PERSON),
            today: said.today,
            open_loans: OpenLoans::HasOne,
            room: BookRoom::HasRoom,
        },
    );
    assert_eq!(read, open);
    let accepted = lender.handle(
        borrower(PERSON),
        Message::AcceptOffer {
            id: 6,
            application: 20,
            by: PERSON,
        },
    );
    assert_eq!(accepted, Answer::Command(Told::Rejected));
    assert_eq!(
        lender
            .store()
            .replies
            .get(&CommandId::Sent(6))
            .map(|kept| (kept.routed, kept.decided)),
        Some((
            open,
            Decided::Rejected(Rejection::AcceptOffer(
                lender_domain::application::accept_offer::AcceptOfferError::HasOpenLoan
            ))
        ))
    );
}

#[test]
fn a_middling_score_goes_to_an_underwriter_who_approves_it() {
    let mut lender = registered();
    lender.lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    lender.lending.outside.bureau.next = Answering::Answered(Bureau::Scored { score: Score(700) });
    let applied = lender.handle(borrower(PERSON), apply(APPLYING, APPLICATION, PERSON));
    assert_eq!(applied, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    let steps = deliver_all(&mut lender);
    // The bureau's answer at once sends the application to an underwriter until day 107, and
    // their queue takes the request at once.
    assert!(
        steps.contains(&Answer::AnsweredAtOnce {
            place: 3,
            told: Told::Waiting {
                application: APPLICATION,
                on: Party::Underwriter,
                until: 107,
            },
        }),
        "{steps:?}"
    );
    assert_eq!(lender.requests()[5], Request::AskUnderwriter(ID));
    assert!(lender.delivered(5));
    let decided = lender.handle(
        UNDERWRITER,
        Message::Decide {
            id: 5,
            application: APPLICATION,
            by: UNDERWRITER.number,
            verdict: Verdict::Approve,
        },
    );
    assert_eq!(decided, waiting(APPLICATION, Party::Applicant, 107));
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::Offered {
            principal: ASKED,
            due: 107,
        })
    );
}

#[test]
fn unreadable_documents_are_asked_for_at_a_new_place_until_the_last_attempt_declines() {
    let mut lender = registered();
    lender.lending.outside.kyc.next = Answering::Answered(Kyc::Unreadable);
    let applied = lender.handle(borrower(PERSON), apply(APPLYING, APPLICATION, PERSON));
    assert_eq!(applied, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    let steps = deliver_all(&mut lender);
    // Each unreadable answer asks again by day 102, at a new place; the third declines.
    assert_eq!(
        lender.lending.outside.kyc.asked,
        vec![(1, ID), (4, ID), (7, ID)]
    );
    assert!(
        steps.contains(&Answer::AnsweredAtOnce {
            place: 7,
            told: Told::Done,
        }),
        "{steps:?}"
    );
    assert_eq!(
        lender.store().held.applications.get(&ID),
        Some(&Application::Declined(DeclinedApplication {
            applicant: PersonId(PERSON),
            asked: Paise(ASKED),
        }))
    );
    assert_eq!(
        lender.lending.outside.notices.to_applicants.last(),
        Some(&(9, ID, Notice::ApplicationDeclined))
    );
}
