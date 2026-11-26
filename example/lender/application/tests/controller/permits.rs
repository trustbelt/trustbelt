//! A sender without the permit.

use crate::given::{
    ACCOUNTANT, APPLICATION, APPLYING, ASK_KYC, OTHER, PERSON, SYSTEM, UNDERWRITER, applied, apply,
    borrower, everything, kept, registered,
};
use lender_application::controller::{Answer, Capital, KycSays, Message, Sender, Told, Verdict};
use lender_domain::context::DomainEvent;
use lender_domain::ledger::{AdjustEvent, Book, BookEvent};
use lender_domain::value_objects::{Paise, StaffId, Total, Turnover};

#[test]
fn a_sender_without_the_permit_is_refused_and_nothing_is_written() {
    let mut lender = registered();
    let before = everything(&lender);
    // A borrower applies for themself, and nobody else for them.
    for sender in [borrower(OTHER), UNDERWRITER, ACCOUNTANT, SYSTEM] {
        let answer = lender.handle(sender, apply(APPLYING, APPLICATION, PERSON));
        assert_eq!(answer, Answer::Command(Told::Forbidden), "{sender:?}");
    }
    assert_eq!(everything(&lender), before);
    assert_eq!(kept(&lender, APPLYING), None, "no reply is kept");
}

#[test]
fn an_applicant_cannot_decide_their_own_application_nor_an_underwriter_as_another() {
    let mut lender = applied();
    let before = everything(&lender);
    let decide = Message::Decide {
        id: 5,
        application: APPLICATION,
        by: UNDERWRITER.number,
        verdict: Verdict::Approve,
    };
    assert_eq!(
        lender.handle(borrower(PERSON), decide),
        Answer::Command(Told::Forbidden)
    );
    let another = Sender {
        number: UNDERWRITER.number + 1,
        ..UNDERWRITER
    };
    assert_eq!(
        lender.handle(another, decide),
        Answer::Command(Told::Forbidden)
    );
    assert_eq!(everything(&lender), before);
}

#[test]
fn only_the_lender_s_own_system_gives_an_answer_that_comes_later() {
    let mut lender = applied();
    let before = everything(&lender);
    let answer = Message::KycAnswered {
        place: ASK_KYC,
        answer: KycSays::Verified,
    };
    assert_eq!(
        lender.handle(borrower(PERSON), answer),
        Answer::Command(Told::Forbidden)
    );
    assert_eq!(everything(&lender), before);
}

#[test]
fn an_accountant_enters_capital_paid_in_and_a_borrower_cannot() {
    let mut lender = registered();
    let entry = Message::Adjust {
        id: 6,
        by: ACCOUNTANT.number,
        capital: Capital::PaidIn,
        amount: 10_000_000,
    };
    let journal = lender.store().journal.len();
    assert_eq!(
        lender.handle(borrower(PERSON), entry),
        Answer::Command(Told::Forbidden)
    );
    assert_eq!(lender.store().journal.len(), journal);
    assert_eq!(
        lender.handle(ACCOUNTANT, entry),
        Answer::Command(Told::Done)
    );
    assert_eq!(
        lender.store().held.book,
        Book {
            cash: Turnover {
                debit: Total(10_000_000),
                credit: Total(0),
            },
            receivable: Turnover {
                debit: Total(0),
                credit: Total(0),
            },
            capital: Turnover {
                debit: Total(0),
                credit: Total(10_000_000),
            },
        }
    );
    assert_eq!(
        lender.store().journal.last(),
        Some(&DomainEvent::Book(BookEvent::Adjust(
            AdjustEvent::CapitalPaidIn {
                by: StaffId(ACCOUNTANT.number),
                amount: Paise(10_000_000),
            }
        )))
    );
}
