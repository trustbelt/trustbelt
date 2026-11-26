//! Who is shown an application.

use crate::given::{
    ACCOUNTANT, APPLICATION, ASKED, KYC_DUE, OTHER, PERSON, SYSTEM, UNDERWRITER, applied, borrower,
    everything,
};
use lender_application::controller::{Answer, Message, Party, Shown};

#[test]
fn an_application_is_shown_to_its_applicant_and_to_an_underwriter_and_to_nobody_else() {
    let mut lender = applied();
    let before = everything(&lender);
    let read = Message::ApplicationOf {
        application: APPLICATION,
    };
    let in_review = Answer::Shown(Shown::InReview {
        by: Party::KycProvider,
        asked: ASKED,
        due: KYC_DUE,
    });
    assert_eq!(lender.handle(borrower(PERSON), read), in_review);
    assert_eq!(lender.handle(UNDERWRITER, read), in_review);
    assert_eq!(lender.handle(borrower(OTHER), read), Answer::NotShown);
    assert_eq!(lender.handle(ACCOUNTANT, read), Answer::NotShown);
    assert_eq!(lender.handle(SYSTEM, read), Answer::NotShown);
    assert_eq!(everything(&lender), before, "a read writes nothing");
}

#[test]
fn an_application_nobody_applied_for_is_told_as_one_not_shown() {
    let mut lender = applied();
    let read = Message::ApplicationOf { application: 99 };
    assert_eq!(lender.handle(UNDERWRITER, read), Answer::NotShown);
    assert_eq!(lender.handle(borrower(PERSON), read), Answer::NotShown);
}
