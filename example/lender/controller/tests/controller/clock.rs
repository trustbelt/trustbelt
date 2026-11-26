//! Waking an application on its day.
//!
//! Applying asks the clock to wake the application on day 107, its due day (`WakeOn`), and the
//! clock's wake-up is the answer to that request, sent to its place (`Woken`). The domain expires
//! an application only after its due day (`Expire`: `command.today > application.due`), and the
//! layer carries out one answer for each place: so only a first wake-up after the due day
//! expires it.

use crate::given::{
    APPLICATION, KYC_DUE, PERSON, SYSTEM, WAKE_ON, applied, borrower, deliver_all, everything,
    today, waiting,
};
use lender_controller::{Answer, Controller, Message, Party, Shown, Told};
use lender_domain::application::aggregate::Application;
use lender_domain::context::Request;
use lender_domain::value_objects::{ApplicationId, Day, Notice};
use trustbelt_domain::store::CommandId;

const ID: ApplicationId = ApplicationId(APPLICATION);

/// The application applied for on day 100, with every request handed over: the clock took the
/// wake-up for day 107 at its place.
fn waking() -> Controller {
    let mut lender = applied();
    assert_eq!(
        deliver_all(&mut lender),
        vec![
            Answer::Taken { place: 0 },
            Answer::Taken { place: 1 },
            Answer::Taken { place: WAKE_ON },
        ]
    );
    assert_eq!(
        lender.lending.outside.clock.asked,
        vec![(WAKE_ON, ID, Day(KYC_DUE))]
    );
    lender
}

fn awaiting_kyc(lender: &Controller) -> bool {
    matches!(
        lender.store().held.applications.get(&ID),
        Some(Application::AwaitingKyc(_))
    )
}

#[test]
fn a_wake_after_the_due_day_expires_the_application_and_the_applicant_is_told() {
    let mut lender = waking();
    today(&mut lender, 108);
    let woken = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(woken, Answer::Command(Told::Done));
    assert_eq!(
        lender.store().outbox.last(),
        Some(&Request::TellApplicant(ID, Notice::ApplicationExpired))
    );
    assert_eq!(
        lender.handle(
            borrower(PERSON),
            Message::ApplicationOf {
                application: APPLICATION
            }
        ),
        Answer::Shown(Shown::Expired)
    );
}

#[test]
fn a_wake_before_the_due_day_changes_nothing() {
    let mut lender = waking();
    today(&mut lender, 105);
    let journal = lender.store().journal.len();
    let outbox = lender.store().outbox.len();
    let woken = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(woken, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    assert!(awaiting_kyc(&lender));
    assert_eq!(lender.store().journal.len(), journal);
    assert_eq!(lender.store().outbox.len(), outbox);
}

/// The clock is asked to wake the application on day 107, and a wake-up on that day expires
/// nothing: the domain expires after the due day, not on it.
#[test]
fn a_wake_on_the_day_the_clock_was_asked_for_changes_nothing() {
    let mut lender = waking();
    today(&mut lender, KYC_DUE);
    let woken = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(woken, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    assert!(awaiting_kyc(&lender));
}

/// Surprising, and kept as it is: the clock says only which application it wakes (`Expiring`
/// says nothing of the day), so a second wake-up at the same place is the first one sent again,
/// and gets its reply. A clock that wakes the application early, or on the day it was asked for,
/// spends the place, and the application never expires through it.
#[test]
fn after_a_wake_that_changed_nothing_a_wake_after_the_due_day_is_given_the_reply_kept() {
    let mut lender = waking();
    today(&mut lender, KYC_DUE);
    let early = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(early, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    let after = everything(&lender);
    today(&mut lender, 108);
    let late = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(late, early, "the reply kept, not `Done`");
    assert_eq!(everything(&lender), after);
    assert!(awaiting_kyc(&lender), "the application did not expire");
    assert!(
        lender
            .store()
            .replies
            .get(&CommandId::Answer(WAKE_ON))
            .is_some()
    );
}
