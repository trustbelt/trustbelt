//! Waking an application on its day.
//!
//! Applying asks the clock to wake the application on day 107, its due day (`WakeOn`), and the
//! clock's wake-up is the answer to that request, sent to its place (`Woken`). The domain expires
//! an application on its due day or later (`Expire`: `command.today >= application.due`). An
//! answer that changes nothing is told to its sender and not kept, so it spends no place: a
//! wake-up that came early leaves the place open for the one that acts.

use crate::given::{
    APPLICATION, KYC_DUE, PERSON, SYSTEM, WAKE_ON, applied, borrower, deliver_all, everything,
    today, unchanged,
};
use lender_application::controller::{Answer, Controller, Message, Party, Shown, Told};
use lender_domain::application::aggregate::Application;
use lender_domain::context::Request;
use lender_domain::value_objects::{ApplicationId, Day, Notice};
use trustbelt_application::store::{CommandId, Place};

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

/// The application expired, the applicant was told, and is shown it.
fn expired(lender: &mut Controller) {
    assert_eq!(
        lender.requests().last().copied(),
        Some(Request::TellApplicant(ID, Notice::ApplicationExpired))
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

/// The clock is asked to wake the application on day 107, its due day, and a wake-up on that day
/// expires it.
#[test]
fn a_wake_on_the_due_day_expires_the_application_and_the_applicant_is_told() {
    let mut lender = waking();
    today(&mut lender, KYC_DUE);
    let woken = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(woken, Answer::Command(Told::Done));
    expired(&mut lender);
}

/// A wake-up before the due day changes nothing, writes nothing, and spends no place: nothing is
/// kept under the answer's identifier.
#[test]
fn an_early_wake_changes_nothing_and_spends_no_place() {
    let mut lender = waking();
    today(&mut lender, 105);
    let before = everything(&lender);
    let woken = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(woken, unchanged(APPLICATION, Party::KycProvider, KYC_DUE));
    assert!(awaiting_kyc(&lender));
    assert_eq!(everything(&lender), before, "nothing was written");
    assert!(
        !lender
            .store()
            .replies
            .contains_key(&CommandId::Answer(Place(WAKE_ON)))
    );
}

/// After an early wake-up, a late one at the same place acts: the early one kept nothing.
#[test]
fn after_an_early_wake_a_late_one_expires_the_application() {
    let mut lender = waking();
    today(&mut lender, 105);
    let early = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(early, unchanged(APPLICATION, Party::KycProvider, KYC_DUE));
    today(&mut lender, 108);
    let late = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(late, Answer::Command(Told::Done));
    expired(&mut lender);
    // Sent again, the late wake-up is one command: it gets the reply kept.
    today(&mut lender, 109);
    let again = lender.handle(SYSTEM, Message::Woken { place: WAKE_ON });
    assert_eq!(again, Answer::Command(Told::Done));
}
