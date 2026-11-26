//! A message sent again under its identifier, and an identifier used for something else.

use crate::given::{
    ACCEPTING, APPLICATION, APPLYING, ASK_KYC, ASKED, KYC_DUE, OTHER, PAN, PERSON, REGISTERING,
    SYSTEM, applied, apply, borrower, borrowing, everything, register, registered, today, waiting,
};
use lender_application::controller::{Answer, KycSays, Message, Party, TRIES, Told, told};
use lender_application::said::Registering;
use lender_domain::application::apply::Apply;
use lender_domain::context::{Actor, External, Rejection};
use lender_domain::facts::PanUse;
use lender_domain::person::Register;
use lender_domain::value_objects::{
    ApplicationId, Day, Days, DigestHalf, Paise, PanDigest, PersonId,
};
use trustbelt_application::application::send;
use trustbelt_application::store::Place;
use trustbelt_application::store::{CommandId, Unavailable, execute};
use trustbelt_domain::reply::Reply;

#[test]
fn an_application_sent_again_on_another_day_gets_the_reply_it_got_and_nothing_is_written_twice() {
    let mut lender = applied();
    let before = everything(&lender);
    today(&mut lender, 103);
    let again = lender.handle(borrower(PERSON), apply(APPLYING, APPLICATION, PERSON));
    assert_eq!(
        again,
        waiting(APPLICATION, Party::KycProvider, KYC_DUE),
        "the reply of day 100, not a wait until day 110"
    );
    assert_eq!(everything(&lender), before, "nothing was written");
    // The command kept is the one of day 100.
    let kept = lender.store().replies.get(&CommandId::Sent(APPLYING));
    assert!(
        matches!(
            kept.map(|kept| kept.routed),
            Some(External::Apply(
                _,
                Apply {
                    today: Day(100),
                    ..
                }
            ))
        ),
        "{kept:?}"
    );
}

/// What the layer adds: the frame's plain `execute` takes the command whole, so the same
/// application with the day read again is another command under a taken identifier.
#[test]
fn sent_whole_through_execute_with_the_day_read_again_the_same_application_is_refused() {
    let mut lender = applied();
    let before = everything(&lender);
    let read_again = External::Apply(
        ApplicationId(APPLICATION),
        Apply {
            applicant: PersonId(PERSON),
            asked: Paise(ASKED),
            maximum: Paise(50_000_000),
            today: Day(103),
            wait: Days(7),
        },
    );
    let outcome = execute(
        &mut lender.lending.store,
        CommandId::Sent(APPLYING),
        &Actor::Borrower(PersonId(PERSON)),
        &read_again,
        TRIES,
    );
    assert_eq!(outcome, Err(Unavailable::IdentifierTaken));
    assert_eq!(everything(&lender), before);
}

#[test]
fn a_registration_sent_again_gets_the_reply_kept_though_the_pan_is_no_longer_free() {
    let mut lender = registered();
    let before = everything(&lender);
    // The PAN is now registered, so the fact the first registration carried, `Free`, is untrue;
    // sent again, it is the command kept, and is not decided again.
    let again = lender.handle(SYSTEM, register(REGISTERING, PERSON, PAN));
    assert_eq!(again, Answer::Command(Told::Done));
    assert_eq!(everything(&lender), before);
    let kept = lender.store().replies.get(&CommandId::Sent(REGISTERING));
    assert!(
        matches!(
            kept.map(|kept| kept.routed),
            Some(External::Register(
                _,
                Register {
                    taken: PanUse::Free,
                    ..
                }
            ))
        ),
        "{kept:?}"
    );
}

#[test]
fn a_second_person_registering_the_same_pan_is_rejected() {
    let mut lender = registered();
    let journal = lender.store().journal.len();
    let answer = lender.handle(SYSTEM, register(5, OTHER, PAN));
    assert_eq!(answer, Answer::Command(Told::Rejected));
    assert_eq!(lender.store().journal.len(), journal);
    assert!(lender.store().held.people.get(&PersonId(OTHER)).is_none());
    // The application read the fact itself: the PAN is taken.
    let kept = lender.store().replies.get(&CommandId::Sent(5));
    assert_eq!(
        kept.map(|kept| (kept.routed, kept.reply)),
        Some((
            External::Register(
                PersonId(OTHER),
                Register {
                    pan: PanDigest {
                        high: DigestHalf(PAN.0),
                        low: DigestHalf(PAN.1),
                    },
                    taken: PanUse::Taken,
                }
            ),
            Reply::Rejected(Rejection::Register(
                lender_domain::person::RegisterError::PanTaken
            ))
        ))
    );
}

#[test]
fn an_acceptance_sent_again_after_the_offer_is_past_due_gets_the_reply_kept() {
    let mut lender = borrowing();
    let before = everything(&lender);
    // The offer was due on day 107, and the borrower has an open loan now: sent again, the
    // acceptance is the command kept, and neither is read again.
    today(&mut lender, 120);
    let again = lender.handle(
        borrower(PERSON),
        Message::AcceptOffer {
            id: ACCEPTING,
            application: APPLICATION,
            by: PERSON,
        },
    );
    assert_eq!(again, Answer::Command(Told::Done));
    assert_eq!(everything(&lender), before);
}

#[test]
fn the_same_identifier_with_something_else_said_is_refused() {
    let mut lender = applied();
    let before = everything(&lender);
    let more = lender.handle(
        borrower(PERSON),
        Message::Apply {
            id: APPLYING,
            application: APPLICATION,
            applicant: PERSON,
            asked: ASKED + 1,
        },
    );
    assert_eq!(more, Answer::Command(Told::IdentifierReused));
    // Another sender, with the permit for what it sends, under the same identifier.
    let other = lender.handle(SYSTEM, register(APPLYING, OTHER, (33, 44)));
    assert_eq!(other, Answer::Command(Told::IdentifierReused));
    assert_eq!(everything(&lender), before);
}

/// No message, and no method of the application, names the identifier of an answer: `Lending`
/// takes the number the actor chose and sends it as `CommandId::Sent`, so an adapter cannot hand
/// it one kept for answers. The frame's `send` below it takes any `CommandId` and refuses one kept
/// for answers, changing nothing; the answer at that place is still carried out.
#[test]
fn an_identifier_kept_for_answers_is_refused_from_an_actor() {
    let mut lender = applied();
    let before = everything(&lender);
    let said = Registering {
        person: PersonId(OTHER),
        pan: PanDigest {
            high: DigestHalf(33),
            low: DigestHalf(44),
        },
    };
    let outcome = send(
        &mut lender.lending.store,
        CommandId::Answer(Place(ASK_KYC)),
        &Actor::System,
        &said,
        TRIES,
    );
    assert_eq!(told(outcome), Told::IdentifierReserved);
    assert_eq!(everything(&lender), before);
    let answer = lender.handle(
        SYSTEM,
        Message::KycAnswered {
            place: ASK_KYC,
            answer: KycSays::Verified,
        },
    );
    assert_eq!(answer, waiting(APPLICATION, Party::CreditBureau, 102));
}
