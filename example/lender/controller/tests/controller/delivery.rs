//! Handing the outbox to the systems outside, and their answers at once and later.

use crate::given::{
    APPLICATION, ASK_KYC, OTHER, SYSTEM, TELL_APPLICANT, WAKE_ON, applied, apply, borrower,
    everything, today, waiting,
};
use lender_application::lending::Lending;
use lender_application::systems::Answering;
use lender_controller::{
    Answer, BureauSays, Controller, KycSays, Message, Party, TRIES, Told, delivered,
};
use lender_domain::application::aggregate::{Application, ApplicationEvent};
use lender_domain::application::record_kyc::{RecordKyc, RecordKycEvent};
use lender_domain::context::{Actor, DomainEvent, External};
use lender_domain::facts::Kyc;
use lender_domain::value_objects::{ApplicationId, Day, Days};
use trustbelt_conformance::port::{Between, Misbehaving, Under};
use trustbelt_domain::memory::Sent;
use trustbelt_domain::store::{CommandId, Reply};

const ID: ApplicationId = ApplicationId(APPLICATION);

fn deliver(lender: &mut Controller) -> Answer {
    lender.handle(SYSTEM, Message::Deliver)
}

#[test]
fn a_request_the_system_cannot_take_now_writes_nothing_and_is_handed_again_at_the_next_step() {
    let mut lender = applied();
    lender.lending.outside.kyc.next = Answering::NotNow;
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    let before = everything(&lender);
    assert_eq!(deliver(&mut lender), Answer::NotTakenNow { place: ASK_KYC });
    assert_eq!(everything(&lender), before);
    assert_eq!(deliver(&mut lender), Answer::NotTakenNow { place: ASK_KYC });
    assert_eq!(everything(&lender), before);
    assert_eq!(
        lender.lending.outside.kyc.asked,
        vec![(ASK_KYC, ID), (ASK_KYC, ID)]
    );
    lender.lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    assert_eq!(
        deliver(&mut lender),
        Answer::AnsweredAtOnce {
            place: ASK_KYC,
            told: Told::Waiting {
                application: APPLICATION,
                on: Party::CreditBureau,
                until: 102,
            },
        }
    );
    assert!(lender.delivered(ASK_KYC));
}

#[test]
fn an_answer_that_comes_later_is_carried_out_once_at_its_place() {
    let mut lender = applied();
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    // The KYC provider takes the request: it is delivered, and the answer comes later.
    assert_eq!(deliver(&mut lender), Answer::Taken { place: ASK_KYC });
    assert!(lender.delivered(ASK_KYC));
    today(&mut lender, 101);
    let verified = Message::KycAnswered {
        place: ASK_KYC,
        answer: KycSays::Verified,
    };
    let first = lender.handle(SYSTEM, verified);
    assert_eq!(first, waiting(APPLICATION, Party::CreditBureau, 103));
    let after = everything(&lender);
    // Sent twice, on another day: one command, and the reply it got.
    today(&mut lender, 102);
    assert_eq!(lender.handle(SYSTEM, verified), first);
    assert_eq!(everything(&lender), after);
    // Another answer at the same place: the place is answered already.
    let mismatch = lender.handle(
        SYSTEM,
        Message::KycAnswered {
            place: ASK_KYC,
            answer: KycSays::Mismatch,
        },
    );
    assert_eq!(mismatch, Answer::Command(Told::IdentifierReused));
    assert_eq!(everything(&lender), after);
    let verified_once = lender
        .store()
        .journal
        .iter()
        .filter(|event| {
            **event
                == DomainEvent::Application(
                    ID,
                    ApplicationEvent::RecordKyc(RecordKycEvent::Verified { due: Day(103) }),
                )
        })
        .count();
    assert_eq!(verified_once, 1);
}

#[test]
fn an_answer_at_a_place_that_holds_another_request_or_none_is_refused_and_changes_nothing() {
    let mut lender = applied();
    let before = everything(&lender);
    let verified = |place| Message::KycAnswered {
        place,
        answer: KycSays::Verified,
    };
    let refused = [
        (verified(TELL_APPLICANT), Told::WrongRequest),
        (verified(WAKE_ON), Told::WrongRequest),
        (verified(99), Told::NoSuchRequest),
        (
            Message::BureauAnswered {
                place: ASK_KYC,
                answer: BureauSays::Scored { score: 800 },
            },
            Told::WrongRequest,
        ),
        (Message::Woken { place: ASK_KYC }, Told::WrongRequest),
        (Message::Woken { place: 99 }, Told::NoSuchRequest),
    ];
    for (message, told) in refused {
        assert_eq!(
            lender.handle(SYSTEM, message),
            Answer::Command(told),
            "{message:?}"
        );
    }
    assert_eq!(everything(&lender), before);
}

#[test]
fn an_answer_is_recorded_on_the_application_its_request_names() {
    let mut lender = applied();
    let second = lender.handle(borrower(OTHER), apply(5, 20, OTHER));
    assert_eq!(second, waiting(20, Party::KycProvider, 107));
    // Place 4 holds the request to the KYC provider for application 20.
    let mismatch = lender.handle(
        SYSTEM,
        Message::KycAnswered {
            place: 4,
            answer: KycSays::Mismatch,
        },
    );
    assert_eq!(mismatch, Answer::Command(Told::Done));
    assert!(matches!(
        lender.store().held.applications.get(&ApplicationId(20)),
        Some(Application::Declined(_))
    ));
    assert!(matches!(
        lender.store().held.applications.get(&ID),
        Some(Application::AwaitingKyc(_))
    ));
}

/// The KYC provider's answer came later, through its own channel, while its request was still
/// pending. The next step finds an answer carried out under the request's place: it marks the
/// request delivered and does not ask the provider again, and the requests behind it go on.
#[test]
fn a_request_whose_answer_came_later_is_delivered_and_not_handed_to_the_outside_again() {
    let mut lender = applied();
    lender.lending.outside.kyc.next = Answering::NotNow;
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    assert_eq!(deliver(&mut lender), Answer::NotTakenNow { place: ASK_KYC });
    let later = lender.handle(
        SYSTEM,
        Message::KycAnswered {
            place: ASK_KYC,
            answer: KycSays::Mismatch,
        },
    );
    assert_eq!(later, Answer::Command(Told::Done));
    lender.lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    let journal = format!("{:?}", lender.store().journal);
    let outbox = format!("{:?}", lender.store().outbox);
    assert_eq!(
        deliver(&mut lender),
        Answer::AlreadyAnswered { place: ASK_KYC }
    );
    assert!(lender.delivered(ASK_KYC));
    assert_eq!(
        lender.lending.outside.kyc.asked,
        vec![(ASK_KYC, ID)],
        "asked once, before the answer came"
    );
    assert_eq!(format!("{:?}", lender.store().journal), journal);
    assert_eq!(format!("{:?}", lender.store().outbox), outbox);
    assert_eq!(deliver(&mut lender), Answer::Taken { place: WAKE_ON });
    assert!(matches!(
        lender.store().held.applications.get(&ID),
        Some(Application::Declined(_))
    ));
}

/// An answer came through its own channel after the step looked for one and before the answer
/// the KYC provider gave at once was written: another writer's, which the repository's store that
/// misbehaves on purpose (`Misbehaving::between`) carries out at that write, as a store shared
/// with that writer would. The two disagree, so the frame refuses the answer given at once
/// (`IdentifierTaken`), which writes nothing; an answer to the request was carried out, so the
/// request is delivered.
#[test]
fn an_answer_given_at_once_that_disagrees_with_one_that_came_in_between_changes_nothing_and_the_request_is_delivered()
 {
    let Controller {
        lending: Lending {
            store,
            outside,
            tries,
        },
    } = applied();
    let mut lending = Lending {
        store: Misbehaving::new(store),
        outside,
        tries,
    };
    lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    assert_eq!(
        delivered(lending.deliver()),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    let mismatch = External::RecordKyc(
        ID,
        RecordKyc {
            answer: Kyc::Mismatch,
            today: Day(100),
            wait: Days(2),
        },
    );
    lending.store.between(Between {
        under: Under::Answer(ASK_KYC),
        actor: Actor::System,
        routed: mismatch,
        tries: TRIES,
    });
    assert_eq!(
        delivered(lending.deliver()),
        Answer::AnsweredAtOnce {
            place: ASK_KYC,
            told: Told::IdentifierReused,
        }
    );
    assert_eq!(lending.store.calm(), Some(Ok(Reply::Done)));
    let store = &lending.store.store;
    assert_eq!(store.sent.get(1), Some(&Sent::Delivered));
    // Only the answer that came in between was written: the reply kept is its own, and the
    // application is declined.
    assert_eq!(
        store
            .replies
            .get(&CommandId::Answer(ASK_KYC))
            .map(|kept| kept.routed),
        Some(mismatch)
    );
    assert!(matches!(
        store.held.applications.get(&ID),
        Some(Application::Declined(_))
    ));
    let verified = store
        .journal
        .iter()
        .filter(|event| {
            matches!(
                event,
                DomainEvent::Application(
                    _,
                    ApplicationEvent::RecordKyc(RecordKycEvent::Verified { .. })
                )
            )
        })
        .count();
    assert_eq!(verified, 0);
    assert_eq!(lending.outside.kyc.asked, vec![(ASK_KYC, ID)]);
}

/// What giving a request up is for: a system that will never take it. Every step hands it over
/// again and holds up every request behind it, until the adapter gives it up.
#[test]
fn a_request_no_system_will_ever_take_is_given_up_and_the_requests_behind_it_go_on() {
    let mut lender = applied();
    lender.lending.outside.kyc.next = Answering::NotNow;
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    for _ in 0..3 {
        assert_eq!(deliver(&mut lender), Answer::NotTakenNow { place: ASK_KYC });
    }
    let journal = lender.store().journal.len();
    assert_eq!(
        lender.handle(SYSTEM, Message::GiveUp { place: ASK_KYC }),
        Answer::GivenUp { place: ASK_KYC }
    );
    assert!(lender.delivered(ASK_KYC));
    assert_eq!(deliver(&mut lender), Answer::Taken { place: WAKE_ON });
    assert_eq!(lender.lending.outside.kyc.asked, vec![(ASK_KYC, ID); 3]);
    // Nothing answered it: the application still waits for the KYC provider.
    assert_eq!(lender.store().journal.len(), journal);
    assert!(matches!(
        lender.store().held.applications.get(&ID),
        Some(Application::AwaitingKyc(_))
    ));
}

/// A failure that may pass: the reference store has one writer and never answers a conflict, so
/// this test puts the application over the repository's store that misbehaves on purpose
/// (`trustbelt_conformance::port::Misbehaving`), outside the controller, which holds the reference
/// store alone.
#[test]
fn an_answer_given_at_once_that_meets_a_conflict_leaves_the_request_pending_and_the_next_step_carries_it_out()
 {
    let Controller {
        lending: Lending {
            store,
            outside,
            tries,
        },
    } = applied();
    let mut lending = Lending {
        store: Misbehaving::new(store),
        outside,
        tries,
    };
    lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    assert_eq!(
        delivered(lending.deliver()),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    lending.store.conflicting(TRIES.count + 1);
    assert_eq!(
        delivered(lending.deliver()),
        Answer::AnsweredAtOnce {
            place: ASK_KYC,
            told: Told::TryAgain,
        }
    );
    let marks = &lending.store.store.sent;
    assert_ne!(
        marks.get(1),
        Some(&Sent::Delivered),
        "the request is still pending"
    );
    let journal = lending.store.store.journal.len();
    lending.store.calm();
    assert_eq!(
        delivered(lending.deliver()),
        Answer::AnsweredAtOnce {
            place: ASK_KYC,
            told: Told::Waiting {
                application: APPLICATION,
                on: Party::CreditBureau,
                until: 102,
            },
        }
    );
    assert_eq!(lending.store.store.sent.get(1), Some(&Sent::Delivered));
    assert_eq!(lending.store.store.journal.len(), journal + 1);
    assert_eq!(
        lending.outside.kyc.asked,
        vec![(ASK_KYC, ID), (ASK_KYC, ID)]
    );
}

/// A known limit of the frame: `pending` gives the first request not delivered, and there is no
/// way past one that cannot be delivered now, so every request behind it waits too, of this
/// application and of every other. The backlog holds it (item 2, "Delivery").
#[test]
fn a_request_that_cannot_be_taken_now_holds_up_every_request_behind_it() {
    let mut lender = applied();
    let second = lender.handle(borrower(OTHER), apply(5, 20, OTHER));
    assert_eq!(second, waiting(20, Party::KycProvider, 107));
    lender.lending.outside.kyc.next = Answering::NotNow;
    assert_eq!(
        deliver(&mut lender),
        Answer::Taken {
            place: TELL_APPLICANT
        }
    );
    for _ in 0..5 {
        assert_eq!(deliver(&mut lender), Answer::NotTakenNow { place: ASK_KYC });
    }
    // The clock was never asked, and the second applicant never told.
    assert!(lender.lending.outside.clock.asked.is_empty());
    assert_eq!(lender.lending.outside.notices.to_applicants.len(), 1);
    assert_eq!(lender.lending.outside.kyc.asked, vec![(ASK_KYC, ID); 5]);
    assert!((1..6).all(|place| !lender.delivered(place)));
}
