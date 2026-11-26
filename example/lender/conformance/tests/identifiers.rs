//! What a store keeps with each reply and how identifiers are held apart: an identifier reused
//! for another command or by another actor, the identifiers kept for answers, the answer to a
//! delivered request carried out through `answer` and delivered twice, a command that does not
//! answer the request at its place, and `deliver` with any place.

use lender_conformance::{LenderModel, WAIT, applying, pan, reference};
use lender_domain::application::record_kyc::RecordKyc;
use lender_domain::context::{
    Actor, Awaited, External, LenderInMemory, LenderWorking, Rejection, Request,
};
use lender_domain::facts::{Kyc, PanUse};
use lender_domain::person::Register;
use lender_domain::value_objects::{ApplicationId, Day, Notice, PersonId};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Outgoing, Place, Store as _, Unavailable};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port::{self, Inspect};

type Store = Memory<LenderWorking<LenderInMemory>>;

type Outcome = Result<Decided<Rejection, Awaited>, Unavailable>;

/// The place of the request to the KYC provider that applying sends out: it tells the applicant
/// first, then asks the provider.
const ASK_KYC: Place = Place(1);

/// An identifier an actor made as a UUID: all 128 bits are its own.
const SENT: CommandId = CommandId::Sent(0x0192_5f3a_7c1e_7a4b_9d2e_51c8_03f6_a7b1);

/// An identifier that differs from `SENT` in its first 64 bits alone.
const SENT_ELSEWHERE: CommandId = CommandId::Sent(0x0192_5f3a_7c1e_7a4c_9d2e_51c8_03f6_a7b1);

const APPLICATION: ApplicationId = ApplicationId(1);

fn register(person: u64, number: u128) -> External {
    External::Register(
        PersonId(person),
        Register {
            pan: pan(number),
            taken: PanUse::Free,
        },
    )
}

fn kyc(answer: Kyc) -> External {
    External::RecordKyc(
        APPLICATION,
        RecordKyc {
            answer,
            today: Day(1),
            wait: WAIT,
        },
    )
}

fn send(store: &mut Store, id: CommandId, actor: Actor, routed: External) -> Outcome {
    port::send(store, id, &actor, &routed, LenderModel::TRIES)
}

fn answer(store: &mut Store, place: Place, routed: External) -> Outcome {
    port::answer_at(store, place, &Actor::System, &routed, LenderModel::TRIES)
}

fn journal(store: &Store) -> usize {
    let mut count = 0;
    store.journal(&mut |_| count += 1);
    count
}

/// A store in which application 1 was made and its request to the KYC provider delivered.
fn applied() -> Store {
    let mut store = reference();
    let applied = send(
        &mut store,
        SENT,
        Actor::Borrower(PersonId(1)),
        applying(1, 1),
    );
    assert!(applied.is_ok(), "applying was answered {applied:?}");
    assert_eq!(
        store.entry(ASK_KYC),
        Some(Outgoing::Request(Request::AskKyc(APPLICATION)))
    );
    port::deliver(&mut store, ASK_KYC);
    store
}

#[test]
fn a_reused_identifier_with_another_command_is_a_failure_of_its_own() {
    let mut store = reference();
    let id = SENT;
    assert_eq!(
        send(&mut store, id, Actor::System, register(1, 5)),
        Ok(Decided::Happened { awaited: None })
    );
    assert_eq!(
        send(&mut store, id, Actor::System, register(2, 6)),
        Err(Unavailable::IdentifierTaken)
    );
    assert!(
        store.held.people.get(&PersonId(2)).is_none(),
        "the other command was not written"
    );
    let kept = port::replied(&mut store, id).unwrap();
    assert_eq!(
        kept.routed,
        register(1, 5),
        "the first command is kept with its reply"
    );
    assert_eq!(kept.actor, Actor::System);
}

#[test]
fn the_same_command_from_another_actor_is_not_given_the_first_reply() {
    let mut store = reference();
    let id = SENT;
    assert_eq!(
        send(&mut store, id, Actor::System, register(1, 5)),
        Ok(Decided::Happened { awaited: None })
    );
    // Each command has one actor with the permit, so another actor is turned away before the
    // identifier is read.
    assert_eq!(
        send(&mut store, id, Actor::Borrower(PersonId(1)), register(1, 5)),
        Err(Unavailable::NotPermitted)
    );
    assert_eq!(port::replied(&mut store, id).unwrap().actor, Actor::System);
}

#[test]
fn the_same_identifier_from_another_actor_with_the_permit_is_taken() {
    let mut store = reference();
    let id = SENT;
    assert_eq!(
        send(&mut store, id, Actor::System, register(1, 5)),
        Ok(Decided::Happened { awaited: None })
    );
    assert_eq!(
        send(&mut store, id, Actor::Borrower(PersonId(1)), applying(1, 1)),
        Err(Unavailable::IdentifierTaken)
    );
    assert!(store.held.applications.get(&APPLICATION).is_none());
    assert_eq!(journal(&store), 1, "only the registration happened");
}

#[test]
fn identifiers_that_differ_only_in_their_first_64_bits_are_two_commands() {
    let mut store = reference();
    assert_eq!(
        send(&mut store, SENT, Actor::System, register(1, 5)),
        Ok(Decided::Happened { awaited: None })
    );
    assert_eq!(
        send(&mut store, SENT_ELSEWHERE, Actor::System, register(2, 6)),
        Ok(Decided::Happened { awaited: None })
    );
    assert_eq!(journal(&store), 2, "both commands happened");
    assert_eq!(
        port::replied(&mut store, SENT).unwrap().routed,
        register(1, 5)
    );
    assert_eq!(
        port::replied(&mut store, SENT_ELSEWHERE).unwrap().routed,
        register(2, 6)
    );
}

#[test]
fn a_sent_identifier_with_the_number_of_a_place_is_not_the_answer_there() {
    let mut store = applied();
    let sent = CommandId::Sent(u128::from(ASK_KYC.0));
    assert_eq!(
        send(&mut store, sent, Actor::System, register(1, 5)),
        Ok(Decided::Happened { awaited: None })
    );
    let real = answer(&mut store, ASK_KYC, kyc(Kyc::Verified));
    assert!(
        matches!(real, Ok(Decided::Happened { awaited: Some(_) })),
        "the answer has an identifier of its own: {real:?}"
    );
}

#[test]
fn delivering_a_place_the_store_gave_no_entry_changes_nothing() {
    let mut store = reference();
    port::deliver(&mut store, Place(0));
    port::deliver(&mut store, Place(u64::MAX));
    let applied = send(
        &mut store,
        SENT,
        Actor::Borrower(PersonId(1)),
        applying(1, 1),
    );
    assert!(applied.is_ok(), "applying was answered {applied:?}");
    assert_eq!(
        store.undelivered(),
        Some(Place(0)),
        "the first request is not born delivered"
    );
}

#[test]
fn an_actor_cannot_take_the_identifier_of_an_answer() {
    let mut store = applied();
    let taken = CommandId::Answer(ASK_KYC);
    assert_eq!(
        send(&mut store, taken, Actor::System, kyc(Kyc::Mismatch)),
        Err(Unavailable::ReservedForAnswers)
    );
    assert_eq!(
        port::replied(&mut store, taken).map(|kept| kept.decided),
        None
    );
    let real = answer(&mut store, ASK_KYC, kyc(Kyc::Verified));
    assert!(
        matches!(real, Ok(Decided::Happened { awaited: Some(_) })),
        "the real answer is still carried out, and the bureau is awaited: {real:?}"
    );
}

#[test]
fn an_actor_cannot_send_an_answer_identifier_for_a_request_not_sent_yet() {
    let mut store = reference();
    let taken = CommandId::Answer(ASK_KYC);
    assert_eq!(
        send(&mut store, taken, Actor::System, register(1, 5)),
        Err(Unavailable::ReservedForAnswers)
    );
    assert_eq!(journal(&store), 0);
}

#[test]
fn an_answer_is_carried_out_through_answer_and_a_second_delivery_gets_the_first_reply() {
    let mut store = applied();
    let first = answer(&mut store, ASK_KYC, kyc(Kyc::Verified));
    assert!(
        matches!(first, Ok(Decided::Happened { awaited: Some(_) })),
        "{first:?}"
    );
    let happened = journal(&store);
    let sent = port::sent(&store);
    let again = answer(&mut store, ASK_KYC, kyc(Kyc::Verified));
    assert_eq!(
        again, first,
        "the same answer delivered twice gets the first reply"
    );
    assert_eq!(journal(&store), happened, "and is carried out once");
    assert_eq!(port::sent(&store), sent);
    let kept = port::replied(&mut store, CommandId::Answer(ASK_KYC)).unwrap();
    assert_eq!(kept.routed, kyc(Kyc::Verified));
}

#[test]
fn another_answer_to_a_request_already_answered_is_taken() {
    let mut store = applied();
    assert!(answer(&mut store, ASK_KYC, kyc(Kyc::Verified)).is_ok());
    assert_eq!(
        answer(&mut store, ASK_KYC, kyc(Kyc::Mismatch)),
        Err(Unavailable::IdentifierTaken)
    );
}

/// The request at place 0 tells the applicant, and only `AcceptOffer` answers it: the KYC
/// provider's answer there is refused, changes nothing, and is still carried out at its own place.
#[test]
fn a_command_that_does_not_answer_the_request_at_a_place_is_refused() {
    let mut store = applied();
    assert_eq!(
        store.entry(Place(0)),
        Some(Outgoing::Request(Request::TellApplicant(
            APPLICATION,
            Notice::ApplicationReceived
        )))
    );
    let happened = journal(&store);
    assert_eq!(
        answer(&mut store, Place(0), kyc(Kyc::Verified)),
        Err(Unavailable::NotAnAnswer)
    );
    assert_eq!(journal(&store), happened, "nothing happened");
    assert_eq!(
        port::replied(&mut store, CommandId::Answer(Place(0))).map(|kept| kept.decided),
        None,
        "and nothing was kept under the answer's identifier"
    );
    let real = answer(&mut store, ASK_KYC, kyc(Kyc::Verified));
    assert!(
        matches!(real, Ok(Decided::Happened { awaited: Some(_) })),
        "{real:?}"
    );
}

#[test]
fn an_answer_to_a_place_that_holds_no_request_is_refused() {
    let mut store = applied();
    let past = port::beyond(&store, 0);
    assert_eq!(
        answer(&mut store, past, kyc(Kyc::Verified)),
        Err(Unavailable::NoRequest)
    );
    assert_eq!(
        port::replied(&mut store, CommandId::Answer(past)).map(|kept| kept.decided),
        None
    );
}
