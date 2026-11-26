//! The facts of a command read before it is sent, as an application above the domain reads them:
//! the caller gives the fields that are its own, the working set's `read_facts` fills each field
//! `from facts` from what the store shows, whatever the caller wrote there, and `execute` carries
//! the command out without turning it away as untrue.

use lender_conformance::{LenderModel, OFFER_FROM, REFER_FROM, WAIT, applying, pan, reference};
use lender_domain::application::accept_offer::AcceptOffer;
use lender_domain::application::record_kyc::RecordKyc;
use lender_domain::application::record_score::RecordScore;
use lender_domain::context::{Actor, Awaited, External, LenderInMemory, LenderWorking, Rejection};
use lender_domain::facts::{BookRoom, Bureau, Kyc, OpenLoans, PanUse};
use lender_domain::loan::aggregate::Loan;
use lender_domain::person::{Person, Register};
use lender_domain::value_objects::{ApplicationId, Day, LoanId, PersonId, Score};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Unavailable};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port;
use trustbelt_domain::work::Whole;
use trustbelt_domain::work::{Over, ReadsFacts};

type Working = LenderWorking<LenderInMemory>;

type Store = Memory<Working>;

type Outcome = Result<Decided<Rejection, Awaited>, Unavailable>;

/// A unit of work over what the store holds now, which an application opens to read the facts
/// of a command it is about to send, and throws away.
fn reading(store: &Store) -> Working {
    Working::over(Working::copied(&store.held))
}

fn send(store: &mut Store, number: u128, actor: Actor, routed: External) -> Outcome {
    port::send(
        store,
        CommandId::Sent(number),
        &actor,
        &routed,
        LenderModel::TRIES,
    )
}

/// A registration of `person` with the PAN `number`, as the caller writes it: whether the PAN is
/// taken is no business of the caller's, and it writes `taken` as it likes.
fn register(number: u128, taken: PanUse) -> Register {
    Register {
        pan: pan(number),
        taken,
    }
}

#[test]
fn a_registration_whose_fact_is_read_is_carried_out_where_the_callers_guess_is_untrue() {
    let mut store = reference();
    let guessed = register(5, PanUse::Taken);
    // As the caller wrote it, the fact is untrue: nobody holds the PAN.
    let untrue = send(
        &mut store,
        1,
        Actor::System,
        External::Register(PersonId(1), guessed),
    );
    assert_eq!(untrue, Err(Unavailable::Untrue));
    let read = reading(&store).read_facts(&PersonId(1), guessed);
    assert_eq!(
        read,
        register(5, PanUse::Free),
        "the PAN alone is the caller's"
    );
    let answer = send(
        &mut store,
        2,
        Actor::System,
        External::Register(PersonId(1), read),
    );
    assert_eq!(answer, Ok(Decided::Happened { awaited: None }));
    assert!(matches!(
        store.held.people.get(&PersonId(1)),
        Some(Person::Registered(_))
    ));
}

#[test]
fn a_second_registration_of_one_pan_whose_fact_is_read_is_rejected_by_its_decision() {
    let mut store = reference();
    let first = reading(&store).read_facts(&PersonId(1), register(5, PanUse::Taken));
    assert_eq!(
        send(
            &mut store,
            1,
            Actor::System,
            External::Register(PersonId(1), first)
        ),
        Ok(Decided::Happened { awaited: None })
    );
    // The caller says the PAN is free; it is not, and the reading says so.
    let read = reading(&store).read_facts(&PersonId(2), register(5, PanUse::Free));
    assert_eq!(read.taken, PanUse::Taken);
    let answer = send(
        &mut store,
        2,
        Actor::System,
        External::Register(PersonId(2), read),
    );
    assert_eq!(
        answer,
        Ok(Decided::Rejected(Rejection::Register(
            lender_domain::person::RegisterError::PanTaken
        ))),
        "a fact read true reaches the decision, which rejects a PAN taken"
    );
    assert!(store.held.people.get(&PersonId(2)).is_none());
}

#[test]
fn an_accepted_offer_whose_facts_are_read_opens_its_loan() {
    let mut store = reference();
    let application = ApplicationId(1);
    let borrower = Actor::Borrower(PersonId(1));
    let registered = reading(&store).read_facts(&PersonId(1), register(5, PanUse::Free));
    let steps = [
        (Actor::System, External::Register(PersonId(1), registered)),
        (borrower, applying(1, 1)),
        (
            Actor::System,
            External::RecordKyc(
                application,
                RecordKyc {
                    answer: Kyc::Verified,
                    today: Day(1),
                    wait: WAIT,
                },
            ),
        ),
        (
            Actor::System,
            External::RecordScore(
                application,
                RecordScore {
                    answer: Bureau::Scored { score: Score(800) },
                    offer_from: OFFER_FROM,
                    refer_from: REFER_FROM,
                    today: Day(2),
                    wait: WAIT,
                },
            ),
        ),
    ];
    for (number, (actor, routed)) in (1..).zip(steps) {
        assert!(
            send(&mut store, number, actor, routed).is_ok(),
            "{routed:?}"
        );
    }
    // The borrower writes both facts wrong: an open loan, and a book with no room.
    let guessed = AcceptOffer {
        by: PersonId(1),
        today: Day(3),
        open_loans: OpenLoans::HasOne,
        room: BookRoom::Full,
    };
    let read = reading(&store).read_facts(&application, guessed);
    assert_eq!(
        read,
        AcceptOffer {
            open_loans: OpenLoans::HasNone,
            room: BookRoom::HasRoom,
            ..guessed
        }
    );
    let answer = send(
        &mut store,
        10,
        borrower,
        External::AcceptOffer(application, read),
    );
    assert_eq!(answer, Ok(Decided::Happened { awaited: None }));
    assert!(matches!(
        store.held.loans.get(&LoanId { application }),
        Some(Loan::Outstanding(_))
    ));
}
