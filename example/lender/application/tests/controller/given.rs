//! What the tests start from: the lender in the world of its scenarios, its senders, and the
//! messages they send most.

use lender_application::controller::{
    Answer, Controller, Message, Party, Role, Sender, Shown, Told, Wait,
};
use lender_application::systems::Answering;
use lender_application::world::WorldInMemory;
use lender_domain::facts::{Bureau, Kyc};
use lender_domain::value_objects::{Day, Days, Paise, Score};
use trustbelt_application::store::CommandId;

/// The person who registers and applies.
pub const PERSON: u64 = 1;

/// Another person, who registers too.
pub const OTHER: u64 = 2;

/// The application of `PERSON`.
pub const APPLICATION: u64 = 10;

/// What `PERSON` asks for: fifty thousand rupees.
pub const ASKED: u64 = 5_000_000;

/// The halves of the digest of `PERSON`'s PAN.
pub const PAN: (u128, u128) = (11, 22);

/// The identifiers the senders choose, one for each message.
pub const REGISTERING: u128 = 1;
pub const APPLYING: u128 = 2;
pub const ACCEPTING: u128 = 3;
pub const REPAYING: u128 = 4;

/// The places of the requests applying sends out: it tells the applicant, asks the KYC provider,
/// and asks the clock to wake the application on its due day.
pub const TELL_APPLICANT: u64 = 0;
pub const ASK_KYC: u64 = 1;
pub const WAKE_ON: u64 = 2;

/// The day an application waits for the KYC provider until: applied on day 100, with 7 days.
pub const KYC_DUE: u32 = 107;

pub const SYSTEM: Sender = Sender {
    role: Role::System,
    number: 0,
};

pub const UNDERWRITER: Sender = Sender {
    role: Role::Underwriter,
    number: 7,
};

pub const ACCOUNTANT: Sender = Sender {
    role: Role::Accountant,
    number: 9,
};

pub const fn borrower(person: u64) -> Sender {
    Sender {
        role: Role::Borrower,
        number: person,
    }
}

/// The world of the lender's scenarios, on day 100.
pub fn world() -> WorldInMemory {
    WorldInMemory {
        today: Day(100),
        maximum: Paise(50_000_000),
        offer_from: Score(750),
        refer_from: Score(650),
        kyc_wait: Days(7),
        wait_after_kyc: Days(2),
        wait_after_score: Days(7),
        acceptance_wait: Days(7),
    }
}

/// The lender before anything happened.
pub fn lender() -> Controller {
    Controller::new(world())
}

/// The world's day is now `day`.
pub fn today(controller: &mut Controller, day: u32) {
    controller.lending.outside.world.today = Day(day);
}

pub fn register(id: u128, person: u64, pan: (u128, u128)) -> Message {
    Message::Register {
        id,
        person,
        pan_high: pan.0,
        pan_low: pan.1,
    }
}

pub fn apply(id: u128, application: u64, applicant: u64) -> Message {
    Message::Apply {
        id,
        application,
        applicant,
        asked: ASKED,
    }
}

/// The lender with `PERSON` registered.
pub fn registered() -> Controller {
    let mut controller = lender();
    let answer = controller.handle(SYSTEM, register(REGISTERING, PERSON, PAN));
    assert_eq!(answer, Answer::Command(Told::Done));
    controller
}

/// The lender with `PERSON` registered and applied, on day 100.
pub fn applied() -> Controller {
    let mut controller = registered();
    let answer = controller.handle(borrower(PERSON), apply(APPLYING, APPLICATION, PERSON));
    assert_eq!(answer, waiting(APPLICATION, Party::KycProvider, KYC_DUE));
    controller
}

/// The answer to a command carried out after which the application waits.
pub fn waiting(application: u64, on: Party, until: u32) -> Answer {
    Answer::Command(Told::Waiting {
        application,
        on,
        until,
    })
}

/// The answer to a command carried out that decided nothing, after which the application still
/// waits.
pub fn unchanged(application: u64, on: Party, until: u32) -> Answer {
    Answer::Command(Told::Unchanged {
        waiting: Some(Wait {
            application,
            on,
            until,
        }),
    })
}

/// Every step of delivery until nothing is pending, each answered; at most a hundred.
pub fn deliver_all(controller: &mut Controller) -> Vec<Answer> {
    let mut steps = Vec::new();
    for _ in 0..100 {
        let step = controller.handle(SYSTEM, Message::Deliver);
        if step == Answer::NothingPending {
            return steps;
        }
        steps.push(step);
    }
    panic!("delivery did not end in a hundred steps: {steps:?}");
}

/// The lender with an offer of `ASKED` made to `PERSON` on `application`, which `id` applied
/// for: the KYC provider and the bureau answer at once, and every request was delivered.
pub fn offered(controller: &mut Controller, id: u128, application: u64) {
    controller.lending.outside.kyc.next = Answering::Answered(Kyc::Verified);
    controller.lending.outside.bureau.next =
        Answering::Answered(Bureau::Scored { score: Score(800) });
    let answer = controller.handle(borrower(PERSON), apply(id, application, PERSON));
    assert!(
        matches!(
            answer,
            Answer::Command(Told::Waiting {
                on: Party::KycProvider,
                ..
            })
        ),
        "{answer:?}"
    );
    deliver_all(controller);
    let seen = controller.handle(borrower(PERSON), Message::ApplicationOf { application });
    assert!(
        matches!(seen, Answer::Shown(Shown::Offered { .. })),
        "{seen:?}"
    );
}

/// The lender with `PERSON`'s loan open, from `APPLICATION`, and every request delivered.
pub fn borrowing() -> Controller {
    let mut controller = registered();
    offered(&mut controller, APPLYING, APPLICATION);
    let answer = controller.handle(
        borrower(PERSON),
        Message::AcceptOffer {
            id: ACCEPTING,
            application: APPLICATION,
            by: PERSON,
        },
    );
    assert_eq!(answer, Answer::Command(Told::Done));
    deliver_all(&mut controller);
    controller
}

/// Everything the store holds, written out: two stores alike hold the same.
pub fn everything(controller: &Controller) -> String {
    let store = controller.store();
    let held = &store.held;
    let people: Vec<String> = held
        .people
        .keys()
        .iter()
        .map(|key| format!("{key:?}: {:?}", held.people.get(key)))
        .collect();
    let applications: Vec<String> = held
        .applications
        .keys()
        .iter()
        .map(|key| format!("{key:?}: {:?}", held.applications.get(key)))
        .collect();
    let loans: Vec<String> = held
        .loans
        .keys()
        .iter()
        .map(|key| format!("{key:?}: {:?}", held.loans.get(key)))
        .collect();
    let replies: Vec<String> = store
        .replies
        .iter()
        .map(|(key, receipt)| format!("{key:?}: {receipt:?}"))
        .collect();
    format!(
        "people {people:?}\napplications {applications:?}\nloans {loans:?}\nbook {:?}\n\
         journal {:?}\noutbox {:?}\nreplies {replies:?}",
        held.book, store.journal, store.outbox
    )
}

/// The reply kept under an identifier an actor sent.
pub fn kept(controller: &Controller, id: u128) -> Option<String> {
    controller
        .store()
        .replies
        .get(&CommandId::Sent(id))
        .map(|receipt| format!("{receipt:?}"))
}
