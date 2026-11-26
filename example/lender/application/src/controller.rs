//! The lender's application driven in memory, as an adapter drives it. Plain Rust, not proved.
//!
//! An adapter is what stands between the world and the application: it takes something from the
//! outside in its own form (a request over a network, a line typed at a command line, a message
//! taken off a queue), establishes who sent it, calls one method of the application
//! (`crate::lending::Lending`) with values of the domain, and turns whatever comes
//! back into something the outside understands. It decides nothing: what happens is the domain's,
//! and what may be retried, refused or waited for is the application's.
//!
//! This one stands in for a real adapter, which is not this repository's to write. It takes a
//! `Message` and a `Sender` in plain data, as an adapter gets them, and gives an `Answer` in plain
//! data, as an adapter sends one; between the two it holds a `Lending` over the reference store
//! (`Memory`) with the world and every system outside in memory, so that a test drives the whole
//! application and sees what it did.
//!
//! The point of the crate is `told`, `delivered` and `shown`: every outcome the domain and the
//! application can give, matched by name with no wildcard arm, so that a new outcome fails the build
//! here and not in front of a borrower.
//!
//! | Outcome | The sender is told |
//! |---|---|
//! | `Decided::Happened { awaited: None }` | `Told::Done` |
//! | `Decided::Happened { awaited: Some(Awaited::AwaitingKyc(application, due)) }` | `Told::Waiting { on: Party::KycProvider, .. }` |
//! | `Decided::Happened { awaited: Some(Awaited::Scoring(application, due)) }` | `Told::Waiting { on: Party::CreditBureau, .. }` |
//! | `Decided::Happened { awaited: Some(Awaited::AwaitingDecision(application, due)) }` | `Told::Waiting { on: Party::Underwriter, .. }` |
//! | `Decided::Happened { awaited: Some(Awaited::Offered(application, due)) }` | `Told::Waiting { on: Party::Applicant, .. }` |
//! | `Decided::Nothing { awaited }` | `Told::Unchanged { waiting }`, `waiting` as above |
//! | `Decided::Rejected(_)`, whatever the reason | `Told::Rejected` |
//! | `Unavailable::Conflict` | `Told::TryAgain` |
//! | `Unavailable::NotPermitted` | `Told::Forbidden` |
//! | `Unavailable::Untrue` | `Told::FactsUntrue`, never through the application |
//! | `Unavailable::IdentifierTaken` | `Told::IdentifierReused` |
//! | `Unavailable::ReservedForAnswers` | `Told::IdentifierReserved`, never through the application |
//! | `Unavailable::NoRequest` | `Told::NoSuchRequest` |
//! | `Unavailable::NotAnAnswer` | `Told::WrongRequest` |
//! | `Delivery::Idle` | `Answer::NothingPending` |
//! | `Delivery::AlreadyAnswered { place }` | `Answer::AlreadyAnswered { place }` |
//! | `Delivery::NotNow { place }` | `Answer::NotTakenNow { place }` |
//! | `Delivery::Taken { place }` | `Answer::Taken { place }` |
//! | `Delivery::Answered { place, outcome }` | `Answer::AnsweredAtOnce { place, told }`, `told` as above |
//! | `Delivery::Sent { place, outcome }` | `Answer::SentLater { place, told }`, `told` as above |
//! | a request given up | `Answer::GivenUp { place }` |
//! | `Some(ApplicationView::..)` | `Answer::Shown(Shown::..)` |
//! | `None` | `Answer::NotShown` |

use crate::lending::Lending;
use crate::outside::LenderOutside;
use crate::reads::{ApplicationView, Reviewer};
use crate::systems::{
    Answering, BureauInMemory, ClockInMemory, KycInMemory, NoticesInMemory, PaymentsInMemory,
    Taking,
};
use crate::world::WorldInMemory;
use lender_domain::context::{Actor, Awaited, LenderInMemory, LenderWorking, Rejection, Request};
use lender_domain::facts::{Bureau, Decision, Kyc};
use lender_domain::value_objects::{
    Adjustment, ApplicationId, DigestHalf, LoanId, Paise, PanDigest, PersonId, Score, StaffId,
};
use trustbelt_application::application::Delivery;
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{Decided, Outgoing, Place, Tries, Unavailable};

/// The reference store, over the lender's context held whole in memory.
pub type Store = Memory<LenderWorking<LenderInMemory>>;

/// The lender's application over the reference store, with the world and every system in memory.
pub type InMemory = Lending<
    Store,
    WorldInMemory,
    KycInMemory,
    BureauInMemory,
    ClockInMemory,
    NoticesInMemory,
    PaymentsInMemory,
>;

/// What the application gives a command or an answer: what the domain decided, or why the domain
/// was not asked.
pub type Outcome = Result<Decided<Rejection, Awaited>, Unavailable>;

/// How many times a command is carried out again after a conflict. The reference store has one
/// writer and never answers a conflict, so the number matters only to a real store.
pub const TRIES: Tries = Tries { count: 2 };

/// The role a sender says it has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// A borrower, acting for themself.
    Borrower,
    /// An underwriter of the lender.
    Underwriter,
    /// An accountant of the lender.
    Accountant,
    /// The lender's own system: a registration, the clock, or a system outside that answers.
    System,
}

/// Who sends a message: a role, and the number of the person or the member of staff who has it.
/// The system has no number, and the one it is sent with is not read.
///
/// Establishing who the sender is belongs to a real adapter: a signed token, a session, a key
/// given to a system outside. This one takes it on the message's word, as a test would.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sender {
    pub role: Role,
    pub number: u64,
}

/// An underwriter's decision, as the message says it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Approve,
    Decline,
}

/// What the KYC provider says of an applicant's documents, as its message says it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KycSays {
    Verified,
    Unreadable,
    Mismatch,
}

/// What the credit bureau says of an applicant, as its message says it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BureauSays {
    Scored { score: u16 },
    NoRecord,
}

/// Which way an accountant's manual entry moves the owners' money, as the message says it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Capital {
    PaidIn,
    Withdrawn,
}

/// What comes in: one message for each thing a sender can ask, in plain data, never a value of
/// the domain. A command an actor sends carries its identifier, a number of the sender's choosing
/// as wide as a UUID, under which a message sent again is one command; an answer that comes later
/// carries the place of the request it answers, from which its identifier follows. No message can
/// name the identifier of an answer as its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// The system registers a person with the SHA-256 digest of their PAN, in two halves.
    Register {
        id: u128,
        person: u64,
        pan_high: u128,
        pan_low: u128,
    },
    /// A borrower applies for a loan of `asked` paise.
    Apply {
        id: u128,
        application: u64,
        applicant: u64,
        asked: u64,
    },
    /// An underwriter decides an application the score did not settle.
    Decide {
        id: u128,
        application: u64,
        by: u64,
        verdict: Verdict,
    },
    /// The applicant accepts the offer of an application.
    AcceptOffer { id: u128, application: u64, by: u64 },
    /// The borrower repays `amount` paise of the loan opened from the application `loan`.
    Repay {
        id: u128,
        loan: u64,
        by: u64,
        amount: u64,
    },
    /// An accountant enters the owners' money by hand.
    Adjust {
        id: u128,
        by: u64,
        capital: Capital,
        amount: u64,
    },
    /// The KYC provider answers, later, the request at `place`.
    KycAnswered { place: u64, answer: KycSays },
    /// The credit bureau answers, later, the request at `place`.
    BureauAnswered { place: u64, answer: BureauSays },
    /// The clock wakes the application of the request at `place`.
    Woken { place: u64 },
    /// One step of delivering the outbox.
    Deliver,
    /// The request at `place` is given up: it will not be handed over again.
    GiveUp { place: u64 },
    /// What the sender is shown of an application.
    ApplicationOf { application: u64 },
}

/// Who an application waits for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Party {
    KycProvider,
    CreditBureau,
    Underwriter,
    /// The applicant, to accept an offer.
    Applicant,
}

/// Who an application waits for, and until the day `until`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wait {
    pub application: u64,
    pub on: Party,
    pub until: u32,
}

/// What the sender of a command, or of an answer, is told.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Told {
    /// Everything it asked for is done.
    Done,
    /// It was carried out, and the application waits for `on` until the day `until`.
    Waiting {
        application: u64,
        on: Party,
        until: u32,
    },
    /// It was carried out and the lender decided nothing: nothing changed. What the application
    /// still waits for, if anything.
    Unchanged { waiting: Option<Wait> },
    /// The lender decided not to; nothing changed, and the same message sent again is told the
    /// same. The domain gives why (`Rejection`), which this adapter does not pass on.
    Rejected,
    /// Others kept changing what it read; nothing was written. The same message may be sent
    /// again, under the same identifier.
    TryAgain,
    /// This sender may not send it; nothing was written.
    Forbidden,
    /// What it carries of the lender is not true of what is stored; nothing was written. Never
    /// told through the application: the application reads the facts on the unit of work it carries the
    /// command out on, so they are true of it. The type has it, for a command sent whole
    /// (`trustbelt_application::store::execute`).
    FactsUntrue,
    /// The identifier already names another message, or the same one from another sender.
    /// Nothing was written; a new message takes a new identifier.
    IdentifierReused,
    /// The identifier is one kept for the answers to requests, and no sender may use it. Never
    /// told through the application: it sends every message under the number its sender chose
    /// (`CommandId::Sent`), and an answer under the place it answers.
    IdentifierReserved,
    /// No request stands at that place, so there is nothing to answer.
    NoSuchRequest,
    /// The request at that place is not one this answers.
    WrongRequest,
}

/// What an application is shown as, in plain data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shown {
    /// In review: it waits for `by` until `due`, for `asked` paise.
    InReview {
        by: Party,
        asked: u64,
        due: u32,
    },
    /// An offer of `principal` paise waits for the applicant until `due`.
    Offered {
        principal: u64,
        due: u32,
    },
    /// The applicant accepted the offer of `principal` paise.
    Accepted {
        principal: u64,
    },
    Declined,
    /// It waited past its due day.
    Expired,
}

/// What goes out: everything an adapter must be able to say, in plain data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    /// What a command, or an answer that came later, came to.
    Command(Told),
    /// One step of delivery found nothing pending.
    NothingPending,
    /// An answer to the request at `place` was carried out already, whoever brought it: the
    /// request is delivered, and its system was not asked again.
    AlreadyAnswered { place: u64 },
    /// The system for the request at `place` could not take it now; it stays pending, and the
    /// next step hands it over again.
    NotTakenNow { place: u64 },
    /// The system took the request at `place`, which is delivered; any answer comes later.
    Taken { place: u64 },
    /// The system answered the request at `place` at once, and the answer came to `told`. The
    /// request is delivered where an answer to it was carried out: this one, or one that came
    /// before it (`Told::IdentifierReused`, and nothing of this one was written). It is pending
    /// otherwise, and the next step hands it over again.
    AnsweredAtOnce { place: u64, told: Told },
    /// The command the lender put off at `place` was sent, and came to `told`. The lender puts
    /// nothing off today; the case is named so that one put off is told when it comes.
    SentLater { place: u64, told: Told },
    /// The request at `place` is marked delivered though nothing answered it.
    GivenUp { place: u64 },
    /// What the sender is shown of the application.
    Shown(Shown),
    /// The application is not shown to this sender, or nobody applied for it: the two are told
    /// alike, so that nobody learns of an application that is not theirs.
    NotShown,
}

/// The controller: the lender's application in memory, which takes a message and gives an answer.
pub struct Controller {
    /// The application, with the store, the world and the systems as public fields: a test sets
    /// the world's day and what each system does next, and reads what the store holds and what
    /// each system was asked.
    pub lending: InMemory,
}

impl Controller {
    /// The lender before anything happened (`Memory::new`), in the world given. Every system takes
    /// what it is handed, and answers nothing at once, until a test says otherwise.
    pub fn new(world: WorldInMemory) -> Controller {
        Controller {
            lending: Lending {
                store: Memory::new(),
                outside: LenderOutside {
                    world,
                    kyc: KycInMemory {
                        asked: Vec::new(),
                        next: Answering::Taken,
                    },
                    bureau: BureauInMemory {
                        asked: Vec::new(),
                        next: Answering::Taken,
                    },
                    clock: ClockInMemory {
                        asked: Vec::new(),
                        next: Taking::Taken,
                    },
                    notices: NoticesInMemory {
                        to_applicants: Vec::new(),
                        to_borrowers: Vec::new(),
                        next: Taking::Taken,
                    },
                    payments: PaymentsInMemory {
                        asked: Vec::new(),
                        next: Taking::Taken,
                    },
                },
                tries: TRIES,
            },
        }
    }

    /// The store.
    pub fn store(&self) -> &Store {
        &self.lending.store
    }

    /// The requests of the outbox, in the order the store gave their places.
    pub fn requests(&self) -> Vec<Request> {
        self.store()
            .outbox
            .iter()
            .filter_map(|entry| match entry.outgoing {
                Outgoing::Request(request) => Some(request),
                Outgoing::Later(..) => None,
            })
            .collect()
    }

    /// Whether the entry at `place` of the outbox was delivered.
    pub fn delivered(&self, place: u64) -> bool {
        self.store().delivered(Place(place))
    }

    /// Takes a message from a sender, calls the application, and says what came of it.
    pub fn handle(&mut self, who: Sender, message: Message) -> Answer {
        let actor = actor(who);
        let lending = &mut self.lending;
        match message {
            Message::Register {
                id,
                person,
                pan_high,
                pan_low,
            } => {
                let pan = PanDigest {
                    high: DigestHalf(pan_high),
                    low: DigestHalf(pan_low),
                };
                Answer::Command(told(lending.register(id, actor, PersonId(person), pan)))
            }
            Message::Apply {
                id,
                application,
                applicant,
                asked,
            } => Answer::Command(told(lending.apply(
                id,
                actor,
                ApplicationId(application),
                PersonId(applicant),
                Paise(asked),
            ))),
            Message::Decide {
                id,
                application,
                by,
                verdict,
            } => Answer::Command(told(lending.decide(
                id,
                actor,
                ApplicationId(application),
                StaffId(by),
                decision(verdict),
            ))),
            Message::AcceptOffer {
                id,
                application,
                by,
            } => Answer::Command(told(lending.accept_offer(
                id,
                actor,
                ApplicationId(application),
                PersonId(by),
            ))),
            Message::Repay {
                id,
                loan,
                by,
                amount,
            } => Answer::Command(told(lending.repay(
                id,
                actor,
                LoanId {
                    application: ApplicationId(loan),
                },
                PersonId(by),
                Paise(amount),
            ))),
            Message::Adjust {
                id,
                by,
                capital,
                amount,
            } => Answer::Command(told(lending.adjust(
                id,
                actor,
                StaffId(by),
                adjustment(capital),
                Paise(amount),
            ))),
            Message::KycAnswered { place, answer } => {
                Answer::Command(told(lending.kyc_answered(Place(place), actor, kyc(answer))))
            }
            Message::BureauAnswered { place, answer } => Answer::Command(told(
                lending.bureau_answered(Place(place), actor, bureau(answer)),
            )),
            Message::Woken { place } => Answer::Command(told(lending.woken(Place(place), actor))),
            // Delivery and giving a request up take no actor: the application does them for
            // itself. A real adapter lets only the lender's own workers and operators send them.
            Message::Deliver => delivered(lending.deliver()),
            Message::GiveUp { place } => {
                lending.give_up(Place(place));
                Answer::GivenUp { place }
            }
            Message::ApplicationOf { application } => {
                shown(lending.application_of(actor, ApplicationId(application)))
            }
        }
    }
}

/// The actor a sender is, as the domain names it.
fn actor(who: Sender) -> Actor {
    match who.role {
        Role::Borrower => Actor::Borrower(PersonId(who.number)),
        Role::Underwriter => Actor::Underwriter(StaffId(who.number)),
        Role::Accountant => Actor::Accountant(StaffId(who.number)),
        Role::System => Actor::System,
    }
}

fn decision(verdict: Verdict) -> Decision {
    match verdict {
        Verdict::Approve => Decision::Approve,
        Verdict::Decline => Decision::Decline,
    }
}

fn adjustment(capital: Capital) -> Adjustment {
    match capital {
        Capital::PaidIn => Adjustment::CapitalPaidIn,
        Capital::Withdrawn => Adjustment::CapitalWithdrawn,
    }
}

fn kyc(answer: KycSays) -> Kyc {
    match answer {
        KycSays::Verified => Kyc::Verified,
        KycSays::Unreadable => Kyc::Unreadable,
        KycSays::Mismatch => Kyc::Mismatch,
    }
}

fn bureau(answer: BureauSays) -> Bureau {
    match answer {
        BureauSays::Scored { score } => Bureau::Scored {
            score: Score(score),
        },
        BureauSays::NoRecord => Bureau::NoRecord,
    }
}

/// What the sender of a command, or of an answer, is told of its outcome: everything the
/// domain decided and every failure of the application, by name.
pub fn told(outcome: Outcome) -> Told {
    match outcome {
        Ok(Decided::Happened { awaited: None }) => Told::Done,
        Ok(Decided::Happened {
            awaited: Some(awaited),
        }) => {
            let Wait {
                application,
                on,
                until,
            } = waiting(awaited);
            Told::Waiting {
                application,
                on,
                until,
            }
        }
        Ok(Decided::Nothing { awaited }) => Told::Unchanged {
            waiting: awaited.map(waiting),
        },
        Ok(Decided::Rejected(_)) => Told::Rejected,
        Err(Unavailable::Conflict) => Told::TryAgain,
        Err(Unavailable::NotPermitted) => Told::Forbidden,
        Err(Unavailable::Untrue) => Told::FactsUntrue,
        Err(Unavailable::IdentifierTaken) => Told::IdentifierReused,
        Err(Unavailable::ReservedForAnswers) => Told::IdentifierReserved,
        Err(Unavailable::NoRequest) => Told::NoSuchRequest,
        Err(Unavailable::NotAnAnswer) => Told::WrongRequest,
    }
}

/// Who an application waits for, and until when.
fn waiting(awaited: Awaited) -> Wait {
    let (application, on, until) = match awaited {
        Awaited::AwaitingKyc(application, due) => (application, Party::KycProvider, due),
        Awaited::Scoring(application, due) => (application, Party::CreditBureau, due),
        Awaited::AwaitingDecision(application, due) => (application, Party::Underwriter, due),
        Awaited::Offered(application, due) => (application, Party::Applicant, due),
    };
    Wait {
        application: application.0,
        on,
        until: until.0,
    }
}

/// What one step of delivery did, as the adapter that runs it is told.
pub fn delivered(delivery: Delivery<Decided<Rejection, Awaited>>) -> Answer {
    match delivery {
        Delivery::Idle => Answer::NothingPending,
        Delivery::AlreadyAnswered { place } => Answer::AlreadyAnswered { place: place.0 },
        Delivery::NotNow { place } => Answer::NotTakenNow { place: place.0 },
        Delivery::Taken { place } => Answer::Taken { place: place.0 },
        Delivery::Answered { place, outcome } => Answer::AnsweredAtOnce {
            place: place.0,
            told: told(outcome),
        },
        Delivery::Sent { place, outcome } => Answer::SentLater {
            place: place.0,
            told: told(outcome),
        },
    }
}

/// What a sender is shown of an application.
pub fn shown(seen: Option<ApplicationView>) -> Answer {
    match seen {
        None => Answer::NotShown,
        Some(ApplicationView::InReview { by, asked, due }) => Answer::Shown(Shown::InReview {
            by: reviewer(by),
            asked: asked.0,
            due: due.0,
        }),
        Some(ApplicationView::Offered { terms, due }) => Answer::Shown(Shown::Offered {
            principal: terms.principal.0,
            due: due.0,
        }),
        Some(ApplicationView::Accepted { terms }) => Answer::Shown(Shown::Accepted {
            principal: terms.principal.0,
        }),
        Some(ApplicationView::Declined) => Answer::Shown(Shown::Declined),
        Some(ApplicationView::Expired) => Answer::Shown(Shown::Expired),
    }
}

fn reviewer(by: Reviewer) -> Party {
    match by {
        Reviewer::KycProvider => Party::KycProvider,
        Reviewer::CreditBureau => Party::CreditBureau,
        Reviewer::Underwriter => Party::Underwriter,
    }
}
