//! The lender as the conformance run sees it: how its aggregates are compared, how its commands
//! are drawn so that long chains happen (an application that goes all the way to a posted loan,
//! and its repayment), and what must happen in a run.
//!
//! The generator remembers the people and applications it drew, so that an application names a
//! person drawn before, and an offer is accepted and a loan repaid by its borrower. Most answers
//! come from the requests the lender sends out: a delivered request to the KYC provider, the
//! credit bureau or an underwriter is answered as the outside would answer it.

use lender_domain::application::accept_offer::AcceptOffer;
use lender_domain::application::apply::Apply;
use lender_domain::application::decide::Decide;
use lender_domain::application::expire::Expire;
use lender_domain::application::record_kyc::RecordKyc;
use lender_domain::application::record_score::RecordScore;
use lender_domain::context::{
    Actor, Awaited, DomainEvent, External, Lender, LenderInMemory, LenderWorking, Rejection,
    Request,
};
use lender_domain::facts::{BookRoom, Bureau, Decision, Kyc, OpenLoans, PanUse};
use lender_domain::ledger::Adjust;
use lender_domain::loan::repay::Repay;
use lender_domain::person::Register;
use lender_domain::value_objects::{
    Adjustment, ApplicationId, Day, Days, DigestHalf, LoanId, Paise, PanDigest, PersonId, Score,
    StaffId,
};
use proptest::prelude::{Just, any};
use proptest::prop_oneof;
use proptest::sample::select;
use proptest::strategy::{BoxedStrategy, Strategy};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::Tries;
use trustbelt_conformance::model::{Call, Model, Unreachable};
use trustbelt_domain::table::{Key, Table};

/// The most the lender lends on one application, in the commands the generator draws.
pub const MAXIMUM: Paise = Paise(100_000);

/// The score from which the bureau's answer gives an offer, and from which it goes to an
/// underwriter.
pub const OFFER_FROM: Score = Score(750);
pub const REFER_FROM: Score = Score(600);

/// How long each party has to answer, in the commands the generator draws.
pub const WAIT: Days = Days(14);

/// The lender's model for the conformance run.
pub struct LenderModel;

/// What the generator remembers of the commands it drew. It does not run the domain, so a command
/// it remembers may have been rejected: what it draws next is likely, not certain, to make sense.
#[derive(Clone, Debug)]
pub struct LenderPlan {
    /// Each person drawn, with the PAN they registered.
    pub people: Vec<(PersonId, PanDigest)>,
    /// Each application drawn, with its applicant and what was asked.
    pub applications: Vec<(ApplicationId, PersonId, Paise)>,
    /// Each person who was drawn accepting an offer, and may have an open loan.
    pub borrowers: Vec<PersonId>,
    pub next_person: u64,
    pub next_application: u64,
}

/// A digest of one of a few PANs, so that two people sometimes give the same one.
pub fn pan(number: u128) -> PanDigest {
    PanDigest {
        high: DigestHalf(0),
        low: DigestHalf(number),
    }
}

/// An application of `person` for a small loan, sent on day 0.
pub fn applying(application: u64, person: u64) -> External {
    External::Apply(
        ApplicationId(application),
        Apply {
            applicant: PersonId(person),
            asked: Paise(1_000),
            maximum: MAXIMUM,
            today: Day(0),
            wait: WAIT,
        },
    )
}

/// The store every run starts from: nothing happened yet.
pub fn reference() -> Memory<LenderWorking<LenderInMemory>> {
    Memory::new()
}

/// The underwriter the generator draws.
const UNDERWRITER: StaffId = StaffId(7);

/// The accountant the generator draws.
const ACCOUNTANT: StaffId = StaffId(9);

/// Who sends a command the generator draws: mostly the actor who holds the permit for it,
/// sometimes another.
#[derive(Clone, Copy, Debug)]
enum Who {
    Permitted,
    AnotherBorrower,
    Underwriter,
    System,
}

fn who() -> impl Strategy<Value = Who> {
    prop_oneof![
        18 => Just(Who::Permitted),
        1 => Just(Who::AnotherBorrower),
        1 => Just(Who::Underwriter),
        1 => Just(Who::System),
    ]
}

/// The actor `who` stands for, beside the one who holds the permit: another borrower is another
/// person than a permitted borrower.
fn sender(who: Who, permitted: Actor) -> Actor {
    match who {
        Who::Permitted => permitted,
        Who::AnotherBorrower => match permitted {
            Actor::Borrower(person) => Actor::Borrower(PersonId(person.0 + 1)),
            Actor::Underwriter(_) | Actor::Accountant(_) | Actor::System => {
                Actor::Borrower(PersonId(0))
            }
        },
        Who::Underwriter => Actor::Underwriter(UNDERWRITER),
        Who::System => Actor::System,
    }
}

/// Mostly the actor who holds the permit for the command, sometimes another.
fn actor(permitted: Actor) -> impl Strategy<Value = Actor> {
    who().prop_map(move |who| sender(who, permitted))
}

fn day(last: u32) -> impl Strategy<Value = Day> {
    (0..=last).prop_map(Day)
}

fn register(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    let known: Vec<PersonId> = plan.people.iter().map(|(person, _)| *person).collect();
    let fresh = PersonId(plan.next_person);
    let person = if known.is_empty() {
        Just(fresh).boxed()
    } else {
        prop_oneof![5 => Just(fresh), 1 => select(known)].boxed()
    };
    let taken: Vec<PanDigest> = plan.people.iter().map(|(_, pan)| *pan).collect();
    // The last registration drawn may not be stored yet, for example when this command is the one
    // carried out in between: its PAN is said to be free or taken, either way, as often.
    let last = plan.people.last().map(|(_, pan)| *pan);
    (person, 0_u128..4, any::<u8>(), actor(Actor::System))
        .prop_map(move |(person, number, flip, actor)| {
            let digest = pan(number);
            let truthful = if taken.contains(&digest) {
                PanUse::Taken
            } else {
                PanUse::Free
            };
            let untrue = if last == Some(digest) {
                flip % 2 == 0
            } else {
                flip % 10 == 0
            };
            let used = match (truthful, untrue) {
                (PanUse::Taken, false) | (PanUse::Free, true) => PanUse::Taken,
                (PanUse::Free, false) | (PanUse::Taken, true) => PanUse::Free,
            };
            Call {
                actor,
                routed: External::Register(
                    person,
                    Register {
                        pan: digest,
                        taken: used,
                    },
                ),
            }
        })
        .boxed()
}

fn apply(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    let fresh = ApplicationId(plan.next_application);
    let known: Vec<ApplicationId> = plan.applications.iter().map(|(id, _, _)| *id).collect();
    let id = if known.is_empty() {
        Just(fresh).boxed()
    } else {
        prop_oneof![3 => Just(fresh), 1 => select(known)].boxed()
    };
    let people: Vec<PersonId> = plan.people.iter().map(|(person, _)| *person).collect();
    // The first person applies more often than the others, so that a person with an open loan
    // applies again.
    let applicant = match people.first() {
        None => (0_u64..3).prop_map(PersonId).boxed(),
        Some(first) => prop_oneof![2 => select(people.clone()), 1 => Just(*first)].boxed(),
    };
    let asked = prop_oneof![
        1 => Just(0_u64),
        12 => 1_u64..=MAXIMUM.0,
        1 => (MAXIMUM.0 + 1)..=(MAXIMUM.0 * 2),
    ];
    (id, applicant, asked, day(5), who())
        .prop_map(|(id, applicant, asked, today, who)| Call {
            actor: sender(who, Actor::Borrower(applicant)),
            routed: External::Apply(
                id,
                Apply {
                    applicant,
                    asked: Paise(asked),
                    maximum: MAXIMUM,
                    today,
                    wait: WAIT,
                },
            ),
        })
        .boxed()
}

/// An application drawn before, with its applicant and what was asked; or one nobody drew.
fn application(plan: &LenderPlan) -> BoxedStrategy<(ApplicationId, PersonId, Paise)> {
    let nobody = (ApplicationId(99), PersonId(99), Paise(1));
    if plan.applications.is_empty() {
        Just(nobody).boxed()
    } else {
        prop_oneof![12 => select(plan.applications.clone()), 1 => Just(nobody)].boxed()
    }
}

/// Mostly the person given, sometimes someone else.
fn person(person: PersonId) -> impl Strategy<Value = PersonId> {
    prop_oneof![
        8 => Just(person),
        2 => Just(PersonId(person.0 + 1)),
    ]
}

/// Whether the book has room, as a command says: the amounts drawn never fill it, so mostly that it
/// has, and sometimes untruly that it is full, which the unit of work turns away.
fn room() -> impl Strategy<Value = BookRoom> {
    prop_oneof![
        8 => Just(BookRoom::HasRoom),
        1 => Just(BookRoom::Full),
    ]
}

fn accept(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    let borrowers = plan.borrowers.clone();
    application(plan)
        .prop_flat_map(move |(id, applicant, _)| {
            // A person who accepted an offer before is said to have an open loan as often as
            // not; anyone else mostly not.
            let open_loans = if borrowers.contains(&applicant) {
                prop_oneof![1 => Just(OpenLoans::HasNone), 1 => Just(OpenLoans::HasOne)]
            } else {
                prop_oneof![8 => Just(OpenLoans::HasNone), 1 => Just(OpenLoans::HasOne)]
            };
            (
                Just(id),
                person(applicant),
                day(20),
                open_loans,
                room(),
                who(),
            )
        })
        .prop_map(|(id, by, today, open_loans, room, who)| Call {
            actor: sender(who, Actor::Borrower(by)),
            routed: External::AcceptOffer(
                id,
                AcceptOffer {
                    by,
                    today,
                    open_loans,
                    room,
                },
            ),
        })
        .boxed()
}

fn repay(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    application(plan)
        .prop_flat_map(|(id, borrower, asked)| {
            let amount = prop_oneof![
                3 => Just(asked.0),
                3 => Just(asked.0 / 2),
                1 => Just(0),
                1 => Just(asked.0 + 1),
            ];
            (Just(id), person(borrower), amount, room(), who())
        })
        .prop_map(|(id, by, amount, room, who)| Call {
            actor: sender(who, Actor::Borrower(by)),
            routed: External::Repay(
                LoanId { application: id },
                Repay {
                    by,
                    amount: Paise(amount),
                    room,
                },
            ),
        })
        .boxed()
}

fn decide(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    let decision = prop_oneof![2 => Just(Decision::Approve), 1 => Just(Decision::Decline)];
    // Mostly the underwriter who sends it, sometimes another, whom the permit turns away.
    let by = prop_oneof![
        8 => Just(UNDERWRITER),
        2 => Just(StaffId(UNDERWRITER.0 + 1)),
    ];
    (
        application(plan),
        by,
        decision,
        day(10),
        actor(Actor::Underwriter(UNDERWRITER)),
    )
        .prop_map(|((id, _, _), by, decision, today, actor)| Call {
            actor,
            routed: External::Decide(
                id,
                Decide {
                    by,
                    decision,
                    today,
                    wait: WAIT,
                },
            ),
        })
        .boxed()
}

fn expire(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    (application(plan), day(16), actor(Actor::System))
        .prop_map(|((id, _, _), today, actor)| Call {
            actor,
            routed: External::Expire(id, Expire { today }),
        })
        .boxed()
}

/// An accountant's manual entry: mostly by the accountant who sends it, sometimes by another, whom
/// the permit turns away.
fn adjust() -> BoxedStrategy<Call<Actor, External>> {
    let adjustment = prop_oneof![
        2 => Just(Adjustment::CapitalPaidIn),
        1 => Just(Adjustment::CapitalWithdrawn),
    ];
    let by = prop_oneof![
        8 => Just(ACCOUNTANT),
        2 => Just(StaffId(ACCOUNTANT.0 + 1)),
    ];
    (
        by,
        adjustment,
        1_u64..=MAXIMUM.0,
        actor(Actor::Accountant(ACCOUNTANT)),
    )
        .prop_map(|(by, adjustment, amount, actor)| Call {
            actor,
            routed: External::Adjust(Adjust {
                by,
                adjustment,
                amount: Paise(amount),
            }),
        })
        .boxed()
}

fn kyc(answer: Kyc) -> RecordKyc {
    RecordKyc {
        answer,
        today: Day(1),
        wait: WAIT,
    }
}

fn score(answer: Bureau) -> RecordScore {
    RecordScore {
        answer,
        offer_from: OFFER_FROM,
        refer_from: REFER_FROM,
        today: Day(2),
        wait: WAIT,
    }
}

/// An answer of the KYC provider or the bureau, sent by an actor rather than as the answer to a
/// request.
fn record(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
    let verified = (application(plan), actor(Actor::System)).prop_map(|((id, _, _), actor)| Call {
        actor,
        routed: External::RecordKyc(id, kyc(Kyc::Verified)),
    });
    let scored = (application(plan), actor(Actor::System)).prop_map(|((id, _, _), actor)| Call {
        actor,
        routed: External::RecordScore(id, score(Bureau::Scored { score: Score(800) })),
    });
    prop_oneof![verified, scored].boxed()
}

/// The aggregates of a table, each written with `Debug`, in the order of their keys so written:
/// the order of two stores' tables does not count.
fn listed<K: Key + core::fmt::Debug, S: core::fmt::Debug>(
    name: &str,
    table: &Table<K, S>,
) -> Vec<String> {
    let mut keys = table.keys();
    keys.sort_by_key(|key| format!("{key:?}"));
    keys.iter()
        .map(|key| format!("{name} {key:?}: {:?}", table.get(key)))
        .collect()
}

impl Model for LenderModel {
    type Context = Lender;
    type Working = LenderWorking<LenderInMemory>;
    type External = External;
    type Actor = Actor;
    type DomainEvent = DomainEvent;
    type Request = Request;
    type Rejection = Rejection;
    type Waiting = Awaited;
    type Seen = Vec<String>;
    type Plan = LenderPlan;

    const TRIES: Tries = Tries { count: 2 };

    const ACTORS: &'static [Actor] = &[
        Actor::Borrower(PersonId(0)),
        Actor::Borrower(PersonId(1)),
        Actor::Underwriter(UNDERWRITER),
        Actor::Accountant(ACCOUNTANT),
        Actor::System,
    ];

    const KINDS: &'static [&'static str] = &[
        "Register",
        "Apply",
        "RecordKyc",
        "RecordScore",
        "Decide",
        "AcceptOffer",
        "Expire",
        "Repay",
        "Adjust",
    ];

    const UNREACHABLE: &'static [Unreachable] = &[];

    fn reference() -> Memory<LenderWorking<LenderInMemory>> {
        reference()
    }

    fn seen(held: &LenderInMemory) -> Vec<String> {
        let mut seen = listed("person", &held.people);
        seen.extend(listed("application", &held.applications));
        seen.extend(listed("loan", &held.loans));
        seen.push(format!("book: {:?}", held.book));
        seen
    }

    fn plan() -> LenderPlan {
        LenderPlan {
            people: Vec::new(),
            applications: Vec::new(),
            borrowers: Vec::new(),
            next_person: 0,
            next_application: 0,
        }
    }

    fn draw(plan: &LenderPlan) -> BoxedStrategy<Call<Actor, External>> {
        prop_oneof![
            2 => register(plan),
            2 => apply(plan),
            4 => accept(plan),
            4 => repay(plan),
            2 => decide(plan),
            1 => expire(plan),
            1 => record(plan),
            1 => adjust(),
        ]
        .boxed()
    }

    fn planned(plan: &mut LenderPlan, call: &Call<Actor, External>) {
        match call.routed {
            External::Register(person, command) => {
                if person.0 == plan.next_person {
                    plan.next_person += 1;
                    plan.people.push((person, command.pan));
                }
            }
            External::Apply(id, command) => {
                if id.0 == plan.next_application {
                    plan.next_application += 1;
                    plan.applications
                        .push((id, command.applicant, command.asked));
                }
            }
            External::AcceptOffer(id, _) => {
                let applicant = plan
                    .applications
                    .iter()
                    .find(|(application, _, _)| *application == id)
                    .map(|(_, applicant, _)| *applicant);
                if let Some(person) = applicant
                    && !plan.borrowers.contains(&person)
                {
                    plan.borrowers.push(person);
                }
            }
            External::RecordKyc(..)
            | External::RecordScore(..)
            | External::Decide(..)
            | External::Expire(..)
            | External::Repay(..)
            | External::Adjust(..) => {}
        }
    }

    fn answers(request: &Request) -> Vec<Call<Actor, External>> {
        let system = |routed| Call {
            actor: Actor::System,
            routed,
        };
        match *request {
            Request::AskKyc(id) => [
                Kyc::Verified,
                Kyc::Verified,
                Kyc::Verified,
                Kyc::Unreadable,
                Kyc::Mismatch,
            ]
            .into_iter()
            .map(|answer| system(External::RecordKyc(id, kyc(answer))))
            .collect(),
            Request::AskBureau(id) => [800, 800, 800, 650, 400]
                .into_iter()
                .map(|points| Bureau::Scored {
                    score: Score(points),
                })
                .chain([Bureau::NoRecord])
                .map(|answer| system(External::RecordScore(id, score(answer))))
                .collect(),
            Request::AskUnderwriter(id) => {
                [Decision::Approve, Decision::Approve, Decision::Decline]
                    .into_iter()
                    .map(|decision| Call {
                        actor: Actor::Underwriter(UNDERWRITER),
                        routed: External::Decide(
                            id,
                            Decide {
                                by: UNDERWRITER,
                                decision,
                                today: Day(3),
                                wait: WAIT,
                            },
                        ),
                    })
                    .collect()
            }
            // The clock wakes the application on its due day, when nothing expires, or after.
            Request::WakeOn(id, due) => [due.0, due.0, due.0, due.0.saturating_add(1)]
                .into_iter()
                .map(|number| system(External::Expire(id, Expire { today: Day(number) })))
                .collect(),
            Request::TellApplicant(..) | Request::PayOut(..) | Request::TellBorrower(..) => {
                Vec::new()
            }
        }
    }

    fn kind(routed: &External) -> &'static str {
        match routed {
            External::Register(..) => "Register",
            External::Apply(..) => "Apply",
            External::RecordKyc(..) => "RecordKyc",
            External::RecordScore(..) => "RecordScore",
            External::Decide(..) => "Decide",
            External::AcceptOffer(..) => "AcceptOffer",
            External::Expire(..) => "Expire",
            External::Repay(..) => "Repay",
            External::Adjust(..) => "Adjust",
        }
    }
}
