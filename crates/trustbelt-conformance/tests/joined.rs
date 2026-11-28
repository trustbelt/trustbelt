//! The conformance run on two bounded contexts joined into one, the frame's smallest pair
//! (`trustbelt_domain::example`): the reference store against itself, and against a store that
//! drops what happened, which a command that crosses into the other context writes twice of.

use proptest::prelude::Just;
use proptest::prop_oneof;
use proptest::strategy::{BoxedStrategy, Strategy};
use trustbelt_application::memory::Memory;
use trustbelt_application::store::Tries;
use trustbelt_conformance::model::{Call, Model, Unreachable};
use trustbelt_conformance::port::{Dropping, Write};
use trustbelt_conformance::run::{Settings, run};
use trustbelt_domain::both::Either;
use trustbelt_domain::example::{
    Ask, Booking, Bookings, BookingsEvent, BookingsExternal, BookingsRejection, Member, Members,
    MembersEvent, MembersExternal, MembersRejection, Membership, Nothing, Shop, ShopWorking,
    Someone,
};
use trustbelt_domain::pair::BothPort;

type External = Either<BookingsExternal, MembersExternal>;
type Actor = Either<Someone, Someone>;

/// The pair's model for the conformance run.
struct JoinedModel;

fn reference() -> Memory<ShopWorking> {
    Memory::new()
}

/// Mostly the actor who may send the command, sometimes another of either context.
fn actor(right: Actor) -> impl Strategy<Value = Actor> {
    prop_oneof![
        6 => Just(right),
        1 => Just(Either::Left(Someone::Customer)),
        1 => Just(Either::Left(Someone::Staff)),
        1 => Just(Either::Right(Someone::Customer)),
    ]
}

fn membership() -> impl Strategy<Value = Membership> {
    prop_oneof![Just(Membership::Member), Just(Membership::NotMember)]
}

impl Model for JoinedModel {
    type Context = Shop;
    type Working = ShopWorking;
    type External = External;
    type Actor = Actor;
    type DomainEvent = Either<BookingsEvent, MembersEvent>;
    type Request = Either<Nothing, Nothing>;
    type Rejection = Either<BookingsRejection, MembersRejection>;
    type Waiting = Either<Nothing, Nothing>;
    type Seen = (Booking, Member);
    type Plan = ();

    const TRIES: Tries = Tries { count: 2 };

    const ACTORS: &'static [Actor] = &[
        Either::Left(Someone::Customer),
        Either::Left(Someone::Staff),
        Either::Right(Someone::Staff),
    ];

    const KINDS: &'static [&'static str] = &["Ask", "Collect", "Join"];

    const UNREACHABLE: &'static [Unreachable] = &[];

    fn reference() -> Memory<ShopWorking> {
        reference()
    }

    fn seen(held: &BothPort<Bookings, Members>) -> (Booking, Member) {
        (held.left.booking, held.right.member)
    }

    fn plan() {}

    fn draw((): &()) -> BoxedStrategy<Call<Actor, External>> {
        prop_oneof![
            2 => (membership(), actor(Either::Left(Someone::Customer))).prop_map(
                |(membership, actor)| Call {
                    actor,
                    routed: Either::Left(BookingsExternal::Ask(Ask { membership })),
                }
            ),
            2 => actor(Either::Left(Someone::Staff)).prop_map(|actor| Call {
                actor,
                routed: Either::Left(BookingsExternal::Collect),
            }),
            1 => actor(Either::Right(Someone::Staff)).prop_map(|actor| Call {
                actor,
                routed: Either::Right(MembersExternal::Join),
            }),
        ]
        .boxed()
    }

    fn planned((): &mut (), _: &Call<Actor, External>) {}

    fn answers(request: &Either<Nothing, Nothing>) -> Vec<Call<Actor, External>> {
        match request {
            Either::Left(Nothing) | Either::Right(Nothing) => Vec::new(),
        }
    }

    fn kind(routed: &External) -> &'static str {
        match routed {
            Either::Left(BookingsExternal::Ask(_)) => "Ask",
            Either::Left(BookingsExternal::Collect) => "Collect",
            Either::Right(MembersExternal::Join) => "Join",
        }
    }
}

fn settings() -> Settings {
    Settings {
        seeds: 0..4,
        cases: 64,
        length: 1..=20,
    }
}

#[test]
fn memory_conforms_to_itself() {
    if let Err(failure) = run::<JoinedModel, _>(&settings(), reference) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}

#[test]
fn a_dropped_event_is_caught() {
    match run::<JoinedModel, _>(&settings(), || Dropping::new(reference(), Write::Event)) {
        Ok(_) => panic!("a store that drops what happened passed the run"),
        Err(failure) => assert!(
            failure.message.contains("the journals differ"),
            "{}",
            failure.message
        ),
    }
}
