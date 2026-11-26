//! `execute` over a store that misbehaves on purpose: what it does after a conflict, and when the
//! bounded context changed in between.

use lender_conformance::{LenderModel, pan, reference};
use lender_domain::context::{Actor, Awaited, External, LenderInMemory, LenderWorking, Rejection};
use lender_domain::facts::PanUse;
use lender_domain::person::{Person, Register, RegisteredPerson};
use lender_domain::value_objects::PersonId;
use trustbelt_application::memory::Memory;
use trustbelt_application::store::{CommandId, Decided, Unavailable};
use trustbelt_conformance::model::Model;
use trustbelt_conformance::port::{self, Between, Inspect, Misbehaving, Under};

type Store = Misbehaving<Memory<LenderWorking<LenderInMemory>>>;

fn register(person: u64, number: u128, taken: PanUse) -> External {
    External::Register(
        PersonId(person),
        Register {
            pan: pan(number),
            taken,
        },
    )
}

fn send(
    store: &mut Store,
    number: u64,
    routed: External,
) -> Result<Decided<Rejection, Awaited>, Unavailable> {
    port::send(
        store,
        CommandId::Sent(u128::from(number)),
        &Actor::System,
        &routed,
        LenderModel::TRIES,
    )
}

fn person(store: &Store, number: u64) -> Option<Person> {
    store.store.held.people.get(&PersonId(number)).copied()
}

fn journal(store: &Store) -> usize {
    let mut count = 0;
    store.journal(&mut |_| count += 1);
    count
}

/// Arms the store to register `person` with the PAN `number` between the opening of the unit of
/// work and its commit, as another writer would.
fn another_writer_registers(store: &mut Store, person: u64, number: u128) {
    store.between(Between {
        under: Under::Command(CommandId::Sent(100)),
        actor: Actor::System,
        routed: register(person, number, PanUse::Free),
        tries: LenderModel::TRIES,
    });
}

/// Every unit of work the store handed out ended.
fn all_ended(store: &Store) {
    assert_eq!(
        store.left_open(),
        0,
        "a unit of work was left open: it must end in `commit`, `reject` or `abandon`"
    );
}

/// Arms the store so that another writer carries `routed` out under the identifier `number`, as
/// `actor`, between the first attempt's `open` and its write, and fails that write; every later
/// write fails too, so a conflict would be answered if the repeat did not read the reply.
fn another_writer_sends_under(store: &mut Store, number: u64, actor: Actor, routed: External) {
    store.between(Between {
        under: Under::Command(CommandId::Sent(u128::from(number))),
        actor,
        routed,
        tries: LenderModel::TRIES,
    });
    store.conflicting(LenderModel::TRIES.count + 1);
}

#[test]
fn after_a_conflict_the_command_is_carried_out_again() {
    let mut store = Misbehaving::new(reference());
    store.conflicting(1);
    assert_eq!(
        send(&mut store, 1, register(1, 5, PanUse::Free)),
        Ok(Decided::Happened { awaited: None })
    );
    assert_eq!(store.writes(), 2);
    assert!(
        matches!(person(&store, 1), Some(Person::Registered(RegisteredPerson { pan: given })) if given == pan(5))
    );
    assert_eq!(journal(&store), 1, "registered once");
}

#[test]
fn when_the_context_changed_so_that_the_facts_are_untrue_the_answer_is_untrue_and_nothing_is_written()
 {
    let mut store = Misbehaving::new(reference());
    another_writer_registers(&mut store, 2, 5);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(
        answer,
        Err(Unavailable::Untrue),
        "the PAN was free at the first try and taken at the repeat"
    );
    assert_eq!(
        store.writes(),
        1,
        "the facts are checked before the second write"
    );
    assert_eq!(
        store.calm(),
        Some(Ok(Decided::Happened { awaited: None })),
        "the other writer registered"
    );
    assert!(person(&store, 2).is_some());
    assert!(
        person(&store, 1).is_none(),
        "nothing of the command was written"
    );
    assert_eq!(
        journal(&store),
        1,
        "only the other writer's registration happened"
    );
    assert_eq!(
        port::decided(&mut store, CommandId::Sent(1)),
        None,
        "no reply was recorded"
    );
}

#[test]
fn when_the_context_changed_the_repeat_decides_on_what_is_then_stored() {
    let mut store = Misbehaving::new(reference());
    another_writer_registers(&mut store, 1, 6);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(
        answer,
        Ok(Decided::Rejected(Rejection::AlreadyExists)),
        "the person was registered in between, so the repeat is rejected"
    );
    assert_eq!(store.writes(), 2);
    assert!(
        matches!(person(&store, 1), Some(Person::Registered(RegisteredPerson { pan: given })) if given == pan(6))
    );
    assert_eq!(
        port::decided(&mut store, CommandId::Sent(1)),
        Some(Decided::Rejected(Rejection::AlreadyExists))
    );
}

#[test]
fn when_the_tries_run_out_the_answer_is_the_conflict_and_nothing_is_written() {
    let mut store = Misbehaving::new(reference());
    store.conflicting(LenderModel::TRIES.count + 1);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(answer, Err(Unavailable::Conflict));
    assert_eq!(store.writes(), u32::from(LenderModel::TRIES.count) + 1);
    assert!(person(&store, 1).is_none());
    assert_eq!(journal(&store), 0);
    assert_eq!(port::decided(&mut store, CommandId::Sent(1)), None);
}

#[test]
fn an_untrue_fact_at_the_first_try_is_turned_away_before_any_write() {
    let mut store = Misbehaving::new(reference());
    store.conflicting(1);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Taken));
    assert_eq!(answer, Err(Unavailable::Untrue));
    assert_eq!(store.writes(), 0);
    assert!(person(&store, 1).is_none());
    assert_eq!(port::decided(&mut store, CommandId::Sent(1)), None);
}

#[test]
fn a_unit_of_work_whose_facts_are_untrue_at_the_first_try_is_abandoned() {
    let mut store = Misbehaving::new(reference());
    let answer = send(&mut store, 1, register(1, 5, PanUse::Taken));
    assert_eq!(answer, Err(Unavailable::Untrue));
    assert_eq!(store.attempts(), 1);
    all_ended(&store);
}

#[test]
fn a_unit_of_work_whose_facts_became_untrue_at_a_repeat_is_abandoned() {
    let mut store = Misbehaving::new(reference());
    another_writer_registers(&mut store, 2, 5);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(answer, Err(Unavailable::Untrue));
    assert_eq!(
        store.attempts(),
        2,
        "the first attempt failed to write, the second was untrue"
    );
    all_ended(&store);
}

#[test]
fn a_reply_another_writer_stored_for_the_same_command_between_attempts_is_answered() {
    let mut store = Misbehaving::new(reference());
    let routed = register(1, 5, PanUse::Free);
    another_writer_sends_under(&mut store, 1, Actor::System, routed);
    let answer = send(&mut store, 1, routed);
    assert_eq!(
        answer,
        Ok(Decided::Happened { awaited: None }),
        "the repeat reads the reply the other writer stored, and is never `Conflict`"
    );
    assert_eq!(store.writes(), 1, "the repeat writes nothing");
    assert_eq!(store.attempts(), 2);
    assert_eq!(store.calm(), Some(Ok(Decided::Happened { awaited: None })));
    assert_eq!(journal(&store), 1, "registered once, by the other writer");
    all_ended(&store);
}

#[test]
fn a_reply_another_writer_stored_for_another_command_between_attempts_takes_the_identifier() {
    let mut store = Misbehaving::new(reference());
    another_writer_sends_under(&mut store, 1, Actor::System, register(2, 6, PanUse::Free));
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(
        answer,
        Err(Unavailable::IdentifierTaken),
        "the repeat reads the other command's reply under the identifier, and is never `Conflict`"
    );
    assert_eq!(store.writes(), 1);
    assert_eq!(store.calm(), Some(Ok(Decided::Happened { awaited: None })));
    assert!(
        person(&store, 1).is_none(),
        "nothing of the command was written"
    );
    assert!(person(&store, 2).is_some());
    let kept = port::replied(&mut store, CommandId::Sent(1)).unwrap();
    assert_eq!(
        kept.routed,
        register(2, 6, PanUse::Free),
        "the other writer's command is kept"
    );
    all_ended(&store);
}

#[test]
fn a_reply_another_actor_stored_between_attempts_takes_the_identifier() {
    let mut store = Misbehaving::new(reference());
    let apply = lender_conformance::applying(1, 1);
    another_writer_sends_under(&mut store, 1, Actor::Borrower(PersonId(1)), apply);
    let answer = send(&mut store, 1, register(1, 5, PanUse::Free));
    assert_eq!(answer, Err(Unavailable::IdentifierTaken));
    let kept = port::replied(&mut store, CommandId::Sent(1)).unwrap();
    assert_eq!(kept.actor, Actor::Borrower(PersonId(1)));
    all_ended(&store);
}
