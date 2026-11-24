//! The conformance run on the lender: `Memory` against itself, against each planted fault, and the
//! coverage over a fixed range of seeds.

use lender_conformance::{LenderModel, reference};
use trustbelt_conformance::port::{Dropping, Write};
use trustbelt_conformance::run::{Settings, run};

fn settings() -> Settings {
    Settings {
        seeds: 0..4,
        cases: 64,
        length: 1..=100,
    }
}

/// The fixed range of seeds the coverage is counted over: longer sequences, so that applications
/// go all the way to a posted loan and its repayment.
fn coverage() -> Settings {
    Settings {
        seeds: 0..8,
        cases: 64,
        length: 50..=200,
    }
}

#[test]
fn memory_conforms_to_itself() {
    if let Err(failure) = run::<LenderModel, _>(&settings(), reference) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}

#[test]
fn every_command_rejection_and_failure_happens_over_the_seeds() {
    let coverage = match run::<LenderModel, _>(&coverage(), reference) {
        Ok(coverage) => coverage,
        Err(failure) => panic!("seed {}: {}", failure.seed, failure.message),
    };
    if let Err(wrong) = coverage.check::<LenderModel>() {
        panic!("{}\ncounted: {:#?}", wrong.join("\n"), coverage.counts());
    }
}

/// The run must fail on a store that drops one write of this kind, and name one of the
/// differences it makes.
fn caught(write: Write, differences: &[&str]) {
    match run::<LenderModel, _>(&settings(), || Dropping::new(reference(), write)) {
        Ok(_) => panic!("a store that drops a write of kind {write:?} passed the run"),
        Err(failure) => assert!(
            differences
                .iter()
                .any(|difference| failure.message.contains(difference)),
            "expected one of {differences:?}, got: {}",
            failure.message
        ),
    }
}

#[test]
fn a_dropped_aggregate_is_caught() {
    caught(Write::Aggregate, &["the aggregates differ"]);
}

#[test]
fn a_dropped_event_is_caught() {
    caught(Write::Event, &["the journals differ"]);
}

#[test]
fn a_dropped_request_is_caught() {
    caught(
        Write::Request,
        &["the requests pending differ", "the outboxes differ"],
    );
}

#[test]
fn a_dropped_reply_is_caught() {
    caught(Write::Reply, &["the replies differ"]);
}
