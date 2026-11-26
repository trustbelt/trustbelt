//! The world: what a command of the lender needs that no sender says and no fact gives. The day
//! it is, the limits of the lender's credit policy today, and how long each party has to answer.
//!
//! A borrower names the amount they ask for, never the most the lender lends; a controller takes
//! what the sender says from the request, and the rest from here. So no method of the application
//! takes one of these as a parameter.

use lender_domain::value_objects::{Day, Days, Paise, Score};
use vstd::prelude::*;

verus! {

/// What the lender reads of the world when a command is said: a named method for each field of a
/// command that comes neither from its sender nor from the facts. It has no condition: it is the
/// world, and whatever it says is what the command carries.
pub trait LenderWorld {
    /// The day it is: `today` of every command that reads it.
    fn today(&self) -> Day;

    /// The most the lender lends on one application: `maximum` of `Apply`.
    fn maximum(&self) -> Paise;

    /// The score from which the lender offers at once: `offer_from` of `RecordScore`.
    fn offer_from(&self) -> Score;

    /// The score from which an underwriter decides; below it the application is declined:
    /// `refer_from` of `RecordScore`.
    fn refer_from(&self) -> Score;

    /// How long the KYC provider has to answer a new application: `wait` of `Apply`.
    fn kyc_wait(&self) -> Days;

    /// How long the next party has once the KYC provider answered, the bureau or the applicant who
    /// sends their documents again: `wait` of `RecordKyc`.
    fn wait_after_kyc(&self) -> Days;

    /// How long the next party has once the bureau answered, the applicant with an offer or an
    /// underwriter: `wait` of `RecordScore`.
    fn wait_after_score(&self) -> Days;

    /// How long the applicant has to accept an offer an underwriter approved: `wait` of `Decide`.
    fn acceptance_wait(&self) -> Days;
}

/// The world in memory: each answer is a field, which a test sets.
pub struct WorldInMemory {
    pub today: Day,
    pub maximum: Paise,
    pub offer_from: Score,
    pub refer_from: Score,
    pub kyc_wait: Days,
    pub wait_after_kyc: Days,
    pub wait_after_score: Days,
    pub acceptance_wait: Days,
}

impl LenderWorld for WorldInMemory {
    fn today(&self) -> Day {
        self.today
    }

    fn maximum(&self) -> Paise {
        self.maximum
    }

    fn offer_from(&self) -> Score {
        self.offer_from
    }

    fn refer_from(&self) -> Score {
        self.refer_from
    }

    fn kyc_wait(&self) -> Days {
        self.kyc_wait
    }

    fn wait_after_kyc(&self) -> Days {
        self.wait_after_kyc
    }

    fn wait_after_score(&self) -> Days {
        self.wait_after_score
    }

    fn acceptance_wait(&self) -> Days {
        self.acceptance_wait
    }
}

} // verus!
