//! What a run made happen, and the check that everything that must happen did.

use crate::model::Model;
use std::collections::BTreeMap;

/// The names of what every run must make happen, whatever the domain.
pub const ALWAYS: &[&str] = &[
    REJECTED,
    TURNED_AWAY_NOT_PERMITTED,
    TURNED_AWAY_UNTRUE,
    TURNED_AWAY_CONFLICT,
    TURNED_AWAY_TAKEN,
    TURNED_AWAY_RESERVED,
    TURNED_AWAY_NO_REQUEST,
    TURNED_AWAY_NOT_AN_ANSWER,
    REPEATED,
    UNTRUE_ON_A_REPEAT,
    DELIVERED,
    DELIVERED_BEYOND,
    ANSWERED,
    ANSWERED_AGAIN,
    SENT_AGAIN,
    REUSED,
    SENT_BY_ANOTHER_ACTOR,
    TAKEN_FROM_ANOTHER_ACTOR,
    REPLY_STORED_BETWEEN,
    TAKEN_BETWEEN,
];

/// A command was carried out for the first time and rejected, whatever its reason: the reply
/// holds the context's `Rejection`, which the run compares with the reference's.
pub const REJECTED: &str = "rejected";
/// `execute` or `answer` answered `Unavailable::NotPermitted`.
pub const TURNED_AWAY_NOT_PERMITTED: &str = "turned away: not permitted";
/// `execute` or `answer` answered `Unavailable::Untrue`.
pub const TURNED_AWAY_UNTRUE: &str = "turned away: untrue";
/// `execute` or `answer` answered `Unavailable::Conflict`: the tries ran out.
pub const TURNED_AWAY_CONFLICT: &str = "turned away: conflict";
/// `execute` or `answer` answered `Unavailable::IdentifierTaken`.
pub const TURNED_AWAY_TAKEN: &str = "turned away: identifier taken";
/// `execute` answered `Unavailable::ReservedForAnswers`.
pub const TURNED_AWAY_RESERVED: &str = "turned away: reserved for answers";
/// `answer` answered `Unavailable::NoRequest`.
pub const TURNED_AWAY_NO_REQUEST: &str = "turned away: no request";
/// `answer` answered `Unavailable::NotAnAnswer`: the command does not answer the request.
pub const TURNED_AWAY_NOT_AN_ANSWER: &str = "turned away: not an answer";
/// A command was carried out again after a write failed: `open` was called more than once.
pub const REPEATED: &str = "repeated after a conflict";
/// The facts were true at the first try and untrue at a repeat.
pub const UNTRUE_ON_A_REPEAT: &str = "untrue on a repeat";
/// A request was delivered.
pub const DELIVERED: &str = "delivered";
/// A place at or past the end of the outbox was delivered.
pub const DELIVERED_BEYOND: &str = "delivered past the end";
/// A delivered request was answered for the first time.
pub const ANSWERED: &str = "answered";
/// An answer was sent again and got the reply it got the first time.
pub const ANSWERED_AGAIN: &str = "answer sent again got the first reply";
/// An identifier was sent again with the same command.
pub const SENT_AGAIN: &str = "sent again";
/// An identifier was sent again with another command.
pub const REUSED: &str = "identifier reused";
/// An identifier was sent again with the same command by another actor.
pub const SENT_BY_ANOTHER_ACTOR: &str = "sent again by another actor";
/// An identifier that holds one actor's reply was answered `IdentifierTaken` to another actor.
pub const TAKEN_FROM_ANOTHER_ACTOR: &str = "identifier taken: another actor";
/// Another writer stored the reply to the same command between two attempts, and the repeat
/// answered it.
pub const REPLY_STORED_BETWEEN: &str = "reply stored in between answered";
/// Another writer stored a reply under the same identifier for another command between two
/// attempts, and the repeat answered `IdentifierTaken`.
pub const TAKEN_BETWEEN: &str = "identifier taken in between";

/// The name of an external command of kind `kind` carried out.
pub fn carried(kind: &str) -> String {
    format!("carried out: {kind}")
}

/// How many times each thing happened over a run.
#[derive(Clone, Debug)]
pub struct Coverage {
    counts: BTreeMap<String, u64>,
}

impl Coverage {
    pub fn new() -> Self {
        Coverage {
            counts: BTreeMap::new(),
        }
    }

    /// Counts one more of `what`.
    pub fn saw(&mut self, what: &str) {
        *self.counts.entry(what.to_owned()).or_insert(0) += 1;
    }

    /// How many times `what` happened.
    pub fn count(&self, what: &str) -> u64 {
        self.counts.get(what).copied().unwrap_or(0)
    }

    /// Everything counted, by name.
    pub fn counts(&self) -> &BTreeMap<String, u64> {
        &self.counts
    }

    /// Adds what another run counted.
    pub fn add(&mut self, other: &Coverage) {
        for (what, count) in &other.counts {
            *self.counts.entry(what.clone()).or_insert(0) += count;
        }
    }

    /// Everything that must happen for the domain `M`, before excuses.
    pub fn expected<M: Model>() -> Vec<String> {
        let mut expected: Vec<String> = ALWAYS.iter().map(|name| (*name).to_owned()).collect();
        expected.extend(M::KINDS.iter().map(|kind| carried(kind)));
        expected
    }

    /// Fails with every line that is wrong: something that must happen and never did, an excuse
    /// for something that did happen, and an excuse that names nothing the run counts.
    pub fn check<M: Model>(&self) -> Result<(), Vec<String>> {
        let expected = Self::expected::<M>();
        let mut wrong = Vec::new();
        for what in &expected {
            let excused = M::UNREACHABLE.iter().find(|excuse| excuse.what == what);
            match (self.count(what), excused) {
                (0, None) => wrong.push(format!("never happened: {what}")),
                (0, Some(_)) => {}
                (count, Some(excuse)) => wrong.push(format!(
                    "listed as unreachable ({}) and happened {count} times: {what}",
                    excuse.why
                )),
                (_, None) => {}
            }
        }
        for what in self.counts.keys() {
            if !expected.iter().any(|named| named == what) {
                wrong.push(format!(
                    "happened and the model does not declare it: {what}"
                ));
            }
        }
        for excuse in M::UNREACHABLE {
            if !expected.iter().any(|what| what == excuse.what) {
                wrong.push(format!(
                    "excuse names nothing the run counts: {}",
                    excuse.what
                ));
            }
        }
        if wrong.is_empty() { Ok(()) } else { Err(wrong) }
    }
}
