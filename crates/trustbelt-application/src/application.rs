//! The skeleton of an application: a command sent by what its sender said, the answer to a
//! request the same way, and one step of delivering the outbox. Plain Rust, nothing proved.
//!
//! An application does not have a command whole: a field `from facts` is a claim about the
//! context that only the unit of work can read, and fields such as the day come from the world.
//! And a command sent again under its identifier is compared whole, so a repeat whose fact or day
//! were read again would be refused instead of given the reply it got. `Said` and `send` close
//! both: what a sender said is compared, and the facts are read on the unit of work that carries
//! the command out.
//!
//! Delivery is by place (`deliver_at`); `deliver_next` takes one entry not delivered and delivers
//! it. Which entry, which worker among several and when are the caller's: a loop, a timer, a
//! worker that waits for new entries.

use crate::store::{
    CommandId, Conflict, DecidedOf, Opened, Outcome, Outgoing, Place, Store, Tries, Unavailable,
    attempt, send_later,
};
use trustbelt_domain::policy::Deferral;
use trustbelt_domain::work::{ActorOf, ExternalOf, RequestOf, Working};

/// What an actor says of an external command: the part of it that is the sender's, its key and the
/// fields it chose, and what completes it, the fields the application read of the world and the
/// facts the unit of work reads. A command sent again under its identifier is the same command when
/// it says the same, whatever its other fields hold.
pub trait Said<W: Working> {
    /// Whether a command carries what the sender said: its key and the fields that are the
    /// sender's, whatever its other fields hold.
    fn says(&self, routed: &ExternalOf<W>) -> bool;

    /// The command with nothing read: what the sender said and the fields read of the world, its
    /// facts as they come. Used where nothing is read (the identifier is taken, the actor may not
    /// send it) and to ask what a command of this kind answers, which does not depend on its facts.
    fn unread(&self) -> ExternalOf<W>;

    /// The command with its facts read on what the unit of work was opened on, so that they are
    /// true of it: `ReadsFacts::read_facts` of the working set, which `bounded_context!` writes,
    /// for a command with a fact, and `unread` for one with none.
    fn complete(&self, working: &mut W) -> ExternalOf<W>;
}

/// Sends a command by what its sender said: the command kept under the identifier, or the
/// command its facts read on the unit of work make true, carried out as `execute` carries one out.
///
/// An identifier kept for the outbox is refused (`ReservedForAnswers`). A command kept under the
/// identifier from the same actor that says the same is the command sent again: it gets its reply,
/// if the actor may still send it. Under any other reply kept the identifier is taken. With no
/// reply kept the facts are read on the unit of work, so `Untrue` is never answered. After a
/// conflict the command is sent again from what is then stored, its facts read again, up to
/// `tries` times.
pub fn send<S: Store, C: Said<S::Working>>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> Outcome<S::Working> {
    match id {
        CommandId::Sent(_) => send_out(store, id, actor, said, tries),
        CommandId::Answer(_) | CommandId::Later(_) => Err(Unavailable::ReservedForAnswers),
    }
}

/// Sends the answer to the request at a place of the outbox by what its sender said, under the
/// identifier that follows from the place (`CommandId::Answer`): `answer` with a command said, not
/// whole. A place that holds no request is refused (`NoRequest`), and so is what does not answer
/// the request there (`NotAnAnswer`). An answer the domain rejected, or decided as nothing, is told
/// and not kept, so the request stays open for a later answer (`store::attempt`).
pub fn send_answer<S: Store, C: Said<S::Working>>(
    store: &mut S,
    place: Place,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> Outcome<S::Working> {
    match store.entry(place) {
        Some(Outgoing::Request(request)) => {
            if S::Working::answering(&request, &said.unread()) {
                send_out(store, CommandId::Answer(place), actor, said, tries)
            } else {
                Err(Unavailable::NotAnAnswer)
            }
        }
        Some(Outgoing::Later(..)) | None => Err(Unavailable::NoRequest),
    }
}

/// The body `send` and `send_answer` share, once the identifier may be used.
fn send_out<S: Store, C: Said<S::Working>>(
    store: &mut S,
    id: CommandId,
    actor: &ActorOf<S::Working>,
    said: &C,
    tries: Tries,
) -> Outcome<S::Working> {
    let mut left = tries.count;
    loop {
        let mut working = match store.open(id) {
            Opened::Replied(kept) => {
                // The command sent again is the command kept when the same actor says the same.
                let again = S::Working::same_actor(&kept.actor, actor) && said.says(&kept.routed);
                let routed = if again { kept.routed } else { said.unread() };
                return if !S::Working::permits(actor, &routed) {
                    Err(Unavailable::NotPermitted)
                } else if again {
                    Ok(kept.decided)
                } else {
                    Err(Unavailable::IdentifierTaken)
                };
            }
            Opened::Working(working) => working,
        };
        // The facts, read on what the unit of work was opened on: the command is true of it, what
        // `attempt` asks of it.
        let routed = said.complete(&mut working);
        if !S::Working::permits(actor, &routed) {
            store.abandon(working);
            return Err(Unavailable::NotPermitted);
        }
        match attempt(store, id, actor, &routed, working) {
            Ok(decided) => return Ok(decided),
            Err(Conflict) if left == 0 => return Err(Unavailable::Conflict),
            Err(Conflict) => left -= 1,
        }
    }
}

/// What the outside did with a request handed to it.
#[derive(Clone, Copy, Debug)]
pub enum Asked<Actor, Answer> {
    /// It answered at once: who answers, and what they say.
    Answered { by: Actor, said: Answer },
    /// It took the request. Nothing comes back, or the answer comes later, sent in answer to this
    /// place.
    Taken,
    /// It could not take it now. The entry stays undelivered and is handed over again.
    NotNow,
}

/// What carries the outbox of a bounded context out: the application's side of every system
/// outside and of the clock, and who sends the commands the domain puts off.
///
/// Its author answers for which request an answer is: an answer `hand` gives at once is the answer
/// to the request handed, with the request's own key in it, never the key the system says.
/// Delivery is at least once, so a request may be handed again; the place names it, and an answer
/// sent to one place twice is one command, by its identifier.
pub trait Outside<W: Working> {
    /// What an answer from the outside says.
    type Answer: Said<W>;

    /// Hands the request at this place of the outbox to the outside.
    fn hand(&mut self, place: Place, request: &RequestOf<W>) -> Asked<ActorOf<W>, Self::Answer>;

    /// The actor who sends a command the domain put off, as `deliver_at` sends it: one the
    /// context permits to send it, such as its own system.
    fn sends_later(&mut self, place: Place, command: &ExternalOf<W>, why: Deferral) -> ActorOf<W>;
}

/// What one step of delivery did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery<Decided> {
    /// Nothing was delivered: no entry is undelivered (`deliver_next`), or none stands at the
    /// place (`deliver_at`).
    Idle,
    /// An answer to the request at this place was kept already, whoever brought it: the request
    /// was marked delivered, and the outside was not handed it.
    AlreadyAnswered { place: Place },
    /// The outside could not take the request at this place now; it stays undelivered.
    NotNow { place: Place },
    /// The outside took the request at this place, and it was marked delivered.
    Taken { place: Place },
    /// The outside answered the request at this place at once, and this is what sending the
    /// answer gave. The request was marked delivered where the answer was carried out (`Ok`,
    /// kept or told) or one came before it (`IdentifierTaken`); it stays undelivered on any other
    /// failure.
    Answered {
        place: Place,
        outcome: Result<Decided, Unavailable>,
    },
    /// The command put off at this place was sent, and this is what it gave. It was marked
    /// delivered where it was carried out (`Ok`) or its identifier was taken; it stays undelivered
    /// on any other failure.
    Sent {
        place: Place,
        outcome: Result<Decided, Unavailable>,
    },
}

/// Whether an outcome leaves the entry it came from done: carried out, or carried out before.
fn done<R>(outcome: &Result<R, Unavailable>) -> bool {
    match outcome {
        Ok(_) | Err(Unavailable::IdentifierTaken) => true,
        Err(
            Unavailable::Conflict
            | Unavailable::NotPermitted
            | Unavailable::Untrue
            | Unavailable::ReservedForAnswers
            | Unavailable::NoRequest
            | Unavailable::NotAnAnswer,
        ) => false,
    }
}

/// Delivers the entry at a place of the outbox, delivered or not: delivery is at least once, and
/// which place and when is the caller's.
///
/// - Nothing at the place: `Idle`, and nothing is written.
/// - A request whose answer was kept already, whoever brought it: marked delivered, not handed
///   (`AlreadyAnswered`).
/// - Any other request is handed to the outside: not now, nothing is written; taken, it is marked
///   delivered; answered at once, the answer is sent (`send_answer`), and the request marked
///   delivered where that was done.
/// - A command put off is sent as the domain issued it, by the actor `Outside::sends_later` names,
///   under `CommandId::Later` of its place (`send_later`), and marked delivered where that was
///   done. An author who sends it otherwise writes their own step.
pub fn deliver_at<S: Store, O: Outside<S::Working>>(
    store: &mut S,
    outside: &mut O,
    place: Place,
    tries: Tries,
) -> Delivery<DecidedOf<S::Working>> {
    match store.entry(place) {
        None => Delivery::Idle,
        Some(Outgoing::Later(command, why)) => {
            let actor = outside.sends_later(place, &command, why);
            let outcome = send_later(store, place, &actor, tries);
            if done(&outcome) {
                store.deliver(place);
            }
            Delivery::Sent { place, outcome }
        }
        Some(Outgoing::Request(request)) => {
            if store.replied(CommandId::Answer(place)).is_some() {
                store.deliver(place);
                return Delivery::AlreadyAnswered { place };
            }
            match outside.hand(place, &request) {
                Asked::NotNow => Delivery::NotNow { place },
                Asked::Taken => {
                    store.deliver(place);
                    Delivery::Taken { place }
                }
                Asked::Answered { by, said } => {
                    let outcome = send_answer(store, place, &by, &said, tries);
                    if done(&outcome) {
                        store.deliver(place);
                    }
                    Delivery::Answered { place, outcome }
                }
            }
        }
    }
}

/// One step of delivery: one entry not delivered, which the store chooses (`Store::undelivered`),
/// delivered as `deliver_at` delivers it; `Idle` when every entry was delivered.
pub fn deliver_next<S: Store, O: Outside<S::Working>>(
    store: &mut S,
    outside: &mut O,
    tries: Tries,
) -> Delivery<DecidedOf<S::Working>> {
    match store.undelivered() {
        Some(place) => deliver_at(store, outside, place, tries),
        None => Delivery::Idle,
    }
}

/// Marks the entry at a place delivered though nothing answered it, for a caller that decided it
/// will never pass: a system that will never take a request is the case it is for.
pub fn give_up<S: Store>(store: &mut S, place: Place) {
    store.deliver(place);
}
