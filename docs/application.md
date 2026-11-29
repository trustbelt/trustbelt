<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs application`. -->

# application: The application layer: what connects the world to a domain, in plain Rust.

The application layer stands between the world and a domain. It takes what someone sent, turns it
into a command of the domain and sends it; it hands each request of the domain to the system that
carries it out; it shows a person what they may see. It decides nothing: what happens is the
domain's.

Only the domain is proved. An application is plain Rust: a crate Verus does not verify, which
depends on your domain crates and on whatever else it needs. It rests on Rust's types and on its
tests, and the domain is consistent given what the application passes in. The tool holds it to
one rule, `plain`: it implements no trait of the frame and calls no block, so the domain is
written once, in the blocks.

## principle: The principle: the world reaches a domain through named methods.

The world reaches a domain through named methods that take values of the domain, as a domain
reaches a store through the named methods of its port. What the domain requires of the world
stands in those signatures.

- **A command** is sent by what its sender said. The fields read of the world (the day, a limit of
  a policy) come from the application, never from the sender. The facts are read by the unit of
  work that carries the command out, so the application never answers `Untrue`. A command sent
  again by the same actor saying the same gets the reply it got, whatever the day is now.
- **A request** of the domain is handed to the system that carries it out. The application says
  which answer answers which request, with the request's key in it, never the key a system says.
- **A read** shows a person what they may see of what is stored.

Who a sender is, the adapter establishes: a signed token, a session, a key given to a system. The
application takes the actor as a value of the domain and checks nothing more than the domain's
permit.

## skeleton: The skeleton in `trustbelt-application`: `Said`, `send`, `send_answer`, delivery.

`trustbelt-application` holds what every application shares, in plain Rust. Use it, replace a
piece, or write your own: nothing in the frame or the tool asks for it.

| Piece | What it does |
|---|---|
| `Said` | what an actor says of an external command, a trait you implement for each command: `says` (the key and the fields that are the sender's), `unread` (the command with nothing read), `complete` (the command with its facts read on the unit of work, by `ReadsFacts::read_facts`, which the block writes) |
| `send` | an identifier kept for the outbox is refused (`ReservedForAnswers`); the same actor saying the same under a kept identifier gets the reply kept; anything else under it is `IdentifierTaken`; a new command is completed on its unit of work and carried out; after a conflict it is sent again, its facts read again, up to `tries` times |
| `send_answer` | the answer to the request at a place, by what was said: `NoRequest` where none stands there, `NotAnAnswer` where what was said does not answer it; otherwise sent under `CommandId::Answer` of the place. An answer the domain rejected, or decided as nothing, is told and not kept, so the request stays open |
| `Outside` | your side of every system outside and of the clock: `hand` gives a request at a place to the outside and says what it did (`Asked`: answered at once, taken, not now), and `sends_later` names who sends a command the domain put off |
| `deliver_at` | delivers the entry at a place, delivered before or not |
| `deliver_next` | delivers one entry not delivered, which the store chooses; `Idle` when there is none |
| `give_up` | marks an entry delivered though nothing answered it |

## decided: What sending gives: `Decided`, one of three outcomes, each by its name.

What `send`, `send_answer` and the store's `execute`, `answer` and `send_later` give is
`Result<Decided, Unavailable>`: `Err` where the domain was not asked (`trustbelt docs application adapter`), and
otherwise what the domain decided, one of three outcomes, each by its name:

| `Decided` | When | What is written |
|---|---|---|
| `Rejected(rejection)` | the frame's `carry` gave `Err(rejection)`: the command's own error by its name with what it carries, or the frame's `NotFound`, `AlreadyExists`, `ChainRejected` | the outcome alone; for an answer, nothing |
| `Nothing { awaited }` | `carry` gave `Ok(work)` with `work.happened` empty: the command's own step decided nothing, and the context is as it was (the frame's `lemma_nothing_happened`) | the outcome alone; for an answer, nothing |
| `Happened { awaited }` | at least one event | the whole chain and the outcome, in one write |

`awaited` is what the sender still waits for in the context the chain left. `decided.reply()`
gives the domain's `Reply` back, which does not tell `Nothing` from `Happened`.

```rust
match lending.accept_offer(id, actor, application, by) {
    Ok(Decided::Rejected(rejection)) => tell_rejected(rejection),
    Ok(Decided::Nothing { awaited }) => tell_unchanged(awaited),
    Ok(Decided::Happened { awaited }) => tell_done(awaited),
    Err(unavailable) => tell_unavailable(unavailable),
}
```

## delivery: What one step of delivery gives, and when delivery runs.

What one step of delivery gives:

| Outcome | When | What is written |
|---|---|---|
| `Idle` | nothing to deliver | nothing |
| `AlreadyAnswered { place }` | an answer to the request is kept already, whoever brought it | the request is marked delivered; the outside is not handed it |
| `NotNow { place }` | the outside could not take it now | nothing: it stays undelivered |
| `Taken { place }` | the outside took it | it is marked delivered; an answer, if any, comes later through `send_answer` |
| `Answered { place, outcome }` | the outside answered at once | the answer is sent; the request is marked delivered where it was carried out (kept or told) or one came first (`IdentifierTaken`), and stays undelivered on any other failure |
| `Sent { place, outcome }` | a command the domain put off | it is sent as the domain issued it, under `CommandId::Later` of its place, and marked delivered where it was carried out |

Delivery is at least once: a system may be handed the same request again, and the answer sent to
one place twice is one command, by its identifier. When delivery runs, which entry it takes and
which worker takes it are yours: a loop, a timer, a worker per queue.

## written: An application, written: one command and one answer, from a lender.

One command and one answer, from a lender. The borrower says the application and who accepts;
the day is read of the world; whether they have a loan open and whether the book has room are
facts the unit of work reads. A method takes the number the actor chose and sends it as
`CommandId::Sent`, so no adapter can hand in an identifier kept for the outbox. A clock that wakes
an application before its due day is told `Decided::Nothing`, and nothing is kept: the place stays
open for the wake-up that acts.

### said: What the borrower says when they accept an offer: the command as it was said.

```rust
use trustbelt_application::application::{Said, send, send_answer};
use trustbelt_application::store::{CommandId, Outcome, Outgoing, Place, Store, Tries, Unavailable};
use trustbelt_domain::work::{ReadsFacts, Working};

/// What a borrower says when they accept an offer; the day is read of the world.
#[derive(Clone, Copy, Debug)]
pub struct Accepting {
    pub application: ApplicationId,
    pub by: PersonId,
    pub today: Day,
}

impl Accepting {
    /// The command as it was said: the facts (whether a loan is open, whether the book has room)
    /// as they come until the unit of work reads them.
    fn said(&self) -> AcceptOffer {
        AcceptOffer { by: self.by, today: self.today, open_loans: OpenLoans::HasNone,
                      room: BookRoom::HasRoom }
    }
}

impl<W: Working<Context = Lender> + ReadsFacts<AcceptOffer>> Said<W> for Accepting {
    fn says(&self, routed: &External) -> bool {
        matches!(*routed, External::AcceptOffer(application, command)
            if application == self.application && command.by == self.by)
    }

    fn unread(&self) -> External {
        External::AcceptOffer(self.application, self.said())
    }

    fn complete(&self, working: &mut W) -> External {
        External::AcceptOffer(self.application, working.read_facts(&self.application, self.said()))
    }
}
```

### methods: The methods of the application: a borrower accepts, and the clock wakes.

```rust
impl<S: Store<Working = LenderWorking<R>>, R: LenderPort> Lending<S> {
    /// A borrower accepts an offer, under the number they chose for the message.
    pub fn accept_offer(&mut self, id: u128, actor: Actor, application: ApplicationId,
                        by: PersonId) -> Outcome<S::Working> {
        let said = Accepting { application, by, today: self.world.today() };
        send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries)
    }

    /// The clock wakes the application whose request stands at `place`. The application is the
    /// one the request names, never one the clock says.
    pub fn woken(&mut self, place: Place, actor: Actor) -> Outcome<S::Working> {
        let application = match self.store.entry(place) {
            Some(Outgoing::Request(Request::WakeOn(application, _))) => application,
            Some(Outgoing::Request(_)) => return Err(Unavailable::NotAnAnswer),
            Some(Outgoing::Later(..)) | None => return Err(Unavailable::NoRequest),
        };
        let said = Expiring { application, today: self.world.today() };
        send_answer(&mut self.store, place, &actor, &said, self.tries)
    }
}
```

## adapter: An adapter, and every outcome it matches by name.

An adapter takes something in its own form (a request over a network, a line typed at a command
line, a message off a queue), establishes who sent it, calls one method of the application with
values of the domain, and turns what comes back into its own form. Match every outcome by name,
with no wildcard arm, so that a new outcome fails the build there and not in front of a user:

| Outcome | What it means |
|---|---|
| `Decided::Happened { awaited }` | carried out, and something happened; what the sender now waits for, if anything |
| `Decided::Nothing { awaited }` | carried out, and the domain decided nothing: nothing changed |
| `Decided::Rejected(..)` | the domain decided not to, and why; nothing changed, and the same message sent again is told the same |
| `Conflict` | others kept changing what it read; send the same message again, under the same identifier |
| `NotPermitted` | this sender may not send it |
| `IdentifierTaken` | the identifier names another message, or the same from another sender |
| `NoRequest`, `NotAnAnswer` | an answer to a place that holds no request, or another request |
| `Untrue`, `ReservedForAnswers` | never through `send`: it reads the facts itself, and an application sends under `CommandId::Sent` alone |
| the six of `Delivery` | `trustbelt docs application delivery` |

## joined: An application of a domain of several contexts: one joined context, sent to as one.

A domain tied and joined (`trustbelt docs blocks several`) is one bounded context to an
application: it sends a command of any context to the joined context, through its enums,
`HireExternal::Bookings(bookings::External::Ask(id, ask)).into_joined()`, with its actor
`HireActor::Bookings(..).into_joined()`. A command that crosses is one unit of work: the
member's reward is written with the collection, or neither. A fact a tie states (that the member
asking joined) is read from the members' store by the unit of work, as any fact: the application
never answers it. What comes back is the joined context's: `HireEvent::from_joined(..)` reads
whose event each is, and a rejection names the context it came from.

A context with a command whose fact a tie states is never sent to alone: its working set is not
`Whole`, and `execute`, `answer`, `send` and the reference store refuse it at compile time.

## unbuilt: What is not built around a domain.

- The blocks of an application (entry, call out, read): an application is written by hand, as
  `trustbelt docs application written` shows, and `trustbelt new` writes none.
- Real adapters: a database, HTTP, a queue. Only the references in memory are built.
- The frame's code is synchronous: an asynchronous driver wraps it, calling it from a blocking task
  or behind a lock.
- A reply kept is kept for ever: nothing forgets one.
- A read of a list in pages, sums, reports: a read is written by hand over what is stored.
- The words of a rejection: the domain gives each rejection by its name with what it carries
  (`Rejection::Repay(RepayError::MoreThanOwed { owed })`), and what a person is told of each is
  written by hand in the adapter.
