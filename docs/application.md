# The application layer

The application layer stands between the world and a domain. It takes what someone sent, turns it
into a command of the domain and sends it; it hands each request of the domain to the system that
carries it out; it shows a person what they may see. It decides nothing: what happens is the
domain's. This page is for whoever writes an application crate or an adapter beside one.

What is built is a first slice. The frame's part, written once and proved, is
`crates/trustbelt-domain/src/application.rs`. One application is written by hand, on the lender
(`example/lender/application`, proved), and driven in memory as an adapter drives it
(`example/lender/controller`, plain Rust, with the tests). The blocks an application will be
written in are drawn from that slice later; none exists yet. Real adapters (a database, HTTP, a
queue, a command line) are not built for now, and how you make yours is not prescribed: only
references in memory are built, to prove and test against.

## The principle

The world reaches a domain through named methods that take values of the domain, as a domain
reaches a store through the named methods of its port. What the domain requires of the world
stands in those signatures, so nothing is passed that the domain did not ask for.

- **A command** is sent by what its sender said. The fields read of the world (the day, the
  lender's settings) come through a port of the application, never from the sender. The facts are
  read by the unit of work that carries the command out, on the context it was opened on, so the
  application never answers `Untrue`. A command sent again by the same actor saying the same gets
  the reply it got, whatever the day or the facts are now.
- **A request** of the domain is handed to the system that carries it out, through a named method
  for each request. The application says which answer answers which request, with the request's
  key in it. One step of delivery is a function your adapter calls when it chooses.
- **A read** is a formula over the bounded context that says what is shown and to whom, a port
  whose method ensures the formula, and a reference in memory proved equal to it. A read that is
  the store itself proves that it is fresh.

Who a sender is, the adapter establishes: a signed token, a session, a key given to a system. The
application takes the actor as a value of the domain and checks nothing more than the domain's
permit.

## The frame's part

Everything every application shares, in `application.rs`, proved once:

| Piece | What it promises |
|---|---|
| `Said` | what an actor says of an external command, a trait you implement for each command: `says` (the key and the fields that are the sender's), `completes` (that, with the fields read of the world, only the facts open), `complete` (the completion whose facts are read on the unit of work, true of the context it was opened on), `unread` (a completion with nothing read), and that every completion answers the same requests |
| `send` | an identifier kept for answers is refused (`ReservedForAnswers`) and nothing changes; otherwise `sent`: a command that says what was said is carried out as `store::execute` carries one out; the same actor saying the same under a kept identifier gets the command kept and its reply, if it may still send it; anything else under a kept identifier is `IdentifierTaken`; a new command is a completion of what was said; `Untrue` is never answered; after a conflict it is sent again, its facts read again, up to `tries` times, and a store that is alone never answers `Conflict` |
| `send_answer` | the answer to the request at a place of the outbox, by what was said (`answered`): a place that holds no request is refused (`NoRequest`), and so is what does not answer the request there by the domain's `answered by` (`NotAnAnswer`), each changing nothing; otherwise it is sent as `send` sends, under `CommandId::Answer` of the place |
| `Outside`, with `answers_to` | the application's side of every system outside and of the clock, a trait you implement once: `hand` gives a request at a place to the outside and says what it did (`Asked`: answered at once, taken, or not now), and an answer at once is one your table `answers_to` gives to that request: who gives it and what it says, with the request's key in it |
| `deliver_next` | one step of delivery, with one of the outcomes below (`handed`) |
| `give_up` | the request at a place is marked delivered though nothing answered it; nothing else changes (`Store::deliver`) |

`deliver_next` takes the next request not yet delivered (`Store::pending`) and gives one of these:

| Outcome | When | What is written |
|---|---|---|
| `Idle` | nothing is pending | nothing |
| `AlreadyAnswered { place }` | a reply is kept under the answer's identifier, whoever brought it | the request is marked delivered; the outside is not handed it |
| `NotNow { place }` | the outside could not take it now | nothing: it stays pending, and the next step hands it over again |
| `Taken { place }` | the outside took it | it is marked delivered; an answer, if any, comes later through `send_answer` |
| `Answered { place, outcome }` | the outside answered at once | the answer is sent; the request is marked delivered where an answer to it was carried out (`Ok`, or `IdentifierTaken` when one came first), and stays pending on any other failure |

Delivery is at least once: a system may be handed the same request again, and the answer sent to
one place twice is one command, by its identifier. When and how often `deliver_next` runs is your
adapter's (a loop, a timer, a worker that waits for new requests). A request that stays pending is
taken again at every step and, in the reference store, holds up every request behind it; give it
up when it will never pass. Who may give a request up is yours to decide.

## An application crate

An application crate is a proved crate whose manifest also names its layer:

```toml
[package.metadata.verus]
verify = true

[package.metadata.trustbelt]
layer = "application"
```

It is written by hand inside `verus!`, as the frame is, and the tool holds it to the frame's rules
and to one of its own (`trustbelt explain <rule>` says each in full):

| Rule | What it holds in an application crate |
|---|---|
| `manifest` | it depends on `vstd`, the frame and the domain crates of its workspace alone, not on `trustbelt-macros`; no domain crate depends on it; one target, the workspace's lints |
| `application` | of the frame's traits it implements `Said` and `Outside` alone, besides traits of its own; it calls no block under any name |
| `declared` | `layer = "application"` stands only beside `verify = true` |
| `unparsed`, `unverified`, `escapes`, `hidden` | every file parses; no code outside `verus!`, no `assume` and no test, no condition of the build |
| `conditions`, `wildcards` | an implementation writes no condition of its own, and no `match` catches what it did not name |

What a domain crate is (its blocks, its document) it is not: `document`, `expand` and `new` are for
domain crates alone, and `trustbelt fmt` leaves its imports as written. A port it declares, for
the world, a system outside or a read, a plain crate implements for real; the application crate
may hold a reference in memory of it, as the lender's does. A port implemented in a plain crate is
not proved: its conditions are erased there, and the application's proofs assume them, as they
assume the store's contract.

## The lender's application

`example/lender/application` connects the lender to the world in six files; `src/lib.rs` says what
each holds. `Lending` has a named method for each command an actor sends, each answer that comes
later, one step of delivery, giving a request up, and the read. Each sends through the frame and is
proved to be what the frame promises.

Where each field of each command comes from (`said.rs`, `world.rs`):

| Command | Method of `Lending` | Sent by | The sender says | Read of the world (`LenderWorld`) | Facts, read by the unit of work |
|---|---|---|---|---|---|
| `Register` | `register` | the system | `person`, `pan` | | `taken` |
| `Apply` | `apply` | a borrower, for themself | `application`, `applicant`, `asked` | `maximum`, `today`, `kyc_wait` | |
| `RecordKyc` | `kyc_answered`, or `deliver` when the provider answers at once | the system | `answer`; the application is the request's | `today`, `wait_after_kyc` | |
| `RecordScore` | `bureau_answered`, or `deliver` | the system | `answer`; the application is the request's | `offer_from`, `refer_from`, `today`, `wait_after_score` | |
| `Decide` | `decide` | an underwriter, as themself | `application`, `by`, `decision` | `today`, `acceptance_wait` | |
| `AcceptOffer` | `accept_offer` | a borrower, for themself | `application`, `by` | `today` | `open_loans`, `room` |
| `Expire` | `woken` | the system | nothing; the application is the request's | `today` | |
| `Repay` | `repay` | a borrower, for themself | `loan`, `by`, `amount` | | `room` |
| `Adjust` | `adjust` | an accountant, as themself | `by`, `adjustment`, `amount` | | |

So a borrower names what they ask for and never the most the lender lends, and a command sent again
on another day is the command kept. One method, with its condition:

```rust
    pub fn accept_offer(
        &mut self,
        id: u128,
        actor: Actor,
        application: ApplicationId,
        by: PersonId,
    ) -> (outcome: Result<ReplyOf<S>, Unavailable>)
        requires
            old(self).ready(),
        ensures
            final(self).ready(),
            exists|said: Accepting|
                #![trigger did_send(&old(self).store, &final(self).store, id, actor, &said, outcome)]
                said.application == application && said.by == by && did_send(
                    &old(self).store,
                    &final(self).store,
                    id,
                    actor,
                    &said,
                    outcome,
                ),
    {
        let said = Accepting { application, by, today: self.outside.world.today() };
        let ghost before = self.store;
        let outcome = send(&mut self.store, CommandId::Sent(id), &actor, &said, self.tries);
        assert(did_send(&before, &self.store, id, actor, &said, outcome));
        outcome
    }
```

It takes the number the actor chose and sends it as `CommandId::Sent`, so no adapter can hand in an
identifier kept for answers; `did_send` is `send`'s promise for that identifier.

Which system carries each request out, and what comes back (`systems.rs`, `outside.rs`):

| Request | Carried out by | What comes back | At its place |
|---|---|---|---|
| `AskKyc(id)` | `KycProvider::check_documents` | the answer at once, or later, or not now | `RecordKyc` on application `id` |
| `AskBureau(id)` | `CreditBureau::score` | the answer at once, or later, or not now | `RecordScore` on application `id` |
| `AskUnderwriter(id)` | nobody: taken at once (the underwriters' queue, a read, is not built) | nothing: an underwriter sends `Decide` under an identifier of their own | nothing |
| `WakeOn(id, day)` | `Clock::wake_on` | taken, or not now; on the day, `woken` | `Expire` on application `id` |
| `TellApplicant(id, notice)` | `Notices::tell_applicant` | taken, or not now | nothing |
| `PayOut(loan, amount)` | `Payments::pay_out` | taken, or not now | nothing |
| `TellBorrower(loan, notice)` | `Notices::tell_borrower` | taken, or not now | nothing |

A system returns only what it said, never a key: the key of the answer is taken from the request,
so the KYC provider's answer to `AskKyc(7)` is recorded on application 7 and on no other
(`answers_to`, which `hand` is proved to keep, and the conditions of `kyc_answered`,
`bureau_answered` and `woken`).

The read: what a person is shown of an application (`reads.rs`):

| The application | Shown | To |
|---|---|---|
| nobody applied for it | nothing | nobody |
| `AwaitingKyc`, `Scoring`, `AwaitingDecision` | `InReview`: whom it waits for, what was asked, the day they must answer by | its applicant, and any underwriter |
| `Offered` | `Offered`: the terms, and the day the offer is due | its applicant, and any underwriter |
| `Accepted` | `Accepted`: the terms | its applicant, and any underwriter |
| `Declined`, `Expired` | that, and nothing else | its applicant, and any underwriter |

An accountant and the lender's own system see none. The formula is `application_of`, the port
`LenderReads`, and the reference is the reference store reading itself, which proves its reads
fresh (`FreshReads`); `Lending::application_of` then shows what the store holds now and leaves it
as it was. A real store that answers reads itself implements `FreshReads` in a plain crate, where
its two proofs are erased: there freshness is its word, not a proof.

## An adapter

An adapter takes something in its own form (a request over a network, a line typed at a command
line, a message off a queue), establishes who sent it, calls one method of the application with
values of the domain, and turns what comes back into its own form. It implements the ports (the
world, each system outside, a read) for real, and runs delivery when it chooses.

`example/lender/controller` stands in for one: a `Message` and a `Sender` in plain data in, an
`Answer` in plain data out, over the reference store with the world and every system in memory.
Its point is `told`, `delivered` and `shown`: every outcome the domain and the frame can give,
matched by name with no wildcard arm, so a new outcome fails the build there and not in front of a
borrower. The outcomes your adapter must say something for:

| Outcome | What it means |
|---|---|
| `Reply::Done`, `Reply::Waiting(..)` | carried out; what the aggregate now waits for, if anything |
| `Reply::Rejected(..)` | the domain decided not to; nothing changed, and the same message sent again is told the same |
| `Conflict` | others kept changing what it read; send the same message again, under the same identifier |
| `NotPermitted` | this sender may not send it |
| `IdentifierTaken` | the identifier names another message, or the same from another sender |
| `NoRequest`, `NotAnAnswer` | an answer to a place that holds no request, or another request |
| `Untrue`, `ReservedForAnswers` | never through the application: it reads the facts itself, and sends under `CommandId::Sent` alone |
| the five of `Delivery` | above, in "The frame's part" |

The controller's tests show the layer end to end (`tests/controller/`): a loan from registering to
a repayment, a message sent again, a sender without the permit, delivery with answers at once and
later, the clock, and who is shown an application.

## What is not built

- The blocks of the layer (entry, call out, record, read); an application is written by hand, and
  `trustbelt new` writes none ([BACKLOG.md](../BACKLOG.md), item 3).
- Real adapters: none for now, by decision; only the references in memory.
- The loop of delivery: your adapter's, by decision. Anything that sends a command put off
  (`later`).
- A way past a request that stays pending other than giving it up, and an executable way to ask a
  store whether a place is delivered.
- Reads beyond one by key: a list in pages, sums, reports; a conformance run for a read port, or
  for any port of an application.
- The words of a rejection: the domain gives each rejection by its name with what it carries
  (`Rejection::Repay(RepayError::MoreThanOwed { owed })`), and the lender's controller still tells
  every one `Told::Rejected`.
- Records with versions of stored values, and an audit trail of who sent what.
