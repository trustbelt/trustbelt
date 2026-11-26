# Example: an online lender

The domain layer of a small online lender in India, written in TrustBelt's blocks
(`value_objects!`, `aggregate!`, `command!`, `bounded_context!`, `scenario!`) and proved with
Verus. The crate is `example/lender/domain` (package `lender-domain`); what it says, aggregate by
aggregate, is in its generated document, [`DOMAIN.md`](domain/DOMAIN.md). Read
[`example/shop/domain`](../shop/domain/src/lib.rs) first: it uses the same blocks, one of each.
This crate shows them in a bounded context with several aggregates, a process with branches and a
loop, facts that cross aggregates, a book of accounts kept as an aggregate alone, and commands
that are carried out as a chain in one unit of work.

## The crates

| Crate | Package | What it is |
|---|---|---|
| `domain` | `lender-domain` | the domain layer, in the blocks, proved; this page is about it |
| `application` | `lender-application` | the application layer, written by hand in `verus!` and proved: a named method for each thing the world may ask of the lender (`Lending`), the world and each system outside as a trait with a reference in memory, what answers each request, and one read ([docs/application.md](../../docs/application.md)) |
| `controller` | `lender-controller` | a plain crate: the application driven in memory, as an adapter drives it, a message in plain data in and an answer in plain data out, every outcome matched by name; its tests show the layer end to end, a loan from registering to a repayment and every way a message is refused |
| `conformance` | `lender-conformance` | a plain crate: the lender's model for the conformance run against the reference store, and the tests of `execute` over a store that misbehaves on purpose |

## What it models

- **A person** registers once, with the SHA-256 digest of their PAN (the lender never stores the
  PAN itself). A PAN registered to someone else is rejected.
- **An application** is a process. The borrower asks for an amount, the KYC provider checks the
  documents, and the credit bureau scores the applicant. Then the score settles it (offer or
  decline), or an underwriter decides. The applicant accepts the offer before its due day, and only
  while they have no other open loan. Every waiting state has a due day, and `Expire` sent
  after it expires the application; the clock is asked to wake it on the day itself, where `Expire`
  changes nothing ([BACKLOG.md](../../BACKLOG.md)).
  - Unreadable KYC documents may be sent again, at most three times in all; unreadable on the
    last attempt, the application is declined and the applicant told. This is the bounded loop:
    the steps left count the attempts left.
  - An answer that comes late (a KYC answer after the application moved on) changes nothing.
- **A loan** is opened by the offer's acceptance, in the same unit of work, for the amount offered.
  The borrower repays any amount up to what they owe; paying all of it closes the loan.
- **The book** is an aggregate alone, held by the bounded context beside its tables and changed
  by `Post`, which the policies of a loan's events issue, and by `Adjust`, an accountant's manual
  entry. It records money in double entry, in three accounts: cash, loans receivable and capital
  (the owners' money in the business). Opening a loan debits loans receivable and credits cash; a
  repayment does the reverse. A manual entry moves the owners' money between cash and capital,
  paid in or taken out, and never touches loans receivable, which only a loan's own entries move:
  so the book still agrees with the loans, and the invariant that says so is stated as before.
  The book keeps the turnover of each account, not the entries.
- **The policy** of each event is written in `policies`: four events have a command carried out
  at once (an accepted offer opens the loan, and the loan opened and each repayment post to the
  book); a person registered, an entry posted and a manual entry lead to nothing; all the others
  are requests to
  the outside: ask the KYC provider, the bureau or an underwriter, wake an application on a day,
  pay out, tell the person.

Every number is a type of `value_objects!`: money in paise (`Paise(u64)`), a running total of paise
(`Total(u128)`), days (`Day(u32)`) and waits (`Days(u32)`), scores, attempts, and each identifier.
A loan is stored under the identifier of the application it came from (`LoanId { application }`),
so one application can give at most one loan: a second one would need an identifier that is
taken.

## Layout

| File | What is in it |
|---|---|
| `domain/src/value_objects.rs` | `value_objects!`: `Paise`, `Total`, `Day`, `Days`, the identifiers, `DigestHalf`, `Score`, `Attempts` (with `ALLOWED`, 3), the records `LoanId`, `PanDigest`, `Terms`, `Turnover`, the choices `Account` and `Notice` |
| `domain/src/facts.rs` | `value_objects!`: what external systems answer (`Kyc`, `Bureau`), the facts `PanUse` and `OpenLoans`, an underwriter's `Decision` |
| `domain/src/person.rs` | `aggregate! Person` and `command! Register`; the part `people` of the context: the row of `Register`, with its fact, and its policy |
| `domain/src/application/aggregate.rs` | `aggregate! Application`, a process |
| `domain/src/application/*.rs` | one `command!` per file: `Apply`, `RecordKyc`, `RecordScore`, `Decide`, `AcceptOffer`, `Expire` |
| `domain/src/application/context.rs` | the part `applications` of the context: those six commands, each with who sends it and the scenario that shows it, the five requests they send, what an application waits for in each state that waits, and the policy of each event of an application; then, in `verus!`, the proof by hand that `AcceptOffer`, a chain, keeps the invariants |
| `domain/src/loan/` | `aggregate! Loan`, `command! OpenLoan` and `command! Repay`; in `context.rs` the part `loans`: those two commands, the two requests they send and the policy of each event of a loan; then, in `verus!`, the proof by hand that `Repay`, a chain, keeps the invariants, which carries the sum over the loans with the frame's `lemma_sum_along_changed` |
| `domain/src/ledger.rs` | `aggregate! Book`, an aggregate of one state, `command! Post` and `command! Adjust`; the part `book`: those two commands and the policy of each event of the book |
| `domain/src/context.rs` | `bounded_context! Lender`, the block that declares it: its tables and the book, its `parts`, actors, the named invariants, each with the context it refuses, and the imports of every name its parts use; then, in `verus!`, the `broadcast use` of the lemma a context written out with one loan needs |
| `domain/src/invariants.rs` | in `verus!`, written by hand: the helper formulas the invariants call (`pan_of`, `open_borrower`, `was_accepted`, `outstanding_of`, `receivable_balance`) and those these call (`accepted`, `accepted_for`, `owed`), which `DOMAIN.md` prints with their doc comments; `outstanding_of` is the frame's `sum_along` of what each loan owes, whose lemmas the frame proves |
| `domain/src/scenarios.rs` | `scenario!`: each command carried out in a stated bounded context, proved |

The bounded context is written in parts, one beside each aggregate, read after the declaring
block in the order of its `parts`: `people`, `applications`, `loans`, `book`. The four invariants
stay in the declaring block, because they speak across the aggregates. A proof by hand stands in
the file of the part whose row of `commands` names it after `proved by`.

## Chains: one command and everything its policies issue at once

The frame carries out a command and everything its events lead to at once as one unit of work, a
*chain*. Either all of it is written, or nothing. The lender has two chains:

```text
AcceptOffer (weight 2)    sent by the borrower; carries the facts OpenLoans and BookRoom
  └─ Accepted  ──now──▶  OpenLoan (weight 1)    on the loan stored under the application's id
       └─ Opened  ──now──▶  Post (weight 0)     debit loans receivable, credit cash
                  ──outside──▶ PayOut, TellBorrower(LoanOpened)

Repay (weight 1)          sent by the borrower; carries the fact BookRoom
  └─ RepaidInPart ──now──▶  Post (weight 0)     debit cash, credit loans receivable
                  ──outside──▶ TellBorrower(RepaymentReceived)
  └─ RepaidInFull ──now──▶  Post (weight 0)
                  ──outside──▶ TellBorrower(RepaymentReceived), TellBorrower(LoanClosed)
```

The events of every other command issue nothing at once; they only write requests to the outbox.
The weights are computed by `bounded_context!` from `policies`, which refuses a cycle.

Nothing after its first step rejects a chain: the frame asks it of every command
(`Sound::command_keeps_sound`), so the one rejection a borrower meets is one `AcceptOffer` or
`Repay` writes. `Post` rejects an entry the book cannot take (a turnover would pass the largest
`Total`), so each chain checks that first: the command carries the fact `BookRoom`, which the unit
of work checks against the book for the entry the chain will post, and its `decide` rejects
`BookFull`. A full book is rare, and an accountant must hear of it; until it has room, no loan is
lent and no repayment taken.

### An invariant that holds only after the whole chain

`receivable_matches_loans` says that what the book shows borrowers owe is what the loans say they
owe. **It is broken inside both chains**: after the step that opens a loan, the loan owes its
principal and the book does not know it yet; after the step that records a repayment, the loan
owes less and the book does not know it yet. The step that posts the entry makes the invariant
hold again. So it is not part of `steady`, which holds after every step; it is an invariant of the
bounded context, which holds after every whole command. The chain proofs say this outright: in
`lemma_accepting_an_offer_keeps_the_invariants` and `lemma_repaying_keeps_the_invariants` Verus
proves `!receivable_matches_loans(..)` of the bounded context between the two steps.

## What the proofs refuse

Each change below was made to the lender, proved with `--no-cheating`, and undone; "By, and at" is
where the first error points. Where the document prints the text a change makes, the gate
`document` stops it first; with the document written again, Verus refuses it as the table says.

| Change | Refused | By, and at |
|---|---|---|
| `Post` gives no event | yes | the example of `Posted` (`ledger.rs`, at the example); the chain proofs; the scenarios |
| `Opened` posts nothing | yes | `lemma_accepting_an_offer_keeps_the_invariants` (at its assertion); the scenario of accepting |
| `Opened` posts with debit and credit swapped | yes | `lemma_accepting_an_offer_keeps_the_invariants` (`receivable_matches_loans`); the scenario |
| `RepaidInPart` posts twice | yes | `lemma_one_command_follows`'s condition in `lemma_repaying_keeps_the_invariants`; the scenarios |
| `Repay` records one paise less than paid | yes | the arrow of `RepaidInFull` (the closed loan's invariant, at the arrow); `lemma_repaying_keeps_the_invariants`; the scenarios |
| a repayment lowers what is owed by one paise less (the arrow) | yes | `lemma_repaying_keeps_the_invariants`; the scenarios |
| paying everything does not close the loan | yes | the arrow of `RepaidInPart` (an open loan owes something, at the arrow); its example |
| `AcceptOffer` ignores the fact `OpenLoans` | yes | the example of `HasOpenLoan`, at its line; `lemma_accepting_an_offer_keeps_the_invariants`; the rejected scenario |
| `Register` ignores the fact `PanUse` | yes | the example of `PanTaken`, at its line; the one step of `Register`, which the block proves (`one_person_per_pan`, at its row); the rejected scenario |
| an accepted offer opens a loan of one paise less than offered | yes | `lemma_accepting_an_offer_keeps_the_invariants` (`every_loan_was_accepted`); the scenario |
| an offer is made without its terms | cannot be written | the type: `Offered` holds `terms` |
| opening a loan does not list it in `opened` | cannot be written | `bounded_context!` lists every key created in a listed table; without the list the invariants that name it do not build |
| `Opened` also posts an entry from cash to cash | yes, by the proof only | `lemma_one_command_follows`'s condition in the chain proof; the scenario. No invariant forbids such an entry |
| an accepted offer opens a loan of nothing | yes | `lemma_accepting_an_offer_keeps_the_invariants`; the scenario (the opening is rejected) |
| `Post` is rejected whatever it posts | yes | the example of `Posted`; every scenario of a chain |
| `Expire` given a fact that is never true, `facts: false` | yes | the rule `known`, at the condition: a fact reads a field `from facts`, and `Expire` has none; without the rule, the scenario that `Expire`'s row names after `shown by`, at its `when` |
| `Opened` no longer asks to pay out | yes | the scenario of accepting: its outbox |
| `AcceptOffer` accepts after the offer's due day | yes | the example of `OfferPastDue`, at its line |
| `RecordKyc` gains an event to `Offered`, with an example | yes | without a row in `policies`, the rule `known`, at the event: ``the event `..` of `RecordKyc` has no row in `policies` of `Lender` ..``; with one, its example, at its line |
| `RecordKyc` gives `DeclinedOnLastAttempt` for a mismatch | yes | the example of `DeclinedForMismatch`, at its line |
| `AcceptOffer` answers `NotTheApplicant` past the due day | yes | the example of `OfferPastDue`, at its line |
| an arrow to the wrong state (`Decide::Declined` to `Expired`) | yes | the scenario `an_underwriter_declines_a_referred_application` |
| `DeclinedForPoorScore` tells nobody | yes | the scenario `a_poor_score_declines_the_application` |
| `Applied` carries today as its due day | yes | the scenarios of applying, at `then` and `events` |

## What is simplified

- **No interest and no fees.** A borrower owes the principal and nothing else, so what they owe
  only goes down. There is no interest income in the book.
- **No repayment schedule.** No instalments, no due dates for repayments, no overdue, default,
  collection or write-off. A loan is open until it is repaid in full.
- **The offer is what was asked.** There is no counter-offer, and `Terms` holds only the principal.
- **Policy data comes in the command.** The maximum amount, the score thresholds and the waiting
  times are values the command carries; the domain does not check that they are the lender's
  current policy. The application reads them of the world (`LenderWorld`), never of the sender.
- **An applicant is not checked against registered people.** No invariant says that an
  application's applicant is a registered person; `Apply` carries no fact about it.
- **Paying out is a request only.** Opening a loan credits cash at once and writes `PayOut` to the
  outbox; a payout that fails at the bank is not modelled.
- **Overpayment is rejected**, since a refund is not modelled.
- **Due days saturate.** A wait that would pass the last countable day ends on it.
- **The book has three accounts** and keeps turnovers as `Total`s, in `u128`. A posting that would
  pass the largest total is rejected by `Post`, and then the whole command whose chain issued it
  is rejected with it; a manual entry that would is rejected by `Adjust`.
- **A manual entry moves only the owners' money.** `Adjust` moves money between cash and capital;
  a correction of what a borrower owes, a fee or an expense by hand is not modelled, since what
  the book says borrowers owe moves only with a loan.
- **A rejection says why, and the controller does not repeat it.** The reply holds the domain's
  `Rejection`, the command's own error with what it carries (`Rejection::Repay(RepayError::MoreThanOwed
  { owed })`) or the frame's refusal (`NotFound`, `AlreadyExists`); the controller tells each
  `Told::Rejected` all the same.
- **The ghost list `opened`** exists only so the sum over all loans has an order. It is not an
  aggregate of the bounded context; the port that holds the lender in memory, `LenderInMemory`,
  holds it as `Ghost<Seq<LoanId>>`, a unit of work shows it from what the store shows and its own
  writes (`table::listed_through`), a store need not keep it, and only opening a loan adds to it.
