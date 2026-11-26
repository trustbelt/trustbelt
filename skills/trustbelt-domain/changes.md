# What each release changed

The forms of the blocks each release renamed, removed or added, and what to write now; the newest
first. A word or form a release renames or removes is still recognised by the next release: the
block refuses it at your token and says what to write instead. After installing another release,
read the releases since yours here, write the skill again (`trustbelt skill --write`), and run
`trustbelt check`: each message stands at a line to change.

## The next release, after 0.1.0

Changed:

- **A fact says what each field `from facts` equals on every way through it**, in each arm of a
  `match` and each branch of an `if`, and the application reads the field's value from it. Refused
  now, where 0.1.0 took them: `true` as a whole arm of a fact's `match`; an arm or a branch that
  says nothing of a field another says; a field said twice on one way. Write the `match` on the
  side of the value, with a value in every arm, as the message shows:
  `(command.open_loans == OpenLoans::HasOne) == match applications.get(id) {
  Some(Offered(application)) => loans.any(..), Some(NotApplied) | None => false }`.
- **`(command.f == Case) == <condition>` reads a choice of two variants that carry nothing**, and
  is refused on any other type, with its variants named. There, write `command.f == <value>`,
  with a value in each arm.
- **A rejection says why.** The bounded context's `Rejection` was one case, `NotCarriedOut`. It
  now has a case for each external command, holding the error of its own decision with what it
  carries (`Rejection::Repay(RepayError::MoreThanOwed { owed: Paise(3000000) })`), and the frame's
  refusals: `NotFound` (no aggregate under the command's key), `AlreadyExists` (one stands already
  where the command creates one) and `ChainRejected` (a command the chain issues at once is
  rejected). Code that matched `Rejection::NotCarriedOut` matches these cases. A command may not
  be named `NotFound`, `AlreadyExists` or `ChainRejected`.
- **`rejected: NotCarriedOut` is refused** at that word: name the refusal the scenario means,
  `rejected: NotFound`, `rejected: AlreadyExists` or `rejected: ChainRejected`. A scenario that
  ends in a rejection now proves the exact `Rejection` its chain gives, with the error's value.

Added:

- **A row of `policies` is composed of fixed things and `each`.** `each <list>, |<element>:
  <Type>| now <Command>(..)` issues a command at once for each element of a list the row's event
  carries; the closure may give `attempt`, `outside` or `later` as well, and an `each` stands
  beside fixed things in any order: `each attendees, |attendee: MemberId| now Certify(attendee),
  outside PrintCertificates(attendees)` (`trustbelt explain bounded_context`). A command whose row
  has an `each` is proved by hand with `lemma_carried_joined`, `lemma_linked_each` and
  `lemma_linked_each_keeps` ([proofs.md](proofs.md)).
- **`scenario!` walks a chain of any shape.** Beside the line and the things one event issues, a
  chain of another shape (a fan after a line, a fan whose commands lead on, a row of two commands
  at once that each lead on) is walked depth first, in the order its events happen, as far as 7
  events. A longer one is told too long at the scenario's name (`` the chain of `Raise` is too
  long for the walk of its shape ``), with what to write.
- **A scenario takes `proved by <lemma>`**, after `reply:`, where no walk takes its chain: a lemma
  by hand ensures `carried(<scenario>::given(), Routed::External(<scenario>::command())) ==
  Ok(<scenario>::ended())`, and the block asserts each part of the ending from it
  ([proofs.md](proofs.md), "A scenario proved by hand").
- **The guides come with the tool.** `trustbelt skill` prints this skill and `trustbelt skill
  --write` writes its directory; `trustbelt explain proofs`, `failures` and `changes` print its
  pages.

## 0.1.0

The first release.
