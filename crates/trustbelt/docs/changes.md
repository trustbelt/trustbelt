<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs changes`. A
release adds what it changed to the section `next`, which becomes its own when it is made. -->

# changes: What each release changed, the newest first, and what to write now.

The forms of the blocks each release renamed, removed or added, what else changed for an author,
and what to write now; the newest first. A word or form of the blocks a release renames or removes
is still recognised by the next release: the block refuses it at your token and says what to
write instead.

## next: The next release, after 0.2.0: `trustbelt docs`, and a context of 150 commands.

Changed:

- **`trustbelt docs` prints all the documentation**, a small page at a time, from the release
  installed: the index, then the areas, each topic and each part, each page named by its words
  (`trustbelt docs blocks aggregate states`), and `trustbelt docs find <words>`. It replaces
  `trustbelt explain`, `trustbelt rules` and `trustbelt skill`, which are gone: what `trustbelt
  explain escapes` printed is `trustbelt docs rules escapes`, what `trustbelt explain aggregate`
  printed is `trustbelt docs blocks aggregate`, and what `trustbelt explain proofs` printed is
  `trustbelt docs proofs`. Each message of the tool and of the blocks names the page that holds
  its answer.
- **The skill `trustbelt-domain` is one page**: what is true of every release, and how to install
  the tool and reach `trustbelt docs`. The tool no longer writes or prints it, and it ships no
  other file: the forms, the shop, the proofs and the failures are pages of `trustbelt docs`.

- **A bounded context holds at most 150 commands**, where 0.2.0 refused more than 100, and a
  context past it is written all the same beside its refusal, and `trustbelt fmt` imports its
  names, so the compiler says the refusal alone. `trustbelt verify` gives Verus the most threads
  whose estimate fits in the memory there is (the limit of its group of control, else the
  machine's), and says how many and why in one line; `TRUSTBELT_VERIFY_THREADS` sets another
  number. Under 10 GB a context of 150 commands verifies in some 9 minutes with one thread in 6.2
  GB, and in 6 minutes 20 seconds with two in 8.8 GB.
- **Each block writes what it becomes in a module of its own**, beside it in your file, and gives
  each name back where it stands, so a name is read as before: `order_aggregate`,
  `record_payment_command`, `shop_context`, and for a context of more than 15 commands its pieces
  `shop_proofs_1`, `shop_working_1`, ..; `value_objects!` keeps its types in place. What you write
  by hand beside the blocks is then proved apart from them, faster. `trustbelt expand` shows the
  modules; rustc and Verus name a type by the module it stands in (`shop_context::Shop`). A
  module of yours named as a block's clashes with it: rename yours. A `broadcast use` at the top
  of the file still reaches what the blocks prove (`trustbelt docs proofs list`).
- **A context in parts is gathered from at most 120 parts**, refused at the first past it in
  `parts` (`trustbelt docs limits parts`); each part is one expansion of rustc deeper, where it was
  two, so a context of 64 parts or more no longer meets rustc's limit.
- **A proof by hand begins `hide(<Context as BoundedContext>::step); broadcast use
  group_context;`**, so that it reads the arms of `step` of its own chain alone and costs the
  same in a context of any size (0.2 s at 140 commands, where reading every arm took 1.6 s, and
  4.2 s at worst, at 100). A proof without them still verifies as before.
- **What a scenario writes beside its lemma stands in the scenario's file**, each item under its
  name and the scenario's (`given_of_a_paid_order`), and the module of the scenario's name gives
  each back its own name: `a_paid_order::given()` names it as before. A name of your own that
  ends in `_of_<scenario>` may now be taken: the rules say which.

## 0.2.0: The release 0.2.0: facts on every way, rejections by name, only the domain proved.

### changed: What 0.2.0 changed in the blocks and the frame.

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
- **A bounded context holds at most 100 commands**, refused at its name past that: Verus proves a
  context in one piece, with some 90 MB of memory for each command. Split a larger one into two
  contexts that share a crate of values.
- **`rejected: NotCarriedOut` is refused** at that word: name the refusal the scenario means,
  `rejected: NotFound`, `rejected: AlreadyExists` or `rejected: ChainRejected`. A scenario that
  ends in a rejection now proves the exact `Rejection` its chain gives, with the error's value.

### added: What 0.2.0 added: lemmas for an argument, facts over lists, `each`, any chain.

- **A lemma by hand gives Verus an argument where it does not find one alone**: `, proved by
  lemma_..` after an arrow of `command!`, a command of `handles` or a row of `steps left` of
  `aggregate!`, and `proved by lemma_..` after what an operation of `value_objects!` gives. The
  block calls the lemma and still asserts its own obligation (`trustbelt docs proofs argument`).
- **A fact may read a table for each element of a list the command carries**
  (`command.members.all(|member: MemberId| match members.get(member) { .. })`), **or name a
  question written by hand**: a helper formula `spec_<name>` over the tables and its code `<name>`
  (`trustbelt docs blocks bounded_context fact-question`).
- **A list reads one element by a condition**, `first(|x: T| .., otherwise)`; an arrow of an event
  may write a closure over a list (`rack.tools.without(|held: Tool| held.id == command.tool)`,
  `replacing(..)`); and the application makes a list with `new(&[..])`, which refuses more
  elements than its bound.
- **A row of `policies` is composed of fixed things and `each`.** `each <list>, |<element>:
  <Type>| now <Command>(..)` issues a command at once for each element of a list the row's event
  carries; the closure may give `attempt`, `outside` or `later` as well, and an `each` stands
  beside fixed things in any order: `each attendees, |attendee: MemberId| now Certify(attendee),
  outside PrintCertificates(attendees)` (`trustbelt docs blocks bounded_context each`). A command
  whose row has an `each` that issues `now` or `attempt` is proved by hand with
  `lemma_carried_joined`, `lemma_linked_each` and `lemma_linked_each_keeps` (`trustbelt docs proofs
  each`).
- **`scenario!` walks a chain of any shape.** Beside the line and the things one event issues, a
  chain of another shape (a fan after a line, a fan whose commands lead on, a row of two commands
  at once that each lead on) is walked depth first, in the order its events happen, as far as 7
  events. A longer one is told too long at the scenario's name (`` the chain of `Raise` is too
  long for the walk of its shape ``), with what to write.
- **A scenario takes `proved by <lemma>`**, after `reply:`, where no walk takes its chain: a lemma
  by hand ensures `carried(<scenario>::given(), Routed::External(<scenario>::command())) ==
  Ok(<scenario>::ended())`, and the block asserts each part of the ending from it (`trustbelt docs
  proofs scenario`).
- **The guides come with the tool.** The skill of an agent that writes a domain, writing a proof,
  where Verus refuses a domain, what each release changed, writing a store and writing an
  application are printed by the tool, from the release installed (in the next release, by
  `trustbelt docs`).
- **`trustbelt-application`**, a crate of plain Rust around a domain: a skeleton of a store
  (`store::Store`, `execute`, `answer`, `send_later`), the reference store in memory
  (`memory::Memory`), and a skeleton of an application (`application::Said`, `send`,
  `send_answer`, `Outside`, `deliver_at`, `deliver_next`, `give_up`). Each may be used, replaced
  or left; `trustbelt docs store carry` shows the few lines that carry a command out with none of
  it.

### removed: What 0.2.0 removed: the proved store and application, and the application crate.

- **Only the domain is proved.** The frame keeps the blocks and a chain carried out in memory
  (`work`); its `store`, `memory` and `application` moved to `trustbelt-application` as plain
  Rust, with every condition and proof gone. Import `CommandId`, `Store`, `Tries`, `Unavailable`,
  `execute`, `answer` from `trustbelt_application::store`, `Memory` from
  `trustbelt_application::memory`, and `Said`, `send`, `Outside`, `Delivery` from
  `trustbelt_application::application`; `Whole` is `trustbelt_domain::work::Whole`, and `Reply`
  is `trustbelt_domain::reply::Reply`. `Stored`, `moved`, `same`, `carried_out`, `sent` and
  `handed` are gone with what they stated.
- **The application crate is gone.** `[package.metadata.trustbelt] layer = "application"` is
  refused, at its line, with what to write now: an application is a plain crate. Delete the
  table, and `[package.metadata.verus] verify = true` with it; write the code outside `verus!`,
  each `spec fn` and proof deleted. `Said` keeps `says` (`said_in` as was), `unread` and
  `complete`; `Outside` keeps `hand`, takes `sends_later` for the commands the domain put off,
  and drops `answers_to`. The rule `application` is gone; `plain` holds an application.

### application: What 0.2.0 changed in `trustbelt-application`: outcomes, places, delivery.

- **What carrying a command out gives names three outcomes.** `execute`, `answer`, `send_later`,
  `send` and `send_answer` give `Result<Decided, Unavailable>` where they gave a `Reply`:
  `Decided::Rejected(rejection)`, the rejection as the domain gave it; `Decided::Nothing {
  awaited }`, carried out and the command's own step decided nothing; `Decided::Happened {
  awaited }`, at least one event. `decided.reply()` gives the domain's `Reply`. A store's
  `reject` and `commit` take `&DecidedOf<..>`, and `Receipt` keeps it as `decided`.

- **A place of the outbox is a key the store gives** (`Place`), unique and never given again, not
  a position: `CommandId::Answer(Place)`; a command put off has `CommandId::Later(Place)`. The
  outbox holds requests and commands put off alike (`Outgoing`); `Store::entry` reads one,
  `undelivered` gives one not delivered, and `request`, `pending` and `later` are gone.
- **Delivery is by place** (`deliver_at`), and `deliver_next` delivers one not delivered; a
  command put off is sent by the same step (`Delivery::Sent`).
- **An answer that changed nothing is not kept.** Under an answer's identifier only an answer
  that changed something is kept: one the domain rejected, or decided as nothing, is told and not
  kept, and the request stays open for a later answer.
- `commit` and `reject` fail with `store::Conflict`; the conformance run's `Inspect` gives the
  outbox with places (`outbox`), and compares a store's places matched to the reference's.

## 0.1.0: The first release.

The first release.
