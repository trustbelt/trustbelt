<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs changes`. A
release adds what it changed to the section `next`, which becomes its own when it is made. -->

# changes: What each release changed, the newest first, and what to write now.

The forms of the blocks each release renamed, removed or added, what else changed for an author,
and what to write now; the newest first. A word or form of the blocks a release renames or removes
is still recognised by the next release: the block refuses it at your token and says what to
write instead.

## next: The next release, after 0.3.0.

Nothing yet.

## 0.3.0: The release 0.3.0: several bounded contexts as one, `trustbelt docs`, 150 commands.

A domain too large for one context can now be written as several. Every context is a crate
proved alone; ties and a `joins` make them one context again, and a store drives it like any
other (`trustbelt docs changes 0.3.0 several`). The tool prints its own documentation in small
pages and proves only what changed. What a change asks of your crates is in its part.

### several: What 0.3.0 added for a domain of several bounded contexts: `open`, ties, `joins`.

- **`open`, the last field of a `bounded_context!`**: what the context lets the contexts tied to
  it read and issue into it. `open { tables, questions, entries, stage, stands }`, or `open:
  nothing,` (`trustbelt docs blocks tie open`). An entry is an internal command with the
  condition, after `where`, that admits it, and `, proved by lemma_..` where its step needs an
  argument; `stage` names the scenario the examples of the contexts tied to it start after, or
  `none`, and `stands` what holds there and that every entry keeps.
- **`facts: tied`** on a row of `commands`: a tie states the command's fact (`trustbelt docs
  blocks tie fact-tied`). A context with such a command is driven only joined with its tie.
- **`tie of <Left> to <Context>, ..;`**, a `bounded_context!` in a crate of its own that
  depends on the crates of the contexts it names, with four fields, each written, `none` where
  empty: `facts` (what each `facts: tied` command says of the contexts after it, a table read
  by key or a question they open), `policies` (what an event of the left issues `now` into
  them), `invariants` (across the left and one context after it, each with `refuses`) and
  `proofs` (lemmas by hand, `Finish proved by lemma_..;` for a command of the left,
  `Members::Join proved by lemma_..;` for one of a context after it) (`trustbelt docs blocks
  tie`).
- **`<Name> joins { A tied by ATie, B untied, C, }`**, then `theorems: none,` or `theorems {
  lemma_.., }`: the contexts as one bounded context, in order, each tied only to contexts after
  it, the last with nothing after it (`trustbelt docs blocks tie joins`). A theorem is a `proof
  fn` by hand about the whole (`trustbelt docs blocks tie theorems`). A joined crate holds no
  `scenario!`: each context keeps its own.
- **What is proved**: the block proves each command of the left whose chain stays in it, each
  command of a context after it, and a crossing whose chain in the left is a line of at most 8
  commands; any other chain is a lemma by hand named in `proofs` (`trustbelt docs proofs
  crossing`). The frame proves the whole sound for every history, once.
- **A tie and a `joins` name a context written in parts**, and a joined context may say
  `requests: none`.
- **The document of a tie and of a joined crate** shows its facts, what crosses, its
  invariants across, its theorems with their `requires` and `ensures`, and each helper formula
  of the crate with its body.
- **`trustbelt new <name> --tie-of <crate> --to <crate>,..`** writes the crate of a tie, and
  **`trustbelt new <name> --joins <crate>,..`** the crate that joins them; each refuses, before
  writing anything, what would not pass the gates: a crate of no context, a context that writes
  no `open`, a context that has a tie already or is joined already, two contexts of a tie that
  hold a table of one name (it says which to rename in which context), and a context named last
  whose tie ties it to contexts after it.
- **The rules**: `tied` is new, of the workspace as a whole: each row of a `joins` names its
  context's tie, no tie is left out, ties run to contexts after their own, a context has one tie
  and stands in one `joins`, every entry is issued by a tie, and a `joins` imports each context
  and tie directly from the crate that declares it. `manifest` takes a tie's crate depending on
  the contexts it names, and a joined crate on its contexts and ties; `known` and `named` read a
  tie's names in the crates of its contexts, at your line; `reached` takes an entry a tie issues
  as issued.
- **The limit of 150 commands** says to tie and join where it said to split.

### blocks: What 0.3.0 changed in the blocks: modules, 150 commands, parts, proofs by hand.

- **A bounded context holds at most 150 commands**, where 0.2.0 refused more than 100. A
  context past it is written all the same beside its refusal, and `trustbelt fmt` imports its
  names, so the compiler says the refusal alone (`trustbelt docs limits size`).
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
- **`requests: none`** is taken by Verus, so a context that asks nothing outside writes it.

### tool: What 0.3.0 changed in the tool: `trustbelt docs`, `verify` and `check`.

- **`trustbelt docs` prints all the documentation**, a small page at a time, from the release
  installed: the index, then the areas, each topic and each part, each page named by its words
  (`trustbelt docs blocks aggregate states`), and `trustbelt docs find <words>`. It replaces
  `trustbelt explain`, `trustbelt rules` and `trustbelt skill`, which are gone: what `trustbelt
  explain escapes` printed is `trustbelt docs rules escapes`, what `trustbelt explain aggregate`
  printed is `trustbelt docs blocks aggregate`, and what `trustbelt explain proofs` printed is
  `trustbelt docs proofs`. Each message of the tool and of the blocks names the page that holds
  its answer.
- **The skill `trustbelt-domain` is one page**: what is true of every release, and how to install
  the tool and reach `trustbelt docs`. The tool no longer writes or prints it.
- **`verify` proves a crate again only when something it was proved from changed.** A crate
  proved with no error has a record under `target/trustbelt/proved/`: what every file it was
  built from holds, and the toolchain, Verus, the flags and the records of the crates below it.
  A crate whose record stands is said `N verified, 0 errors (proved before, nothing changed)`.
  `--again`, on `verify` and `check`, proves every crate from a clean state; a gate that must not
  trust what is under `target/` runs it.
- **Crates that do not depend on each other are proved side by side**, and Verus is given as
  many jobs and threads as fit in the memory free (under the limit of its group of control, else
  the machine's), estimated from the size of each crate; one line says how many and why, and
  `TRUSTBELT_VERIFY_THREADS` sets the threads.
- **One run of `verify` or `check` holds a workspace at a time**; a second says it waits.
- **The last line counts the crates the run was asked for**, the same on every run: `verify: 3
  of 3 crates proved without error`, and how many of them were proved in this run and how many
  stand on a record.
- **The rules are read on every crate a run proves or rests on**, and the rules of the workspace
  always; a crate whose rules were not read is named on one line, `rules: not read, ..`, and
  never said to have `0 findings`.
- **A `.cargo/config.toml` above the workspace** is refused, with the file and the two ways
  out: move the workspace, or the configuration to `$CARGO_HOME`, which a record holds.

### frame: What 0.3.0 changed in the frame and around a domain: `Held` and `Whole`, `both`, `pair`.

- **`work::Whole` is a marker, and `work::Held` holds what it held**: `initial` and `copied`, for
  the working set over the port in memory. `carry` and `Store::Working`, and so `execute`,
  `answer` and `send`, ask `Whole`; `Memory` asks `Whole + Held`. A context with a command that
  says `facts: tied` is not `Whole`: it is driven only as the left of a pair with its own tie,
  which `joins` writes. A port or a store written by hand: where it named `Whole::initial()` or
  `Whole::copied(..)`, name `Held::initial()` and `Held::copied(..)`; where it bounded a type by
  `Whole` for those, bound it by `Held`, and by `Whole` beside it where it carries a command out.
- **`both`**: `Both<A, B, L>`, two contexts as one, sound wherever each is and `L` ties them
  (`Tie`, `Joint`, `Link`); `Open`, what a context opens; `Untied`; `Last`, `Here` and `There`,
  where a tie finds a context among those after it (`Finds`); `faithful` and the lemmas of a
  crossing by hand.
- **`pair`**: the pair carried out in memory, `BothWorking`, over `BothPort`; `Knit`, the code of
  a tie; `Reaches` and `Locates`. `Untied` knits only a left that is `Whole`, and a pair is
  `Whole` only over a right that is.
- **`work`** gains `Joinable` and `Completes`, what a context that is joined gives beside
  `Working`; **`example`** is two contexts tied by hand, as the frame proves them.
- **The clause of `Sound` for an invariant with no example**: every steady context keeps it, an
  invariant at a time. For `NoInvariant`, the one place a block writes it, that is what it said.
- **The joined context** is one bounded context to `trustbelt-application` and
  `trustbelt-conformance`: its working set `<Name>Working` over a port of each context, in the
  order of `joins`, one enum for each kind of thing, and the conformance run takes it.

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
