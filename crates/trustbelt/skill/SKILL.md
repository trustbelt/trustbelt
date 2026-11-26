---
name: trustbelt-domain
description: Write or change a business domain in TrustBelt's blocks (value_objects!, aggregate!, command!, bounded_context!, scenario!), proved with Verus. Use when asked to start a domain crate (`trustbelt new`), to add or change a value, an aggregate or its states, a command, an event, an error, a policy, an invariant or a scenario in one, or when `trustbelt check` or Verus refuses a domain crate.
---

# Writing a domain in TrustBelt

A domain crate is one bounded context, written in five blocks and in nothing else but a few
proofs by hand. Each block writes the implementations of the frame's traits, and Verus proves them
against obligations the frame states once. What you write is read by a person as written, or in
the document generated from it (`DOMAIN.md`); what they read is what Verus proves.

| Block | For |
|---|---|
| `value_objects!` | every number and text a domain holds, each a type with a name |
| `aggregate!` | an aggregate: its states, what each holds, its invariant, and which states follow which |
| `command!` | a command: its events (arrows between states), its errors, the decision, an example of each |
| `bounded_context!` | the tables, the actors and who sends what, what it asks of the outside and which commands answer each request, the policy of each event, what each state waits for, the invariants across aggregates, and how each command is proved |
| `scenario!` | one command carried out in a stated context, and all that comes of it, proved |

`trustbelt explain <block>` prints every form of a block (`value_objects`, `aggregate`, `command`,
`bounded_context`, `part`, `scenario`); [forms.md](forms.md) holds the same text. Read it before
you write a block. Do not guess a form from Rust: a block reads like Rust and is not Rust.

## Start

Everything here comes with the tool (`cargo install trustbelt --locked`): `trustbelt skill
--write` writes this directory, `trustbelt explain` prints each page ([store.md](store.md) and
[application.md](application.md): the plain Rust around the domain; only the domain is proved). The
root `Cargo.toml` states the workspace, lints and pins of Verus; any command prints what it lacks.

```sh
trustbelt setup                   # once: the pinned Verus and toolchain
trustbelt new desk                # desk/domain, the crate desk-domain: passes every gate as written
trustbelt check -p desk-domain    # the six gates on it
```

Then rename the placeholders (`Item`, `Place`, `Customer`, ..) to what the business calls them, a
block at a time, and grow it. To change an existing domain, read its `DOMAIN.md` first, then the
blocks you will touch.

## The loop

1. Say the change in the business's words first: which state, which event, which rule.
2. Change one block, or one block and what names it. Write the doc comment of everything you add.
3. `trustbelt fmt`, then `trustbelt document -p <crate> --write`, and read the document: does it
   say what the business does? A wrong arrow or a missing policy shows there before anywhere else.
   The gate `document` stands before the tests and Verus, so write it before every `check`.
4. `trustbelt check -p <crate>`. Read the first message only; it stands at your line, says what is
   wrong and shows what to write. Fix that, and run steps 3 and 4 again.
5. Done when `trustbelt check` (the whole workspace) ends `check: all 6 gates passed`. Report its
   summary with the `verified` counts; never say "it verifies" without them.

A plain `cargo build` that passes proves nothing: it erases specifications and proofs.

## Where a rule lives

| The rule | Where it is written |
|---|---|
| Of what one state holds: an open order has a line | the `invariant` of that state, with a value it refuses (`refuses`) |
| Across aggregates: a paid order has its parcel, one open loan per person | an invariant of the context (`invariants`), with a context it refuses; a command whose chain could break it is rejected by its own decision, with an error of its own: nothing after the first step rejects a command, so the first link carries the fact the later one needs and rejects on it (the lender's `AcceptOffer` and `BookRoom`, `BookFull`), or an invariant holds what the later link needs |
| What a command must know of other aggregates before it decides: the applicant has no open loan | a field of the command declared `from facts` (`card_use: CardUse from facts`), and a fact that holds it true (`facts:` and an equality that says what it equals, `(command.card_use == CardUse::Taken) == members.any(..)`; `facts: none` on a command that needs none, which a field `from facts` refuses): the application reads it from the context, the unit of work checks it against the tables and turns the command away when it is false; the rule itself is still an invariant, since nothing finds a fact left `none` where no field says so. Of each element of a list the command carries, against a table: `command.members.all(\|member: MemberId\| match members.get(member) { .. })` (the tool hire's `Accredit`); where no form says it, a question written by hand, `spec_joined(members, command)`, a `spec fn` with a doc comment and its code over `&Table` (`Enrol`) |
| A limit many commands share: a capacity, a balance, a quota | a count held by one aggregate, which a command issued `now` adds to; the first link of its chain carries the fact that the count has room and rejects past the limit with an error of its own (the lender's book, `BookRoom`, `BookFull`); that the count matches what the other aggregates hold is an invariant of the context, through a helper over a listed table, the frame's `sum_along` of the domain's measure (the lender's `outstanding_of`), carried across a step by the frame's `lemma_sum_along_changed` and `lemma_sum_along_created`, and read in a context written out through `broadcast use lemma_sum_along_one;` ([proofs.md](proofs.md), "A sum along a listed table") |
| An element taken off a list, or another put in its place: the line of this item off the order | a condition, not a place, since a list has none: `without` and `replacing` in a decision's event (`rack.tools.without(\|held: Tool\| held.id == command.tool)`); what `all` says of every element holds across them by the frame's lemmas, and of a replacement where the decision holds it of what replaces (`trustbelt explain command`) |

## The rules that bind you

- **Never weaken a statement to make a proof pass.** A statement is what a block says: the
  invariants of states and the values they refuse (`invariant`, `refuses`), `handles`, `initial`,
  `terminal`, `steps left`, `may become`; the `events`, `errors`, `decide` and `examples` of a
  command; `sent by`, `facts`, `answered by`, `waiting`, `policies`, the invariants of the
  context and the contexts they refuse; a `scenario!`; and a helper formula (`spec fn`) a block calls. Changing one to get past an error,
  making an invariant `true`, deleting an example or a scenario, or rejecting a command where it
  would break an invariant is the failure the framework exists to prevent.
- **A contradiction is a result.** If the feature asked for breaks an invariant or another
  statement, stop and report it: "this contradicts `one_open_loan_per_person`", with the case.
  Changing the statement is a person's decision, never yours.
- **Nothing by default, and nothing twice.** Every field and row that holds a decision is
  written, in its order, also when it is nothing (`errors: none`, `waiting: none`, `invariants:
  none`, `facts: none`, `answered by nothing`, `Paid | Closed => nothing`). What follows from
  another line, or what Verus proves either way, is not written, and the block refuses it with
  what to do (`steps left` after `terminal: none`, a row of a terminal state, `later: []`, `rest:
  as before`). No `_` arm over a state or a value of the domain, no `Default`.
- **No bare number, `bool` or text.** Each is a type of `value_objects!` (`Quantity(u16)`, a choice
  `Payment { Succeeded, Failed }`, `Address(Text);`); write a constant (`Quantity::NONE`), an
  operation (`quantity.at_least_one()`) or a comparison of two values of one number
  (`after.attempts <= before.attempts`), and never `.0`. Example data writes `ItemId(1)`.
- **Only the blocks.** By hand, in `verus!`, only a `proof fn`, a `spec fn` (a helper a block or
  a proof uses) and the code of a formula. No `impl`, type, trait, macro, test, I/O, clock or
  randomness in a domain crate. Never `assume`, `admit` or `external_body`, and no
  `#[verifier::..]` attribute but the few the rule `escapes` lists.
- **What the domain needs arrives as a value; what it wants done leaves as an event, a request
  (`outside`) or a command.** Time is a value a command carries.

## Reading a refusal

The gates run in order: format, the rules, Clippy, the document, the tests, Verus. A message of
the rules names the rule (`known: path:line: ..`); `trustbelt explain <rule>` shows a case it
accepts and one it rejects. Fix the earliest message first; `reached` (a state, a command or a row
of `policies` nothing reaches or shows) speaks only once the names are right.

When Verus refuses, its message stands at the line of your block and says what it means
("the example of `Paid` does not walk its arrow"). [failures.md](failures.md) has a row for each
obligation: what you wrote, where Verus points, what it says, what it means, what to do. Then:

- `trustbelt verify --explain -p <crate>` opens a failed condition and marks the part that broke.
- `trustbelt expand -p <crate> <Block>` prints what a block becomes, the names a proof reads.
- A failure in a scenario's `then:` or `events:` is usually the block being right and the
  scenario being wrong, or the reverse: decide which from the business, not from the message.
  `then:` names only what changed (`Order::Open { attempts: Attempts::TWO, ..before }`), an ending
  states values and calls no operation, and a list too long for a line is written one entry a
  line.

## When a proof is needed

Name no lemma in the command's row first: the block writes the proof of a command none of whose
events issues anything at once. A lemma by hand, named in the row after `proved by`, is needed where
a row of its events issues `now` or `attempt`, alone or in `each`, or where Verus names an invariant
at the command's row. Then read [proofs.md](proofs.md): the statement every such lemma has, the
names it reads, the frame's lemmas, the templates; copy the one of your shape, keep it small, begin
it `hide(<Shop as BoundedContext>::step); broadcast use group_context;`. Where the frame's lemmas do
not carry an invariant across the chain in a few lines, write the step as a `proof fn` of your own
beside the proof. Where an arrow, a way of `may become`, `steps left` or an operation fails and the
block is right (a product Verus does not find), its message says what to name after `proved by`.

## What a domain cannot hold

Each limit is a limit of the release, refused where it is written or met as below. Write what the
table says instead, tell your person which limit the business met, and go on.

| The business needs | The limit | Write instead |
|---|---|---|
| a map, a set | no block has one | a table of the context (`orders: Order by OrderId`); a list of records read with `first`; a list of the block, and `has` before `with` |
| a long list or text | a list holds at most 32 elements; a text at most 255 bytes, compared and stored, never read into | a table of aggregates keyed by the owner and a number (`instalments: Instalment by InstalmentKey`); a key of the long text, which lives outside the domain |
| one element of a list, by its place | a list has no places | by a condition: `first` reads one, `without` takes one off, `replacing` puts another in its place; or the element as an aggregate of its own, read by key |
| a list kept in order, or without repeats | no operation says it | `has` before `with` for no repeats; for an order, a table keyed by the owner and a number |
| the time, a clock | none in a domain | a value the command carries (`Day(u32);`) |
| a context that asks nothing outside | `requests: none` does not verify | one request that no row sends |
| a fact that the elements of a list fit one aggregate together (two lines to one account) | a fact over each element speaks of the context before the command, each element alone | a question written by hand that adds the elements up (`trustbelt explain bounded_context`), and a proof by hand that carries the sum |
| an `each` inside an `each` in a row of `policies` | refused at the inner `each` | the event carries the inner elements in a list of their own |
| a scenario of a long chain | a line is walked as far as 20 events, a chain of another shape depth first as far as 7; a `rejected:` scenario only a level in | the command at once first in its row, which makes a line; fewer elements in the scenario's data; or the ending proved by hand, `proved by lemma_..,` ([proofs.md](proofs.md)) |
| a very large context | at most 150 commands, refused at the context's name past that; `trustbelt verify` gives Verus fewer threads over 80 | two contexts that share a crate of values |

## When to stop and ask

- The feature contradicts a statement (above).
- A rule of the tool seems wrong for the business. Say which and why; do not work around it.

## Files beside this one

`trustbelt skill --write` writes them with this page; `trustbelt explain` prints the pages.

- [forms.md](forms.md): every form of every block, what `trustbelt explain <block>` prints.
- [shop.rs](shop.rs): the shop, the smallest complete domain: read it first. The other examples
  named here (the lender, the tool hire, the pair) are quoted where a page needs them.
- [proofs.md](proofs.md): writing a proof by hand (`trustbelt explain proofs`).
- [failures.md](failures.md): where Verus refuses a domain, and what to do (`trustbelt explain
  failures`); a fault of a block, and where to report it.
- [changes.md](changes.md): the forms each release renamed, removed or added, and what to write
  now (`trustbelt explain changes`): read it after installing another release.
