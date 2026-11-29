<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs start`. -->

# start: How a domain is begun and changed: the loop of a change, step by step.

TrustBelt is a framework for business applications in Rust, built for teams where agents write
the code. A domain crate is one bounded context, written in five blocks and in nothing else but a
few proofs by hand. Each block writes the implementations of the frame's traits, and Verus proves
them against obligations the frame states once, so a change that breaks a rule of the business
does not verify. What you write is read by a person as written, or in the document generated
from it (`DOMAIN.md`); what they read is what Verus proves. Everything around the domain, the
store, the web, the queue, stays the user's choice.

A larger domain is several bounded contexts, each a crate of its own, tied and joined into one:
`trustbelt docs blocks several`.

## install: Installing the tool, the root manifest of a workspace, and the pinned Verus.

From crates.io, in a repository of your own. It needs `rustup`, and a network connection once.

```sh
cargo install trustbelt --locked
```

The root `Cargo.toml` of the repository states the workspace, a lint table and the pins of Verus,
which the tool reads and has no default for:

```toml
[workspace]
resolver = "3"
members = []

[workspace.lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(verus_only)"] }

[workspace.metadata.trustbelt.verus]
release = "0.2026.11.02.8bf68ee"
toolchain = "1.99.1"
vstd = "0.0.0-2026-11-01-0251"

[workspace.metadata.trustbelt.verus.sha256]
arm64-linux = "bc28850dd5efd1679a4cf4ffd3309921c3523c69fa4757079e5d12d4122d400d"
arm64-macos = "3086974d1afebf8b9f6fee2939b626486a12248c0dab528b9262ea652b863326"
arm64-win = "736715248fd3a3299a837bc41a4d12b8006cec61d443baf542dbf04acdd8a8b6"
x86-linux = "f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c"
x86-macos = "c43dc9bac0a35a7551ffd56c838abe6145b85867b50506200631eccf221acd2e"
x86-win = "221f471d5925c4b55362cbd20a1bb15333338962902c2283b3f2b4d4c8930456"
```

A domain crate takes its lints from the workspace, and the blocks write `#[cfg(verus_only)]` on
what the plain build erases, so the lint table declares that condition; add any lint of your own
beside it. The pins are those the frame of the release was proved with, and any command that
reads a workspace prints them when they are missing. Then:

```sh
trustbelt setup    # the pinned Verus into ~/.trustbelt, checked by sha256, and the pinned toolchain
```

Next: `trustbelt docs start new`

## new: A new domain crate that passes every gate as written, and how to grow it.

```sh
trustbelt new desk               # writes desk/domain, the crate desk-domain, and adds it to the workspace
trustbelt check -p desk-domain   # the six gates on it: all pass, Verus included
```

It holds one aggregate of two states, one external command with its event and its error, the
bounded context, `Desk`, and a scenario that starts from nothing, each with its doc comment, and
its document, `DOMAIN.md` and `DOMAIN/item.md`. Every name but `Desk` is a placeholder (`Item`,
`Place`, `Customer`, ..): rename it to what the business calls it, a block at a time, and grow it,
a change at a time (`trustbelt docs start loop`).

To change an existing domain, read its `DOMAIN.md` first, then the blocks you will touch.

## loop: The loop of a change, step by step, each step with its command.

1. Say the change in the business's words first: which state, which event, which rule. Where each
   rule is written: `trustbelt docs blocks where`.
2. Change one block, or one block and what names it, with a doc comment on everything you add.
   Read the block's pages before you write it (`trustbelt docs blocks`).
3. `trustbelt fmt`, then `trustbelt document -p <crate> --write`, and read the document: it is
   what a reviewer reads. Does it say what the business does? A wrong arrow or a missing policy
   shows there before anywhere else. The gate `document` stands before the tests and Verus, so
   write the document again before every `check`.
4. `trustbelt check -p <crate>`. Read the first message only: it stands at your line, in the words
   of the blocks, says what is wrong and shows what to write (`trustbelt docs start refusal`). Fix
   that, and run steps 3 and 4 again.
5. Done when `trustbelt check` (the whole workspace) ends `check: all 6 gates passed`. Report its
   summary with the `verified` counts; never say "it verifies" without them.

A plain `cargo build` that passes proves nothing: it erases specifications and proofs. Never
weaken a statement to make a proof pass: an invariant, a decision, an example or a scenario that
stands in the way is a result to report, not to edit (`trustbelt docs start principles`).

## principles: What binds every domain: the statements, nothing by default, only the blocks.

- **Never weaken a statement to make a proof pass.** A statement is what a block says: the
  invariants of states and the values they refuse (`invariant`, `refuses`), `handles`, `initial`,
  `terminal`, `steps left`, `may become`; the `events`, `errors`, `decide` and `examples` of a
  command; `sent by`, `facts`, `answered by`, `waiting`, `policies`, the invariants of the
  context and the contexts they refuse; a `scenario!`; and a helper formula (`spec fn`) a block
  calls. Changing one to get past an error, making an invariant `true`, deleting an example or a
  scenario, or rejecting a command where it would break an invariant is the failure the framework
  exists to prevent.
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
  `#[verifier::..]` attribute but the few the rule `escapes` lists (`trustbelt docs rules
  escapes`).
- **What the domain needs arrives as a value; what it wants done leaves as an event, a request
  (`outside`) or a command.** Time is a value a command carries.

## refusal: Reading a refusal: the gates in order, the first message, and what Verus says.

The gates run in order: format, the rules, Clippy, the document, the tests, Verus. A message of
the rules names the rule (`known: path:line: ..`), and the check names the page of each rule it
found (`trustbelt docs rules known`), with a case it accepts and one it rejects. Fix the earliest
message first; `reached` (a state, a command or a row of `policies` nothing reaches or shows)
speaks only once the names are right.

When Verus refuses, its message stands at the line of your block and says what it means ("the
example of `Paid` does not walk its arrow"). `trustbelt docs failures` has a page for each
obligation: what you wrote, where Verus points, what it says, what it means, what to do. Then:

- `trustbelt verify --explain -p <crate>` opens a failed condition and marks the part that broke.
- `trustbelt expand -p <crate> <Block>` prints what a block becomes, the names a proof reads.
- A failure in a scenario's `then:` or `events:` is usually the block being right and the
  scenario being wrong, or the reverse: decide which from the business, not from the message.
  `then:` names only what changed (`Order::Open { attempts: Attempts::TWO, ..before }`), an ending
  states values and calls no operation, and a list too long for a line is written one entry a
  line.

## ask: When to stop and ask your person, and when to go on.

- The feature contradicts a statement (`trustbelt docs start principles`): stop, and say which
  statement and in which case.
- A rule of the tool seems wrong for the business: say which and why; do not work around it.
- The business meets a limit of the release: write what its page says instead, tell your person
  which limit the business met, and go on (`trustbelt docs limits`).
- A message says the fault is the block's and not your text's: report it, and change no statement
  to get past it (`trustbelt docs failures fault`).
