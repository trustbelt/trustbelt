# Start here

TrustBelt is a framework for business applications in Rust, built for teams where agents write
the code. The business lives in a domain crate written in five blocks, each a field-by-field
statement of what the business does, with nothing left to a default. Each block writes the
implementations of the frame's traits, and Verus proves them, so a change that breaks a rule of
the business does not verify. A person reads the blocks, or the document generated from them, and
reviews the statements, not the code under them. Everything around the domain, the store, the
web, the queue, stays the user's choice.

An agent that writes a domain reads the skill first. It comes with the tool: `trustbelt skill
--write` writes it into your repository, `skills/trustbelt-domain/` unless you name another
directory (`--write .claude/skills/trustbelt-domain`), and `trustbelt skill` prints its page. In
this repository it is [`skills/trustbelt-domain/SKILL.md`](../skills/trustbelt-domain/SKILL.md).

## 1. Install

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
beside it. The pins are those the frame of the release was proved with, and the tool prints them
when they are missing. Then:

```sh
trustbelt setup    # the pinned Verus into ~/.trustbelt, checked by sha256, and the pinned toolchain
```

In a checkout of this repository the workspace is there already, with the frame and its macros
among its members: the tool is run as `cargo run -q -p trustbelt --`, and `new` writes a crate
that depends on them by path. Below, either is written `trustbelt`.

## 2. A new domain

```sh
trustbelt new desk               # writes desk/domain, the crate desk-domain, and adds it to the workspace
trustbelt skill --write          # writes skills/trustbelt-domain, the skill your agent reads
trustbelt check -p desk-domain   # the six gates on it: all pass, Verus included
```

It holds one aggregate of two states, one external command with its event and its error, the
bounded context, `Desk`, and a scenario that starts from nothing, each with its doc comment, and
its document, `DOMAIN.md` and `DOMAIN/item.md`. Every name but `Desk` is a placeholder: rename it
to what the business calls it.

## 3. The five blocks

| Block | What it is for | Its forms |
|---|---|---|
| `value_objects!` | every number and text the domain holds, each a type with a name: no bare `u64`, `bool` or `String` anywhere else | `trustbelt explain value_objects` |
| `aggregate!` | an aggregate: its states, what each holds and its invariant, and which states may follow which | `trustbelt explain aggregate` |
| `command!` | a command: each event with its arrow from a state to a state, each error, the decision, and an example of each event and error | `trustbelt explain command` |
| `bounded_context!` | the tables of aggregates, who may send each command, the policy of each event, what each state waits for, the invariants across aggregates; in parts for a large context | `trustbelt explain bounded_context`, `trustbelt explain part` |
| `scenario!` | one command carried out in a stated context, and all that comes of it, proved: the domain's tests | `trustbelt explain scenario` |

`trustbelt explain <block>` prints the block whole, each field in order with what it decides, and
every other form.

## 4. The loop

1. Edit a block: one change, said in the business's words, with a doc comment on what you add.
2. `trustbelt fmt`, then `trustbelt document -p desk-domain --write`, and read `DOMAIN.md`: it is
   what a reviewer reads. The gate `document` stands before the tests and Verus, so the document
   is written again before every `check`.
3. `trustbelt check -p desk-domain`.
4. Read the first message. It stands at your line, in the words of the blocks, and says what to
   write. A rule's message names the rule: `trustbelt explain <rule>` shows a case it accepts and
   one it rejects. Fix it, and go back to step 2.
5. A change is done when `trustbelt check` ends `check: all 6 gates passed`.

Never weaken a statement to make a proof pass: an invariant, a decision, an example or a scenario
that stands in the way is a result to report, not to edit.

## 5. A worked example

[A buyer cancels an order](domain.md#a-worked-example-a-buyer-cancels-an-order) adds a command to
the shop step by step, with what the tool says at each step. A test replays it on a copy of the
repository, so it is what the tool prints today.

## 6. When a proof is needed

Mostly never: the block writes the proof of an external command whose row in `commands` names no
lemma, as for one none of whose events issues anything at once. A command whose event issues
another command at once (`now`, `attempt`) needs a lemma by hand, named in its row after `proved
by`: [Writing a proof](proofs.md) (`trustbelt explain proofs`), with three templates.

## 7. When Verus refuses

Its message stands at your line and says what it means. [Where Verus refuses a
domain](failures.md) (`trustbelt explain failures`) has a row for every obligation: what you wrote, where Verus points, what it
says, what it means and what to do. `trustbelt verify --explain -p desk-domain` opens a failed
condition into its parts.

## 8. After another release

`trustbelt explain changes` lists the forms each release renamed, removed or added, and what to
write now; a form renamed or removed is still recognised for one release, and refused at your
token with what to write instead. Write the skill again (`trustbelt skill --write`), then run
`trustbelt check`.

The rest: [the domain layer](domain.md) says what each block becomes and what Verus proves of it,
and [the index](index.md) the approach and the architecture. The examples:

| Example | Read it for |
|---|---|
| the shop (`example/shop`) | read it first: one of everything |
| the lender (`example/lender`) | a crate of several files, a context in parts, facts across aggregates |
| the pair (`example/pair`) | two bounded contexts that share values |
| the tool hire (`example/grammar`) | not to read through: the forms `trustbelt explain` quotes that no other example writes (`attempt`, `later .. because`, a chain with an attempt) |
