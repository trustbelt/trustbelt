# TrustBelt

TrustBelt is a framework for business applications in Rust, built for teams where agents write
the code. It gives a rigid architectural frame and little else: the business is described in a
domain layer proved with [Verus](https://github.com/verus-lang/verus), and every technology
around it stays the user's choice.

- [Start here](start.md): from nothing to a domain that passes every gate, and the skill an
  agent follows to write one ([`skills/trustbelt-domain`](../skills/trustbelt-domain/SKILL.md)).
- [The domain layer](domain.md): the five blocks a domain is written in, what each becomes and
  what Verus proves of it, and a worked example; every form of a block is printed by `trustbelt
  explain <block>`.
- [Writing a proof](proofs.md): when a domain needs a proof by hand, and how to write one.
- [Where Verus refuses a domain](failures.md): for each obligation that can fail in a domain
  crate, where Verus points, what it says, what it means and what to do.
- [Writing a store](writing-a-store.md): what a store promises with many writers, for the author
  of an adapter.
- [Making a release](release.md): for a maintainer, the rehearsal of the five crates as a user
  meets them, before anything is published.

## The problem

An agent adds a feature without knowing every rule the business already has. A lender allows one
open loan to a person; later someone asks for a loan as a referral reward, and the agent that
writes it has never heard of the first rule. Tests pass, because nobody wrote the test.

A person catches this by remembering. An agent remembers nothing between tasks, does not tire, and
uses whatever room the rules leave. So the frame has to hold the rules itself.

## The three principles

1. **A rule of the business is a statement in a block, and Verus proves the code keeps it.** An
   invariant of a state, a row of `may become`, an error of a command, a named invariant of the
   bounded context: each is written in a block of the domain crate. What a block's rule means may
   rest on a helper formula written by hand beside the blocks, which the rule calls (the lender's
   "one open loan per person" rests on `open_borrower`); such a helper is part of the rule, and
   the generated document prints it with its doc comment and as written, so a change of it shows
   there. A change that breaks a rule does not verify, and `trustbelt verify --explain` shows
   which rule broke: the author learns of the rule from the verifier, not from documentation. A
   person reviews the statements (when a command is rejected, what it does, the invariants of the
   bounded context), and agents write everything; the code under a statement needs no review,
   because Verus proves it meets it. A statement is never weakened to make a proof pass.
2. **Nothing by default, and nothing twice.** A domain is written in five blocks,
   `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and `scenario!`, and in proofs
   by hand, and in nothing else. Every decision is a required field of a block, and no field has
   a default: "nothing" is written. A field left out is a build error that names it and shows an
   example; what follows from another line is not written, and is refused where it is. What a
   block writes is held to the frame's traits when Verus runs: the plain build erases
   specifications and proofs, so a plain build that passes proves nothing.
3. **The frame carries what every domain shares.** Every condition (`requires`, `ensures`) is the
   frame's, so a domain cannot write a weak one. A command and everything its policies issue at
   once is one unit of work, whose boundary follows from the frame's types and is chosen by no
   author. Loops and orders of execution are proved once, in the frame. And the frame is traits
   and proofs: it names no database, no web server, no serialisation format, no async runtime.

## The architecture

Ports and adapters, with a CQRS-like split: commands go through the domain, queries read. Event
sourcing is never required, and what it needs is proved: every step of a bounded context is the
context before it with the step's one event applied to the aggregate it names, and nothing else
changed, so the context a history of commands reaches is the initial context with the whole journal
replayed ([domain.md](domain.md), "Carrying a command out"). No store that keeps only the events
is built, and the store's contract does not tie a store's context to its journal.

```mermaid
flowchart TD
  subgraph proved["Proved with Verus"]
    D["Domain: value objects, aggregates, commands, the bounded context and its invariants, written in the frame's five blocks"]
    A["Application, not built: a use case loads, decides, commits; each one is proved to be one step of the bounded context"]
    R["Reference adapters, in memory: the store built, other ports not"]
  end
  P["Port contracts: the only assumptions the proofs make about the outside"]
  subgraph edge["Not proved"]
    X["Adapters, not built: a database, a queue, a clock, an HTTP client, of the user's choice"]
    B["Boundary, not built: HTTP, CLI, jobs"]
  end
  T["Conformance kit: the same random operations on an adapter and on its reference; built for the store"]
  B --> A
  A --> D
  A -->|"proved assuming"| P
  R -->|"proved to meet"| P
  X -->|"assumed to meet"| P
  T --> X
  T --> R
```

| Layer | What it is | Status |
|---|---|---|
| Domain | a crate for each bounded context, written in the frame's blocks, and crates of shared values between them | built: the frame (`crates/trustbelt-domain`), its macros (`crates/trustbelt-macros`, `crates/trustbelt-dsl`), `example/shop/domain`, `example/grammar/domain`, `example/lender` and `example/pair` (two contexts and their shared values; the delivery between them is not built) |
| Unit of work | a command carried out as one chain: the command and everything its policies issue at once, in memory, then one atomic write | built, in the frame: `work::carry` and `store::execute`, both proved |
| Ports | traits with contracts; the store's is the one the proofs assume. A domain reaches a store through named methods that take parameters and nothing else, which `bounded_context!` writes for each context (`ShopPort`: a read and a write for each table, a question for each walk of a whole table a fact makes, each walk of a list that reads a table and each question written by hand); an adapter writes the body of each, and its one atomic write | the store: built (`store::Store`, and the port of each context); a clock, outbox delivery and others: not built |
| Reference adapters | in-memory models, proved against the port contracts | the store: built (`memory::Memory`, over the port that holds a context in memory, `ShopInMemory`, which the block writes and proves); others: not built |
| Application | whatever builds a command from a request, names its actor and gives it an identifier; the facts the command carries are checked by the unit of work and never taken on its word | not built |
| Conformance kit | runs one sequence of operations on a real adapter and on its reference and compares | the store: built (`crates/trustbelt-conformance`, [conformance.md](conformance.md)), run on `Memory` against itself and on a store that loads on demand, over maps (`example/on-demand`), against `Memory`; others: not built |
| Adapters, boundary | the user's choice; TrustBelt will keep one reference implementation of each, which the maintainers use themselves | not built |
| CLI | setup, the gates, the rules, every form of a block, what a block becomes, a new domain crate | built: `crates/trustbelt` |

The freedom is at the edge. Inside the proved crates the code is synchronous Rust that Verus
accepts, and it calls nothing without a specification. That limit is the price of the proof and is
not hidden.

### The layers above the domain: the direction (not built)

The direction is decided, the details are not; what is open in them is in
[BACKLOG.md](../BACKLOG.md). The order of work: the store for real first (PostgreSQL behind the
port of a context, against the reference), then the blocks above the domain.

They are blocks, as the domain is, and they fit the domain exactly. Each carries a good practice
and makes its opposite impossible to write:

- no domain object stored as it is: what is stored is a record of its own, with a mapping;
- every kind of answer is handled: a rejection, a conflict, something still awaited;
- a scheduled job is one more source of commands, like a request, and nothing else;
- nothing is done twice: every command has an identifier, in and out (inbox, outbox);
- a queue is a table of an ordinary database.

The aim is a business application on the fewest technologies, fit for the nine companies in ten
that are not a search giant and need something simple, reliable and cheap, built by weak
programmers and cheap agents inside a frame that does not let them forget. The layer above the
domain only connects the world to it and holds no decision of the business; its blocks are tables
of correspondence that types and the compiler hold. Nothing in it may stand in the way of growing
later into many services.

| Block | An agent writes | The frame does |
|---|---|---|
| Entry | where a request comes from, who may send it, how its fields become the command, the answer for each outcome | the permit, carrying it out, the repeat after a conflict, never twice |
| Call out | which system carries a request of the domain out, how its answer becomes one of the commands the request's `answered by` names, what to do when it fails | delivery, repeats, the answer counted once |
| Read | which aggregates an answer is built from, and who may see it | |

A timer is a call out to the clock. No `serde` in a domain crate: the stored records, their
versions and the translation to domain types and back live in the adapter's crate.

## How the domain works

A domain is written in five blocks. `value_objects!` gives every number and text a type.
`aggregate!` is a container of states, each with what it holds and its invariant. `command!`
decides: a command and an aggregate give one **event** of the aggregate, or an error, or nothing;
every arrow of an event has an example, and so has every error. `bounded_context!` holds every
aggregate in a table, says who may send each command, the **policy** of each event (commands of
the bounded context carried out at once, requests to external systems and to the clock, and, for
a stated reason, commands put off) and the invariants that hold across the aggregates.
`scenario!` is one command carried out in a stated bounded context, proved. Each block writes the
implementations of the frame's traits, and Verus proves them. A large bounded context may be
written in parts, in several files beside its aggregates; the blocks gather them into the one
block that declares it.

A command and everything its policies issue at once is one **chain**, carried out in memory and
written in one atomic write. The author of a domain chooses no transaction boundary: it follows
from the types. A rejection anywhere in the chain rejects the whole command. Each command that
starts a chain is proved to leave every invariant holding once the chain is done.

A person reads the blocks as written, or the document generated from them and the helper formulas
they call, and from nothing else: the arrows of an aggregate in the `events` of its commands, the
flow of the bounded context in `policies`. What they read is what Verus proves, so it cannot drift
from the code, and a change of behaviour shows as a change of a block, or of a helper it calls, in
the same diff. The document, in each domain crate an index, `DOMAIN.md`, and a file for each
aggregate in `DOMAIN/`, draws the same blocks as Mermaid diagrams with tables under them and
prints each such helper as written (`trustbelt document`); a gate of `check` fails when a file of
it is not what the blocks and their helpers give today, and it is never an input to a proof or a
rule.

A bounded context is never loaded. It is the model the proofs reason about; at run time a unit of
work holds in memory only the aggregates its command needs, each asked of the store when something
first reads it, through the port of the context: named methods that take parameters and nothing
else, which `bounded_context!` writes and a store implements with the queries of its choice. What a
decision must know about other aggregates arrives as a fact in its command, written as before
(`members.any(..)` is what the question means, and `command.lines.all(..)` that reads a table by
key for each element), and the unit of work checks the fact against what the store shows before
any decision, and again on every repeat: a read by key, or a question the store answers as it can,
from an index. Where no form says what a fact needs, it names a question written by hand, a helper
formula and its code beside the blocks, which Verus holds to each other. The reference store holds the whole context in memory and
answers each from it, proved; a store that loads on demand, over maps, is held to it by the
conformance run.

The details, what each block becomes and a worked example are in [domain.md](domain.md).

## What is trusted, and what is not proved

- **The statements.** A proof ties code to its statement and nothing more. Whether the statement
  is the right rule is a person's judgement.
- **Verus and its solver.** Neither is itself verified.
- **What Verus is not shown.** Code outside `verus!` and callers in plain Rust are not proved, and
  some `verifier::` attributes pass `--no-cheating`. [The domain page](domain.md) lists what was
  demonstrated to get through and what is to refuse it.
- **The macros** (`trustbelt-dsl`, which `trustbelt-macros` calls), not proved. Where an
  obligation of the frame crosses what a block wrote, Verus catches a mistake of the macro; the
  definitions a block writes from the author's text (`consistent`, `transition`, `permitted`,
  `truthful`, `awaited`, `asked_for`, `reaction`, `sound`, `steady`, `step`, `applied`) are
  trusted to say what that text says. The tests of the macros (`crates/trustbelt-dsl/src/tests.rs`)
  hold, for each place of each block where the author writes a condition, a value or a decision,
  that a text written there stands in the function it becomes, as formula and as code where both
  are written; `trustbelt expand` shows the rest. The generated document (`DOMAIN.md` and
  `DOMAIN/`) is trusted the same way to say what the blocks and their helpers say.
- **The tool's rules that hold what Verus cannot state**, each a scan of the source or of the
  manifests trusted to be complete. `check` runs every rule, and `verify` alone runs every rule
  too, before Verus, on the crates it proves:

  | Rule | What it holds |
  |---|---|
  | `unparsed` | every file parses and every block expands, so no text escapes the other rules unread |
  | `blocks` | a domain crate holds only blocks and, by hand, proofs, helpers and the code of a formula, so no implementation escapes the frame's obligations |
  | `unverified` | no code stands outside `verus!` or outside what the rules read |
  | `escapes` | no `assume` or attribute makes Verus accept what it did not prove |
  | `hidden` | Verus and the plain build compile the same code: a name imported for Verus alone stands only where the plain build erases the code |
  | `declared` | a manifest's `[package.metadata.verus]` holds `verify` alone, so Verus treats each crate as the rules do |
  | `plain` | a plain crate implements only the store's contract |
  | `patches`, `provenance` | no `[patch]` or `[replace]` in the root manifest, and everything a proved crate builds on is of the workspace or from crates.io with a checksum, so no `vstd` with a lemma that proves `false` is proved with |
  | `unstated` | what the blocks write has the names the frame assumes (kinds, arrows, errors, external kinds, `meets`) |
  | `parts` | every part of a bounded context is read by the block that declares it, so no part is text Verus never sees |
  | `reached` | every state, command and aggregate is reached, read from the arrows drawn, and every row of `policies` that issues something is shown by a scenario that names its event |
  | `macros` | the macros the workspace builds its blocks with are, file by file, the ones the tool reads them with; `check`, `verify`, `expand` and `document` hold it before they read anything |

- **The store's contract** (`store::Store`): the commands written to a store take effect one after
  another, in some order, each on everything before it; a read may show what other writers did
  since the last call, and a write succeeds only on the bounded context its unit of work was
  opened on. That other writers keep the bounded context sound is assumed. The in-memory store is
  proved to keep the contract; a real store is trusted to, and the conformance run gives evidence
  for that, never proof ([conformance.md](conformance.md)). [Writing a store](writing-a-store.md)
  says what an adapter promises.
- **Liveness is not proved.** The frame proves that a process cannot loop for ever and that a
  process in a terminal state stays there. That a message or a timer arrives is the runtime's
  promise.

## The command line

`trustbelt` is the one tool an agent needs; the repository has no scripts. It is published on
crates.io with the frame, its macros and the conformance run, five crates at one version
(`cargo install trustbelt --locked`, then a root manifest as [the start page](start.md) shows), and
each names the others at exactly that version: a workspace takes them at one release. In a
checkout of this repository it is run as `cargo run -q -p trustbelt --`. What a maintainer does
before a release is [its own page](release.md).

Its commands, each in a line, are in [its README](../crates/trustbelt/README.md), and `trustbelt
<command> --help` says the rest. Three choices shape it:

- **It is built from ready-made crates** (`clap`, `cargo_metadata`, `ureq`, `zip`, `sha2`,
  `verus_syn`, `verusfmt`), and from the frame's own `trustbelt-dsl`, so the rules read a block
  as the macro expands it; it refuses a workspace whose macros are not that copy, byte for byte
  (the rule `macros`).
- **What it proves is what is built.** Cargo and Verus run in a cleared environment, and a
  workspace with a `.cargo/` directory, a `build.rs` in a proved crate, a `[patch]` or
  `[replace]` in its root manifest, or a package under a proved crate that does not come from
  crates.io with a checksum is refused.
- **A rule is an entry of a registry** with a case it accepts and a case it rejects, and a test
  fails a rule that lacks either. `explain` prints them.

The frame's procedural macros are the five blocks, a closed set; a domain declares none of its
own, and `trustbelt expand` shows what each block writes. No command adds a block to a crate: the
skill teaches an agent to write one, and `trustbelt explain <block>` shows its forms.
