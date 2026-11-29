# TrustBelt

TrustBelt is a framework for business applications in Rust, built for teams where agents write
the code. It gives a rigid architectural frame and little else: the business is described in a
domain layer proved with [Verus](https://github.com/verus-lang/verus), and every technology
around it stays the user's choice.

The tool prints the documentation of its release a small page at a time (`trustbelt docs`). The
prose of each of its areas stands here, a page of `docs/` whose headings are the tool's pages, and
the tool carries a copy of each; the forms of the blocks and the rules it writes from its own
code. An agent with no skill installed starts at `trustbelt docs`; the skill an agent may install,
[`skills/trustbelt-domain`](../skills/trustbelt-domain/SKILL.md), is one page that sends it there.

- [Start here](start.md) (`trustbelt docs start`): from nothing to a domain that passes every
  gate, and the loop of a change.
- [The blocks](blocks.md) (`trustbelt docs blocks`): where each rule of the business is written,
  and what nothing by default means; the pages of each block and form come from the blocks'
  reference.
- [The rules](rules.md) (`trustbelt docs rules`): what a rule of the tool is and which kinds of
  crate each holds for; the page of each rule comes from the tool's registry.
- [Writing a proof](proofs.md) (`trustbelt docs proofs`): when a domain needs a proof by hand,
  and how to write one.
- [Where Verus refuses a domain](failures.md) (`trustbelt docs failures`): for each obligation
  that can fail in a domain crate, where Verus points, what it says, what it means and what to do.
- [What a domain cannot hold](limits.md) (`trustbelt docs limits`): the limits of the release,
  and what to write instead.
- [Writing a store](writing-a-store.md) (`trustbelt docs store`): what a store does around a
  domain, in plain Rust, for the author of an adapter.
- [The application layer](application.md) (`trustbelt docs application`): what connects the
  world to a domain, in plain Rust, and what an adapter does.
- [What each release changed](changes.md) (`trustbelt docs changes`).
- [The domain layer](domain.md): the five blocks a domain is written in, what each becomes and
  what Verus proves of it, and a worked example that adds a command to the shop step by step.
- [Making a release](release.md): for a maintainer, what a release owes the domains written
  with the one before it, and the rehearsal of the six crates as a user meets them, before
  anything is published.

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
   Only the domain is proved: what stands around it is plain Rust.

## The architecture

Ports and adapters, with a CQRS-like split: commands go through the domain, queries read. Event
sourcing is never required, and what it needs is proved: every step of a bounded context is the
context before it with the step's one event applied to the aggregate it names, and nothing else
changed, so the context a history of commands reaches is the initial context with the whole journal
replayed ([domain.md](domain.md), "Carrying a command out"). A store keeps the journal; nothing is
proved of it, and no store that keeps only the events is built.

**Only the domain is proved.** The domain is consistent given the data passed in from outside:
what a store hands it was written by the domain's own chains, and what an application sends it is
what the sender said. Nothing beyond the domain is proved: it rests on Rust's types and on whoever
builds the application. Proving what stands beyond the domain made the frame rigid and bulky, and
an author could not build what they needed without a change of the frame.

| Part | Proved with Verus? |
|---|---|
| values, aggregates, commands, invariants, policies, scenarios: the domain crates, and the frame's `aggregate`, `decider`, `process`, `policy`, `context`, `list`, `text`, `table` | yes |
| a chain carried out in memory: a command, its event, everything its policies issue at once (`work::carry`, the working set a block writes) | yes: it is what the domain does |
| the check of a command's facts, generated from the fact's text with the port's questions | yes, against the questions; what a store answers to them is trusted |
| the store, the write, replies kept and commands sent again, the outbox and its delivery, commands put off, the application that turns what someone sent into a command | no: plain Rust, in `trustbelt-application` or in code of your own |

```mermaid
flowchart TD
  subgraph proved["Proved with Verus"]
    D["Domain: value objects, aggregates, commands, the bounded context and its invariants, written in the frame's five blocks"]
    W["A chain carried out in memory: the working set over the context's port, work::carry"]
  end
  subgraph plain["Plain Rust"]
    A["Application: a named method for each thing the world asks; the skeleton in trustbelt-application, the lender's written by hand"]
    S["Store: the port's bodies, the write, the replies, the outbox; the reference in memory, a store on demand"]
    B["Boundary, the user's: HTTP, CLI, jobs; the lender's controller in memory stands in for one"]
  end
  T["Conformance kit: the same random operations on a store and on the reference; built for the store"]
  B --> A
  A --> W
  W --> D
  W -->|"the port: trusted to keep its conditions"| S
  T --> S
```

| Layer | What it is | Status |
|---|---|---|
| Domain | a crate for each bounded context, written in the frame's blocks, and crates of shared values between them | built, proved: the frame (`crates/trustbelt-domain`), its macros (`crates/trustbelt-macros`, `crates/trustbelt-dsl`), `example/shop/domain`, `example/grammar/domain`, `example/lender`, `example/pair` (two contexts and their shared values; the delivery between them is not built) and `example/hire` (the tool hire as four contexts, two ties and the whole, proved as one bounded context) |
| Unit of work | a command carried out as one chain: the command and everything its policies issue at once, in memory | built, proved, in the frame: `work::carry` and the working set `bounded_context!` writes |
| Ports | a domain reaches a store through named methods that take parameters and nothing else, which `bounded_context!` writes for each context (`ShopPort`: a read and a write for each table, a question for each walk of a whole table a fact makes, each walk of a list that reads a table and each question written by hand); an adapter writes the body of each | built; the port that holds a context in memory (`ShopInMemory`) is proved against each method's condition, a store's own port is trusted to keep them |
| Store | the port's bodies, the one write of a command, the replies, the outbox | plain: the skeleton `store::Store` and the reference `memory::Memory` in `crates/trustbelt-application`; a store that loads on demand, over maps (`example/on-demand`); no store on a database |
| Application | what connects the world to a domain and holds no decision of the business: a named method for each command an actor sends, each answer that comes later and each step of delivery | plain: the skeleton (`application`: `Said`, `send`, `send_answer`, `Outside`, `deliver_at`, `deliver_next`, `give_up`) in `crates/trustbelt-application`; the lender's written by hand with its controller (`example/lender/application`); its blocks: not built ([application.md](application.md)) |
| Conformance kit | runs one sequence of operations on a store and on the reference and compares | the store: built (`crates/trustbelt-conformance`, [conformance.md](conformance.md)), run on `Memory` against itself and on the store on demand against `Memory`; others: not built |
| Adapters, boundary | the user's choice, and their make is not prescribed: a database, HTTP, a queue, a command line | not built; the lender's controller drives its application in memory as an adapter would |
| CLI | setup, the gates, what a block becomes, a new domain crate, and its documentation a page at a time (`trustbelt docs`): every form of a block, every rule, the proofs and failures | built: `crates/trustbelt` |

The freedom is at the edge. Inside the proved crates the code is synchronous Rust that Verus
accepts, and it calls nothing without a specification. That limit is the price of the proof and is
not hidden. An asynchronous driver wraps the synchronous code: it calls it from a blocking task, or
behind a lock.

### The layers above the domain

**Decided and built.** The world reaches a domain through named methods that take values of the
domain, as a domain reaches a store through the named methods of its port. A command is sent by
what its sender said: the fields read of the world come through a port of the application, and the
facts are read by the unit of work that carries the command out, so the application never answers
`Untrue`; sent again by the same actor saying the same, it gets the reply it got. A request of the
domain is handed to the system that carries it out, through a named method for each, and the
application says which answer answers which request, with the request's key in it. A read shows a
person what they may see of what is stored.

What every application shares is a skeleton in plain Rust (`trustbelt-application`), which an
author may use, replace or leave. An application is first written by hand, on the lender
(`example/lender/application`), and the blocks are drawn from it later. Who a sender is belongs to the adapter. Real adapters are not built for
now, and their make is never prescribed; only references in memory are built, to prove and test
against. [The application
layer](application.md) says all of it.

**A direction, not built.** The layer above the domain will be written in blocks, as the domain
is, that fit the domain exactly; what is open in them is in [BACKLOG.md](../BACKLOG.md), item 2.
Each carries a good practice and makes its opposite impossible to write:

- no domain object stored as it is: what is stored is a record of its own, with a mapping (not
  built);
- every kind of answer is handled: a rejection, a conflict, something still awaited (by hand on the
  lender: its controller names every outcome, with no wildcard arm);
- a scheduled job is one more source of commands, like a request, and nothing else (by hand on the
  lender: the clock is a system that takes `WakeOn`, and its wake-up is the answer at that place);
- nothing is done twice: every command has an identifier, in and out (built in the skeleton: a
  command sent again gets the reply kept, and the answer to a request has the identifier of its
  place);
- a queue is a table of an ordinary database (not built).

The aim is a business application on the fewest technologies, fit for the nine companies in ten
that are not a search giant and need something simple, reliable and cheap, built by weak
programmers and cheap agents inside a frame that does not let them forget. The layer above the
domain only connects the world to it and holds no decision of the business; its blocks are tables
of correspondence that types and the compiler hold. Nothing in it may stand in the way of growing
later into many services.

What the blocks will be (none is built), and what the slice by hand settled of each:

| Block | An agent writes | The skeleton does | Settled by hand on the lender |
|---|---|---|---|
| Entry | where a request comes from, who may send it, how its fields become the command, the answer for each outcome | the permit, carrying it out, the repeat after a conflict, never twice (built: `send`) | a method of `Lending` and a `Said` for each command: what the sender says, what is read of the world, which facts are read; who sent it is the adapter's |
| Call out | which system carries a request of the domain out, how its answer becomes one of the commands the request's `answered by` names, what to do when it fails | delivery, repeats, the answer counted once (built: by place, `deliver_at`, and one not delivered, `deliver_next`; the loop is the adapter's) | `Outside` for the lender: a system and a named method for each request, and the key of an answer taken from its request |
| Read | which aggregates an answer is built from, and who may see it | | one read by key: a port, and the reference store reading what it holds |

A timer is a call out to the clock. No `serde` in a domain crate: the stored records, their
versions and the translation to domain types and back live in the adapter's crate. The store for
real (PostgreSQL behind the port of a context, against the reference) stands first in the backlog
and waits: real adapters are not built for now.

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

- **Everything beyond the domain.** Only the domain is proved: its blocks, and a chain carried out
  in memory. The store, the write, the replies kept, the outbox and its delivery, the commands put
  off and the application are plain Rust, and rest on Rust's types and on whoever builds them. The
  domain is consistent given the data passed in: a store whose tables only the domain's chains
  write, and an application that sends what its sender said. The check of a command's facts is
  generated from the fact's text and proved against the port's questions; what a store answers to
  a question is trusted, and the conformance run tests it ([conformance.md](conformance.md)).
- **The statements.** A proof ties code to its statement and nothing more. Whether the statement
  is the right rule is a person's judgement.
- **Verus and its solver.** Neither is itself verified.
- **A record of a proof.** `verify` proves a crate again only when something it was proved from
  changed since its record under `target/trustbelt/proved/`; a record is trusted as `target/` is,
  since anything that can write there can write one. `--again` proves every crate from a clean
  state, trusting no record: a gate that must not trust the machine runs it.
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
  | `declared` | a manifest's `[package.metadata.verus]` holds `verify` alone, so Verus treats each crate as the rules do; the line `layer`, of a kind of crate that is gone, is refused with what to write now |
  | `manifest` | a domain crate depends on `vstd`, the frame, its macros, crates of shared values and what its tie or `joins` names alone, so no rule of the business rests on a store, an application or anything plain |
  | `tied` | each row of a `joins` names its context's tie, none is left out, ties run to contexts after their own, and every entry a context opens is issued by a tie, so no fact a tie states is left unchecked and no invariant across unproved |
  | `plain` | a plain crate (a store, an application, an adapter, a crate of tests) implements no trait of the frame and calls no block, so the domain is written once, in the blocks the other rules read |
  | `patches`, `provenance` | no `[patch]` or `[replace]` in the root manifest, and everything a proved crate builds on is of the workspace or from crates.io with a checksum, so no `vstd` with a lemma that proves `false` is proved with |
  | `unstated` | what the blocks write has the names the frame assumes (kinds, arrows, errors, external kinds, `meets`) |
  | `parts` | every part of a bounded context is read by the block that declares it, so no part is text Verus never sees |
  | `reached` | every state, command and aggregate is reached, read from the arrows drawn, and every row of `policies` that issues something is shown by a scenario that names its event |
  | `macros` | the macros the workspace builds its blocks with are, file by file, the ones the tool reads them with; `check`, `verify`, `expand` and `document` hold it before they read anything |

- **Liveness is not proved.** The frame proves that a process cannot loop for ever and that a
  process in a terminal state stays there. That a message or a timer arrives is the runtime's
  promise.

## The command line

`trustbelt` is the one tool an agent needs; the repository has no scripts. It is published on
crates.io with the frame, its macros, the skeleton around a domain (`trustbelt-application`) and
the conformance run, six crates at one version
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
  fails a rule that lacks either. `trustbelt docs rules` prints them.

The frame's procedural macros are the five blocks, a closed set; a domain declares none of its
own, and `trustbelt expand` shows what each block writes. No command adds a block to a crate:
`trustbelt docs blocks` shows every form of each, and an agent writes it.
