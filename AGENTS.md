# TrustBelt: what an agent needs to know

TrustBelt is a framework for business applications in Rust, built for teams where agents write
the code. The business lives in a domain layer proved with Verus; everything around it is the
user's choice of technology.

Read before you change anything: [docs/index.md](docs/index.md), the sections of
[docs/domain.md](docs/domain.md) you will touch, and [BACKLOG.md](BACKLOG.md). When Verus refuses
a domain, [docs/failures.md](docs/failures.md) says what each obligation means and what to do.

## Who it is built for: an author who cannot change it

TrustBelt is a framework, and for whoever builds an application with it a finished product, as
Rails is for a web developer. The author of a domain, a person or an agent, installs a release.
They cannot change the frame, its macros or the tool, and they do not see this repository: not
`BACKLOG.md`, not `docs/`, not `example/`. With a release alone they must be able to build any
application, of any complexity. Hold every design, form, proof, message and document to that
author, before anything else:

- **A wall is a defect.** Where no block has a form for what a business needs, there is a way
  through that Verus still proves, written by the author in their own crate (a helper formula, a
  proof by hand, code proved equal to a formula), never a wait for the next release. A new form
  only makes shorter what could already be written.
- **A limit that remains is told at the author's line**, with its number and what to write
  instead, never met as a bare failure of the solver or of the compiler.
- **What an author reads stands alone**: a message, a page of `trustbelt docs`, the skill, a
  document a release ships. It never names `BACKLOG.md`, never says to change the frame or to wait for it,
  and never sends the reader to a file only this repository has.
- **What is said to you here is not said to them.** "The frame is missing a lemma: say so" and
  "a person decides" below are for whoever works in this repository. To an author the same case
  is: write it by hand, and go on.

Before you add or change a form, ask what an author does on the day they need the case next to
it, the one you did not think of.

## What is proved: the domain, and nothing beyond it

Verus proves the domain and stops there. The domain is consistent given data correctly passed in
from outside; what stands outside is plain Rust, held by Rust's types and by whoever builds the
application, and we trust them with it.

| Part | Proved |
|---|---|
| values, aggregates, commands, invariants, policies, scenarios | yes |
| a chain carried out in memory: a command, its event, everything its policies issue at once | yes: it is what the domain does |
| the check of a command's facts: the block writes it from the fact's own text and asks the store through the questions of the context's port | yes, the code against the fact; what a store answers is trusted |
| the store and its write, replies kept, the outbox and its delivery, commands put off, the application that turns what someone sent into a command | no |

- **Do not prove what is beyond the domain, and do not state a contract there to prove against.**
  Proving it is what once made the framework rigid and bulky: each proved contract at the edge
  was a wall an author could not move. Outside the domain give a skeleton an author may use,
  replace or leave, and types as strong as Rust allows.
- **A restriction stays only where something unproved would pass without it.** Inside the domain
  that is what the blocks and the rules are for. At its edge a restriction protects nothing and
  only takes from the author what they need: ask of each one what it protects, and delete it
  where the answer is nothing.
- **The domain gives out everything it decided**: each event, each error by its name with what it
  carries, that nothing happened. Nothing at the edge erases or narrows it.

## The three principles

1. **A rule of the business is a statement in a block, and Verus proves the code keeps it.** A
   person reads the blocks, or the document generated from them, and nothing else. Never weaken a
   statement to make a proof pass: a statement is whatever a block says, a helper formula (`spec
   fn`) a block calls, and an obligation of a frame trait. No `assume`, `admit`, `external_body`
   or `assume_specification` (the rule `escapes`). If a feature contradicts a statement, stop and
   say so: "this contradicts X" is a valid result, and changing a statement is a person's decision.
2. **Nothing by default, and nothing twice.** A domain crate is the five blocks and, by hand in
   `verus!`, proofs and helper formulas: a closed set, with one way to write each thing. A field
   or row that holds a decision is always written, also as `none` or `nothing`; what follows from
   another line is not written, and is refused. No `Default`, no wildcard arm over an enum of the
   domain, no bare number, bool or text. A new block or field is a change to the frame, which a
   person decides.
3. **The frame carries what every domain shares.** Every `requires` and `ensures`, the boundary
   of a command (a command and everything its policies issue `now` is one unit of work, and a
   rejection anywhere rejects it all) and the heavy proofs (loops, orders of execution) are in
   `crates/trustbelt-domain`, once. If a domain needs more than a few lines to carry an invariant
   across a chain, the frame is missing a lemma: say so. A domain crate depends on `vstd`, the
   frame, its macros and crates of shared values only, and the frame names no technology.

What else binds a domain crate is a rule of the tool: `trustbelt docs rules` lists them, and the
page of each shows a case it accepts and a case it rejects.

## Working here

- Write everything in English: code, comments, documents, commit messages.
- **A plain build that passes proves nothing**: it erases specifications and proofs. Work is done
  when `trustbelt check` ends with every gate passed and you have pasted its summary with the
  `verified` counts.
- A new form of a block, or a new rule, comes with a message that names what is missing and shows
  an example, spans on the author's text, and a test that refuses it so.
- A document says what exists and marks what is not built. Generated files are never edited by
  hand: `DOMAIN.md` and `DOMAIN/` of a domain (`trustbelt document -p <crate> --write`), and the
  copies the tool carries under `crates/trustbelt/docs/` (`DOCS=overwrite cargo test -p trustbelt
  --test documents`, which writes them from `docs/` and the shop).
- The tool's documentation is `trustbelt docs`, a tree of pages of at most 60 lines and 4,500
  bytes, each named by three words at most. Its prose is the pages of `docs/` whose first line is
  `# <area>: <summary>`: each heading `## <topic>: ..` and `### <part>: ..` is a page, and a line
  `Next:` names where to go next. The forms of the blocks come from `trustbelt-dsl`'s
  `reference`, the rules from `RULES`, the example from the shop. A message that sends a reader
  somewhere names the exact `trustbelt docs ..` command; a test resolves each one.
- The skill, `skills/trustbelt-domain/SKILL.md`, is one page, true of every release, that sends
  an agent to `trustbelt docs`: what belongs to a release goes into a page of the tool, never
  there.
- A release owes the domains written with the one before it: a word or form of the grammar it
  renames or removes is still recognised for one release, refused at the author's token with what
  to write now, and `docs/changes.md` lists what it changed, which the tool prints (`trustbelt docs
  changes`; [docs/release.md](docs/release.md), "What a release owes its users"). Add to its
  section `next` in the change that renames, removes or adds a form.
- `BACKLOG.md` holds everything open, in three groups by how likely a user of the framework is to
  meet the item: important (nine users in ten or more), medium (one in ten or more), low (the
  rest). Take work from the top. An item that says "the maintainers decide" waits for a person:
  put the choice to them. In the same change, add an item for a defect you do not fix or work you
  postpone, and delete an item that is done. A contrived case no author meets gets no item.
- When you explain something to a person, keep it simple: short tables and one small example.
- Never publish or yank a crate, or change its owners, unless asked.

## Layout

| Path | What it is |
|---|---|
| `crates/trustbelt-domain` | the frame: the blocks' traits with their proof obligations, and the command carried out as a chain in memory (`work`); only the domain is proved |
| `crates/trustbelt-application` | a plain crate: the skeleton of what stands around a domain, a store (`store`), the reference store in memory (`memory`), and an application (`application`: a command sent by what its sender said, the answer to a request, delivery by place) |
| `crates/trustbelt-macros`, `crates/trustbelt-dsl` | the five blocks, parsed and expanded by `trustbelt-dsl`, which the tool shares; not proved |
| `crates/trustbelt` | the command-line tool |
| `crates/trustbelt-conformance` | the conformance run of a store against the reference ([docs/conformance.md](docs/conformance.md)) |
| `example/shop` | read it first: one of everything |
| `example/lender`, `example/pair` | a crate of several files with facts across aggregates; two bounded contexts that share values |
| `example/lender/application` | a plain crate: the lender's application layer ([docs/application.md](docs/application.md)), and its controller, which drives it in memory as an adapter does, every outcome named, with the tests of the layer end to end |
| `example/grammar` | the forms `trustbelt docs blocks` quotes that no other example writes |
| `example/*/conformance` | plain crates: a domain's model for the conformance run, and the tests a domain crate cannot hold |
| `docs` | the documents of the repository, and the prose of each area of `trustbelt docs` |
| `crates/trustbelt/docs` | the copies the tool carries of that prose and of the shop, for `trustbelt docs` |
| `skills/trustbelt-domain` | the skill an agent may install: one page, `SKILL.md`, that sends it to `trustbelt docs` |

## Commands

In this repository the tool is run as `cargo run -q -p trustbelt --`, written `trustbelt` below.

```sh
trustbelt setup               # the pinned Verus into ~/.trustbelt, checked by sha256, and the toolchain
trustbelt check               # the six gates in order: format, the rules, Clippy, the document, the tests, Verus
trustbelt verify [--explain]  # the rules, then Verus with --no-cheating on every proved crate, from a clean state
trustbelt fmt                 # the imports of a domain crate, cargo fmt, and verusfmt inside `verus!`
trustbelt expand -p <crate>   # what each block of a domain crate becomes, as plain Rust
trustbelt document -p <crate> # the document generated from its blocks; --write writes it, --check checks it
trustbelt new <name>          # a new domain crate that passes every gate as written
trustbelt docs [<words>]      # the documentation, a page at a time; `find <words>` searches it
```

## Working with Verus

- Verus, its toolchain and its `vstd` are pinned in `[workspace.metadata.trustbelt]` of the root
  `Cargo.toml`, `vstd` again as a dependency there, and the toolchain in `rust-toolchain.toml`:
  change them together.
- `trustbelt fmt` writes the imports; by hand only what a proof by hand names of `vstd` and the
  frame (`trustbelt docs rules hidden`). A proof by hand follows a template of `trustbelt docs
  proofs`.
- `verusfmt` breaks `a matches P || b matches Q`: write `(a matches P) || (b matches Q)`.
- `cargo verus` does not prove a crate again when it thinks nothing changed; `trustbelt verify`
  cleans the proved crates first.
- Models are weaker in Verus than in Rust. Read the
  [guide](https://verus-lang.github.io/verus/guide/) and the `vstd` source before guessing, and
  keep proofs small.
- For whoever changes the frame or the macros:
  - Verus takes no enum without variants (`NoError`); a type compared with `==` in executable
    code derives `StructuralEq`; a fact needed inside a `while` loop must be in its invariant; in
    a condition of a function that takes `&mut`, write `final(x)` and `old(x)`.
  - A proof in a trait's implementation cannot use a lemma that needs that implementation: put
    the obligation in a trait above the lemma's bound, as `Sound` stands above `Chained`.
  - A `Vec` field of a type with a type invariant cannot change through its own methods, so
    `table::Table` has none.
  - A macro keeps the span of every token it takes from the author, and a block's parser reads
    every token through `fields::Place`, so that no message is in `syn`'s words (`probe.rs`).
  - An obligation a block writes at the author's line is an assertion with its own message
    (`told.rs`). Never put a message on a clause of `ensures`: the pinned Verus then hides the
    clause from the lemmas that call it (`escapes` refuses it).
