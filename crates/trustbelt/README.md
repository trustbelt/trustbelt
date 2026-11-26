# trustbelt

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate is its command-line tool: it installs the
pinned Verus, writes a new domain crate, and runs the gates that prove one.

The guides come with it, and need nothing else: `trustbelt skill --write` writes into your
repository the skill an agent follows to write a domain (its page, every form of every block, a
complete domain to read first, writing a proof, what to do where Verus refuses a domain, and what
each release changed), and `trustbelt explain` prints each block's forms, each rule and each page.
The repository, <https://github.com/trustbelt/trustbelt>, holds the design and the examples.

## Install

```sh
cargo install trustbelt --locked
```

It needs `rustup` (<https://rustup.rs>), and a network connection the first time. A workspace
takes the tool, the frame (`trustbelt-domain`) and its macros (`trustbelt-macros`) at one release:
`new` writes a crate that depends on the frame and its macros at exactly this tool's version, and
the tool refuses macros that are not the ones it was built with (the rule `macros`). In a checkout
of the TrustBelt repository the tool is run as `cargo run -q -p trustbelt --` instead.

## A workspace of your own

The root `Cargo.toml` of your repository states three things the tool reads and has no default
for: the workspace, a lint table that declares the condition the blocks write
(`#[cfg(verus_only)]`, on what the plain build erases), and the pins of Verus.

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

The pins are those the frame of this release was proved with; each command that reads a workspace
prints them when they are missing. Then:

```sh
trustbelt setup       # the pinned Verus into ~/.trustbelt, checked by sha256, and the toolchain
trustbelt new desk    # desk/domain, the crate desk-domain, on the frame from crates.io
trustbelt skill --write   # skills/trustbelt-domain: the skill an agent follows to write a domain
trustbelt check       # the six gates: format, the rules, Clippy, the document, the tests, Verus
```

Nothing else is needed: no `rust-toolchain.toml` (the tool runs every process on the pinned
toolchain) and no `.cargo/` directory (which `verify` and `check` refuse). Commit `Cargo.lock`:
the rule `provenance` reads it.

## The commands

| Command | What it does |
|---|---|
| `trustbelt setup` | installs the pinned Verus into `$TRUSTBELT_HOME/verus/<release>/verus-<platform>` (`~/.trustbelt` unless set), checked by its sha256, records the sha256 of each of its files, and installs the pinned Rust toolchain |
| `trustbelt verify [--explain] [-p <package>]...` | proves the proved crates with `--no-cheating`, from a clean state, and fails unless each verifies something with no error; before Verus runs, it refuses a file of Verus that is not the one `setup` recorded, and a finding of the rules, as the gate `rules` of `check` does: every rule on the crates to prove, and on every other plain crate those a proof depends on, `unparsed`, `plain` and `declared` |
| `trustbelt fmt [--check]` | writes the imports of each domain crate, then runs `cargo fmt`, and verusfmt inside `verus!` of each proved crate; the text of a block is left as written, and so are the imports of the frame and of an application crate, written by hand |
| `trustbelt check [-p <package>]...` | the six gates in order, stopping at the first that fails: format, rules, Clippy, document, test, verify |
| `trustbelt expand -p <crate> [<block>]` | what each block of a domain crate becomes, as formatted Rust: what Verus is given; an application crate has no blocks |
| `trustbelt document -p <crate> [--write \| --check]` | the document generated from the blocks of a domain crate and the helper formulas they call: `DOMAIN.md`, and a file for each aggregate in `DOMAIN/` |
| `trustbelt rules` | every rule, and what it holds |
| `trustbelt explain <rule>` | one rule: what it holds in full, why, and a case it accepts and one it rejects |
| `trustbelt explain <block>` | every form of a block, each one its macro expands |
| `trustbelt explain proofs\|failures\|changes` | a page of the skill: writing a proof by hand, where Verus refuses a domain and what to do, what each release changed and what to write now |
| `trustbelt skill [--write [<dir>]]` | the skill an agent follows to write a domain: its page printed, or its directory written (`skills/trustbelt-domain` unless named), each file named; write it again after installing another release |
| `trustbelt new <name>` | a new domain crate that passes every gate as written: on the frame and its macros from crates.io at the tool's version, or by path in a checkout of the TrustBelt repository |

`trustbelt <command> --help` says more of each. `check`, `verify`, `expand` and `document` refuse
a workspace whose frame's macros are not the ones this tool was built with (the rule `macros`).

## What the tool trusts

The pins are read from the workspace's root `Cargo.toml`, as above; the tool has no default for
them. A platform without a sha256 is refused. `vstd` is the version of `vstd` that release proves with;
the rule `provenance` holds the lockfile to it.

Every cargo, rustup and Verus process the tool starts gets a cleared environment: only `HOME`,
`CARGO_HOME`, `RUSTUP_HOME`, `TMPDIR` and `TERM` come through, and the tool sets `PATH` and
`RUSTUP_TOOLCHAIN` itself. So `RUSTFLAGS`, `RUSTC_WRAPPER`, `CARGO_BUILD_*`, `VERUS_Z3_PATH` and
the like cannot change what is built or proved. `verify` and `check` refuse a workspace with a
`.cargo/` directory, or with a build script in a proved crate.

`verify` compares every file of Verus with the record `setup` wrote, on every run. On arm64-macos a
release holds `verus`, `cargo-verus`, `rust_verify` and `z3`, which run;
`libverus_builtin_macros.dylib` and `libverus_state_machines_macros.dylib`, which the compiler
loads; `libverus_builtin.rlib` and `libvstd.rlib`, which are linked; `vstd.vir`, which holds what
`vstd` states; `version.json`; and `macos_allow_gatekeeper.sh`. All are recorded, so none can be
changed or added unseen. Still trusted: the record itself and `TRUSTBELT_HOME`, which says where
it is (the record names the archive it came from, and an install from another is refused, but
someone who can write both the install and its record is not stopped); what is installed under
`HOME`, `CARGO_HOME` and `RUSTUP_HOME`, cargo and the Rust toolchain among it; and the binary of
`trustbelt` itself.

## The rules

Each member of the workspace is of one kind, and the kind decides the rules it is held to:

| Kind | What it is |
|---|---|
| the frame | `trustbelt-domain`; it must be proved |
| the frame's macros | `trustbelt-macros`, the procedural macros a domain is written in, and `trustbelt-dsl`, the library that parses and expands them, which the macros and this tool share |
| domain crate | a proved crate other than the frame, written in the blocks |
| application crate | a proved crate whose manifest also says `[package.metadata.trustbelt] layer = "application"`: the layer above the domain crates it depends on, written by hand inside `verus!` (its forms are not built) |
| plain crate | a crate Verus does not verify that reaches the frame through its dependencies: a crate of tests, a store, an adapter |

A crate is proved when its manifest sets `[package.metadata.verus] verify = true`, the key `cargo
verus` reads; the tool reads the same key. An application crate is held to the rules the frame is
held to, and to `application`. A crate that does not reach the frame, such as this tool, is held to
no rule. In a domain crate the rules read what is written by hand and what each block becomes,
expanded by the frame's own `trustbelt-dsl`; a finding names the block and the author's line.
`patches`, `provenance` and `macros` hold for the workspace as a whole.

| Rule | What it holds |
|---|---|
| `unparsed` | every file parses as Verus, and every block expands |
| `unverified` | outside `verus!` only imports, `mod name;`, attributes and the blocks; the compiler reads no file the rules did not |
| `blocks` | a domain crate is written in the five blocks, and by hand only in proofs, helpers and the code of a formula |
| `taken` | no name a block writes is one the author or another block declares |
| `conditions` | an implementation of a trait adds no condition |
| `escapes` | no `assume`, `admit`, `axiom fn`, attribute that makes Verus trust, loosened lint or test |
| `hidden` | no condition of the build but `#[cfg(verus_only)]` on what the plain build erases |
| `wildcards` | no `match` arm catches every remaining case |
| `literals` | no bare number or text outside `value_objects!` and example data |
| `inside` | no value taken apart, or built from a bare number, outside `value_objects!` |
| `named` | what a block names stands in the crate and fits, and every proof and helper by hand is used |
| `reached` | every state, command and aggregate is reached, and every row of `policies` that issues something is shown by a scenario |
| `known` | each name one block uses of another is one the other declares |
| `parts` | every part is named by its context's `parts`, and every name there is a part |
| `unstated` | in what a block becomes, the kinds the frame counts are the things themselves, by name |
| `manifest` | a domain crate depends on the frame, `vstd` and crates of shared values alone, an application crate on the frame, `vstd` and domain crates alone, no domain crate on an application crate, each with one target and the workspace's lints |
| `declared` | `[package.metadata.verus]` holds `verify` alone, and `layer = "application"` stands only beside `verify = true` |
| `plain` | a plain crate implements no frame trait but `Store` and `Stored`, and calls no block |
| `application` | an application crate implements no frame trait but `Said` and `Outside`, and calls no block |
| `patches` | the root manifest has no `[patch]` and no `[replace]` |
| `provenance` | every package a proved crate builds on is of the workspace or from crates.io with a checksum, and `vstd` is at its pin |
| `macros` | the frame's macros are, byte for byte, the ones this tool was built with |

`trustbelt rules` says which kinds of crate each rule holds for, and `trustbelt explain <rule>`
says the rest. A finding prints as `rule: path:line: what is wrong and what to write instead`.

## Licence

Apache License, Version 2.0.
