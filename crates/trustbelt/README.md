# trustbelt

TrustBelt is a framework for business applications in Rust whose domain is proved with Verus.
This crate is its command-line tool. 0.0.1 on crates.io is a placeholder that reserves the name;
0.0.2, described here, is not published yet: it is built from the TrustBelt repository
(`cargo install --path crates/trustbelt` in a checkout).

## The commands

| Command | What it does |
|---|---|
| `trustbelt setup` | installs the pinned Verus into `$TRUSTBELT_HOME/verus/<release>/verus-<platform>` (`~/.trustbelt` unless set), checked by its sha256, records the sha256 of each of its files, and installs the pinned Rust toolchain |
| `trustbelt verify [--explain] [-p <package>]...` | proves the proved crates with `--no-cheating`, from a clean state, and fails unless each verifies something with no error; before Verus runs, it refuses a file of Verus that is not the one `setup` recorded, and a finding of the rules, as the gate `rules` of `check` does: every rule on the crates to prove, and on every other plain crate those a proof depends on, `unparsed`, `plain` and `declared` |
| `trustbelt fmt [--check]` | writes the imports of each domain crate, then runs `cargo fmt`, and verusfmt inside `verus!`; the text of a block is left as written |
| `trustbelt check [-p <package>]...` | the six gates in order, stopping at the first that fails: format, rules, Clippy, document, test, verify |
| `trustbelt expand -p <crate> [<block>]` | what each block of a domain crate becomes, as formatted Rust: what Verus is given |
| `trustbelt document -p <crate> [--write \| --check]` | the document generated from the blocks of a domain crate and the helper formulas they call: `DOMAIN.md`, and a file for each aggregate in `DOMAIN/` |
| `trustbelt rules` | every rule, and what it holds |
| `trustbelt explain <rule>` | one rule: what it holds in full, why, and a case it accepts and one it rejects |
| `trustbelt explain <block>` | every form of a block, each one its macro expands |
| `trustbelt new <name>` | a new domain crate that passes every gate as written, in a workspace that holds the frame |

`trustbelt <command> --help` says more of each. `check`, `verify`, `expand` and `document` refuse
a workspace whose frame's macros are not the ones this tool was built with (the rule `macros`).

## What the tool trusts

The pins are read from the workspace's root `Cargo.toml`; the tool has no default for them:

```toml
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

A platform without a sha256 is refused. `vstd` is the version of `vstd` that release proves with;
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
| domain crate | a proved crate other than the frame |
| plain crate | a crate Verus does not verify that reaches the frame through its dependencies: a crate of tests, a store, an adapter |

A crate is proved when its manifest sets `[package.metadata.verus] verify = true`, the key `cargo
verus` reads; the tool reads the same key. A crate that does not reach the frame, such as this
tool, is held to no rule. In a domain crate the rules read what is written by hand and what each
block becomes, expanded by the frame's own `trustbelt-dsl`; a finding names the block and the
author's line. `patches`, `provenance` and `macros` hold for the workspace as a whole.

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
| `manifest` | a domain crate depends on the frame, `vstd` and crates of shared values alone, with one target and the workspace's lints |
| `declared` | `[package.metadata.verus]` holds `verify` alone |
| `plain` | a plain crate implements no frame trait but `Store` and `Stored`, and calls no block |
| `patches` | the root manifest has no `[patch]` and no `[replace]` |
| `provenance` | every package a proved crate builds on is of the workspace or from crates.io with a checksum, and `vstd` is at its pin |
| `macros` | the frame's macros are, byte for byte, the ones this tool was built with |

`trustbelt rules` says which kinds of crate each rule holds for, and `trustbelt explain <rule>`
says the rest. A finding prints as `rule: path:line: what is wrong and what to write instead`.

## Licence

Apache License, Version 2.0.
