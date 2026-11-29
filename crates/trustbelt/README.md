# trustbelt

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate is its command-line tool: it installs the
pinned Verus, writes a new domain crate, and runs the gates that prove one.

Its documentation comes with it, and needs nothing else: `trustbelt docs` prints it a small page
at a time, of the release installed: what to read first, the loop of a change, every form of
every block, every rule with a case it accepts and one it rejects, writing a proof, what to do
where Verus refuses a domain, a complete domain to read, the limits of the release, writing a
store and an application, and what each release changed. The repository,
<https://github.com/trustbelt/trustbelt>, holds the design and the examples.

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
(`#[cfg(verus_only)]`, on what the plain build erases), and the pins of Verus this release was
proved with. `trustbelt docs start install` prints it whole, and each command that reads a
workspace prints the pins when they are missing. Then:

```sh
trustbelt setup       # the pinned Verus into ~/.trustbelt, checked by sha256, and the toolchain
trustbelt new desk    # desk/domain, the crate desk-domain, on the frame from crates.io
trustbelt check       # the six gates: format, the rules, Clippy, the document, the tests, Verus
trustbelt docs        # what to read first, and every page of this release
```

Nothing else is needed: no `rust-toolchain.toml` (the tool runs every process on the pinned
toolchain) and no `.cargo/` directory (which `verify` and `check` refuse). Commit `Cargo.lock`:
the rule `provenance` reads it.

## The commands

| Command | What it does |
|---|---|
| `trustbelt setup` | installs the pinned Verus into `$TRUSTBELT_HOME/verus/<release>/verus-<platform>` (`~/.trustbelt` unless set), checked by its sha256, records the sha256 of each of its files, and installs the pinned Rust toolchain |
| `trustbelt verify [--explain] [--again] [-p <package>]...` | proves the proved crates with `--no-cheating`, each again only when something it was proved from changed since its record under `target/trustbelt/proved/` (`--again`: every crate, from a clean state), crates that do not depend on each other side by side, with the jobs and threads that fit in the memory free; before Verus runs, it refuses a file of Verus that is not the one `setup` recorded, and a finding of the rules, as the gate `rules` of `check` does: every rule on the crates to prove and on every crate they rest on, and on every other plain crate those a proof depends on, `unparsed`, `plain` and `declared`; its last line counts the crates asked for, and how many were proved in this run |
| `trustbelt fmt [--check]` | writes the imports of each domain crate, then runs `cargo fmt`, and verusfmt inside `verus!` of each proved crate; the text of a block is left as written, and so are the imports of the frame, written by hand |
| `trustbelt check [--again] [-p <package>]...` | the six gates in order, stopping at the first that fails: format, rules, Clippy, document, test, verify; one run of `check` or `verify` holds a workspace at a time |
| `trustbelt expand -p <crate> [<block>]` | what each block of a domain crate becomes, as formatted Rust: what Verus is given |
| `trustbelt document -p <crate> [--write \| --check]` | the document generated from the blocks of a domain crate and the helper formulas they call: `DOMAIN.md`, and a file for each aggregate in `DOMAIN/` |
| `trustbelt docs [<area> [<topic> [<part>]]]` | the documentation of this release, a page at a time: the index, an area, a topic or a part, each page at most 60 lines, each that holds others listing them with their commands |
| `trustbelt docs find <words>` | the pages that hold the words, the most relevant first |
| `trustbelt new <name> [--tie-of <crate> --to <crate>,.. \| --joins <crate>,..]` | a new domain crate that passes every gate as written: on the frame and its macros from crates.io at the tool's version, or by path in a checkout of the TrustBelt repository; with `--tie-of` and `--to` the crate of a tie, with `--joins` the crate that joins contexts into one |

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
`.cargo/` directory, a `.cargo/config.toml` above it, or a build script in a proved crate.

A record of a proof under `target/trustbelt/proved/` is trusted as `target/` is: anything that can
write there can write a record. A gate that must not trust the machine runs `--again`.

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

Each member of the workspace is of one kind, the frame, its macros, a domain crate or a plain
crate, and the kind decides the rules it is held to; a crate that does not reach the frame, such
as this tool, is held to no rule. A finding prints as `rule: path:line: what is wrong and what to
write instead`. `trustbelt docs rules` lists every rule, and the page of each says what it holds,
why, which kinds of crate it holds for, and shows a case it accepts and one it rejects.

## Licence

Apache License, Version 2.0.
