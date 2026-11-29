# Making a release

A release publishes six crates on crates.io at one version: `trustbelt-dsl`, `trustbelt-macros`,
`trustbelt-domain`, `trustbelt-application`, `trustbelt-conformance` and the tool, `trustbelt`. A version on crates.io can
never be replaced, so each release is rehearsed first, as a user meets it, from the packages and
not from the checkout. This page is for a maintainer; publishing is a person's decision.

## What one version means

| Where | What is set |
|---|---|
| root `Cargo.toml`, `[workspace.package] version` | the version of all six; the tool takes it too |
| root `Cargo.toml`, `[workspace.dependencies]` | `trustbelt-domain`, `trustbelt-application` and `trustbelt-dsl` at exactly that version, `=X.Y.Z` |
| `crates/trustbelt/src/workspace.rs`, `PINS` | the pins of Verus the frame was proved with, which a message shows; a test holds them to the root manifest's |

Each crate names the others at exactly the version, because the rule `macros` holds the
workspace's `trustbelt-dsl` to the tool's own copy byte for byte, and `provenance` holds the
frame's macros to the frame's version. `trustbelt new` writes a crate that depends on the frame
and its macros at exactly the tool's version; `trustbelt-application` and `trustbelt-conformance`
name the frame at it. So a fix to any one of the six is a release of all six.

## What a release owes its users

An author installs a release from crates.io and has nothing else: no checkout, no backlog, no way
to change the frame. So a release keeps three promises to the domains written with the one before
it:

| Promise | How it is kept |
|---|---|
| a word or form of the grammar it renames or removes is still recognised, one release more | the block refuses it at the author's token and says what to write now (as `aggregate!` refuses `rank` and `transitions`); the release after may drop the message |
| it lists what it changed where an author reads it | `docs/changes.md`, a section for the release, the newest first: each form renamed, removed or added, and what to write now; the tool prints it (`trustbelt docs changes`) |
| its documentation is the one it was built with | every page `trustbelt docs` prints is carried by the tool: the prose of `docs/` as copies under `crates/trustbelt/docs/` that `cargo package` takes, held to their sources by `tests/documents.rs`, and the forms and the rules from its own code |

Before the rehearsal, give the section `next` of `docs/changes.md` the version as its name
(`## 0.3.0: ..`) and start a new `next`, write the copies again (`DOCS=overwrite cargo test -p
trustbelt --test documents`), and read the diff of the grammar since the last tag (`git diff
vX.Y.Z -- crates/trustbelt-dsl`) for a form the section leaves out.

## The rehearsal

It needs `trustbelt check` passed in the repository, Verus installed (`trustbelt setup`) and
about 2 GB of disk. `cargo package` updates the index of crates.io, and `trustbelt setup` reaches
the network for rustup; past those, cargo takes every crate from its cache. On an arm64 machine
of 12 cores, installing the tool takes about 40 s, and the first full `trustbelt check` of two new
contexts, a tie and a `joins`, from a cold target, some 43 s. Every dependency is vendored into a
directory, the six packaged crates are put beside them, and a scratch `CARGO_HOME` makes that
directory stand in for crates.io, so a lockfile still names crates.io with a checksum for each
crate. Never put a `.cargo/` directory in a workspace for it: `verify` and `check` refuse one.

```sh
export R=$(mktemp -d)                      # everything of the rehearsal, outside the repository
cargo package -p trustbelt-dsl -p trustbelt-macros -p trustbelt-domain \
  -p trustbelt-application -p trustbelt-conformance -p trustbelt   # in the repository, from a clean tree
for c in target/package/*.crate; do tar tzf "$c"; done   # each holds LICENSE, NOTICE, README.md;
                                           # trustbelt also docs/: the prose of its pages, shop.rs
cargo vendor --versioned-dirs --locked "$R/registry" > /dev/null
python3 - target/package "$R/registry" <<'EOF'
import hashlib, json, os, sys, tarfile
packages, registry = sys.argv[1:]
for name in os.listdir(packages):
    if name.endswith('.crate'):
        path = os.path.join(packages, name)
        with tarfile.open(path) as tar:
            tar.extractall(registry, filter='data')
        top = os.path.join(registry, name[:-len('.crate')])
        files = {os.path.relpath(os.path.join(d, f), top):
                 hashlib.sha256(open(os.path.join(d, f), 'rb').read()).hexdigest()
                 for d, _, fs in os.walk(top) for f in fs}
        package = hashlib.sha256(open(path, 'rb').read()).hexdigest()
        json.dump({'files': files, 'package': package},
                  open(os.path.join(top, '.cargo-checksum.json'), 'w'))
EOF
mkdir -p "$R/cargo/bin"
for b in cargo rustup rustc rustdoc rustfmt cargo-fmt cargo-clippy clippy-driver; do
  ln -s "$HOME/.cargo/bin/$b" "$R/cargo/bin/$b"
done
cat > "$R/cargo/config.toml" <<EOF
[source.crates-io]
replace-with = "rehearsal"

[source.rehearsal]
directory = "$R/registry"
EOF
export CARGO_HOME="$R/cargo" PATH="$R/cargo/bin:/usr/bin:/bin"
```

Then, as a user does, in an empty directory:

```sh
mkdir "$R/desk-app" && cd "$R/desk-app"
cargo install trustbelt --locked           # from the packaged crate, into $R/cargo/bin
# write Cargo.toml: the root manifest `trustbelt docs start install` prints, as it stands
trustbelt setup
trustbelt new desk
trustbelt docs                             # the index, of this release
trustbelt check                            # check: all 6 gates passed
trustbelt expand -p desk-domain > /dev/null
trustbelt document -p desk-domain --check
```

And more than the template: copy `example/shop/domain` to `shop/domain` and
`example/shop/conformance` to `shop/conformance`, add both to `members`, and rewrite their
manifests to the registry: `vstd = "=<pin>"`, `trustbelt-domain = "=X.Y.Z"`, `trustbelt-macros =
"=X.Y.Z"` for the domain; `shop-domain = { path = "../domain" }`, `trustbelt-conformance =
"=X.Y.Z"`, `trustbelt-application = "=X.Y.Z"`, `trustbelt-domain = "=X.Y.Z"` and its `proptest`
for the conformance run; each with
`version = "0.1.0"`, `edition = "2024"` and `publish = false` written out, since the root
manifest of `trustbelt docs start install` has no `[workspace.package]` to take them from, and `[lints] workspace =
true`. `trustbelt check` passes again, and its gate
`test` runs the conformance run on the packaged `trustbelt-conformance`.

What to expect, from 0.3.0:

| Step | What it prints |
|---|---|
| `cargo install trustbelt --locked` | `` Installed package `trustbelt v0.3.0` ``, in some 40 s; `trustbelt --version` prints `trustbelt 0.3.0` |
| `new desk` | that it wrote `desk-domain` "on the frame and its macros 0.3.0 from crates.io" |
| `check` | `verify: desk-domain: 100 verified, 0 errors`; with the shop, also `shop-domain: 258 verified, 0 errors`, and the gate `test` runs the shop's 14 tests of the conformance run on the packaged `trustbelt-conformance` and `trustbelt-application` |
| two contexts by `new`, `open: nothing,` written last in each, then their tie by `new --tie-of .. --to ..` and the whole by `new --joins ..` | the first full `check`, from a cold target, in some 43 s, and a `check` with nothing changed in some 1 s |
| a tool built from the checkout, on the same workspace | refused by the rule `macros`: the manifest of `trustbelt-dsl` differs from line 1 |

Verus proves `vstd` and the frame again in the user's workspace, as dependencies (`--no-cheating`
reaches the user's crates alone), and the tool counts only the user's crates.

Two traps of the rehearsal, which a user never meets:

- `cargo package` verifies the tool in the repository's `target/`, so `target/debug/trustbelt` is
  then the packaged build, which the rule `macros` reads as the release, until cargo builds the
  checkout's again.
- Cargo takes a crate of a registry for one that never changes: after packaging again at the same
  version, install with `--force` into a fresh target directory and use a fresh workspace, or the
  build of the last attempt is used.

Delete `$R` and `target/package` at the end.

## Publishing

Once the rehearsal passes, from the same commit, in this order: each crate after those it depends
on. `cargo publish` waits until the index serves the crate before it returns, so each command can
follow the last.

```sh
cargo publish -p trustbelt-dsl
cargo publish -p trustbelt-macros
cargo publish -p trustbelt-domain
cargo publish -p trustbelt-application
cargo publish -p trustbelt-conformance
cargo publish -p trustbelt
```

Then, in an empty directory with the real crates.io, the rehearsal's user steps once more.
