# TrustBelt

A framework for business applications in Rust, built for teams where agents write the code. The
business is described in a domain layer proved with [Verus](https://github.com/verus-lang/verus);
every technology around it stays your choice.

**Status: early.**

| Built | Not built |
|---|---|
| the frame, the five blocks a domain is written in, and the unit of work that carries a command out, reading each aggregate through the port of its context when it needs it | a store on a database |
| four example domains | the loop of delivery, which is an adapter's |
| the document generated from each domain's blocks (`DOMAIN.md`, `DOMAIN/`) | the blocks of the application layer; real adapters, which are the user's |
| around the domain, in plain Rust and not proved: a skeleton of a store, of the outbox and its delivery and of an application (`trustbelt-application`), and the lender's application, written by hand above its domain and driven in memory | |
| the command-line tool, and the conformance run, `Memory` against itself and against a store that loads on demand (`example/on-demand`) | |
| the tool, the frame, its macros and the conformance run published on crates.io, five crates at 0.1.0; `trustbelt-application` joins them at the next release | |

In a repository of your own, with the root manifest [docs/start.md](docs/start.md) shows:

```sh
cargo install trustbelt --locked
trustbelt setup      # the pinned Verus, once
trustbelt new desk   # a new domain crate, desk-domain, on the frame from crates.io, that passes every gate
trustbelt skill --write   # the skill an agent follows, written into skills/trustbelt-domain
trustbelt check      # format, the rules, Clippy, the document, the tests, Verus
```

In a checkout of this repository the tool is `cargo run -q -p trustbelt --`, and `new` writes a
crate on the frame of the checkout.

- [docs/start.md](docs/start.md): start here, from nothing to a domain that passes
- [skills/trustbelt-domain](skills/trustbelt-domain/SKILL.md): the skill an agent follows to
  write a domain, with every form of the blocks; the tool carries it (`trustbelt skill`)
- [docs/index.md](docs/index.md): the approach and the architecture
- [docs/domain.md](docs/domain.md): the domain layer
- [docs/conformance.md](docs/conformance.md): the conformance run, and how a store's author uses it
- [docs/writing-a-store.md](docs/writing-a-store.md): what a store does, for the author of an adapter (`trustbelt explain store`)
- [docs/application.md](docs/application.md): the application layer, for the author of an application or an adapter (`trustbelt explain application`)
- [BACKLOG.md](BACKLOG.md): what is open and what is planned

| Example | Read it for |
|---|---|
| the shop ([`example/shop`](example/shop/domain/src/lib.rs), [its document](example/shop/domain/DOMAIN.md)) | read it first: one of everything |
| the lender ([`example/lender`](example/lender)) | a crate of several files, a context in parts, facts across aggregates; and above it an application layer in plain Rust, with a controller in memory that drives it end to end |
| the pair ([`example/pair`](example/pair)) | two bounded contexts that share values |
| the tool hire ([`example/grammar`](example/grammar/domain/src/lib.rs)) | not to read through: the forms `trustbelt explain` quotes that no other example writes (`attempt`, `later .. because`, a chain with an attempt) |

Licensed under the Apache License, Version 2.0: [LICENSE](LICENSE), [NOTICE](NOTICE).
