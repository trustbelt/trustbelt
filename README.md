# TrustBelt

A framework for business applications in Rust, built for teams where agents write the code. The
business is described in a domain layer proved with [Verus](https://github.com/verus-lang/verus);
every technology around it stays your choice.

**Status: early.**

| Built | Not built |
|---|---|
| the frame, the five blocks a domain is written in, and the unit of work that carries a command out, reading each aggregate through the port of its context when it needs it | a store on a database |
| five example domains, one of several bounded contexts tied and joined into one | the loop of delivery, which is an adapter's |
| the document generated from each domain's blocks (`DOMAIN.md`, `DOMAIN/`) | the blocks of the application layer; real adapters, which are the user's |
| around the domain, in plain Rust and not proved: a skeleton of a store, of the outbox and its delivery and of an application (`trustbelt-application`), and the lender's application, written by hand above its domain and driven in memory | |
| the command-line tool, and the conformance run, `Memory` against itself and against a store that loads on demand (`example/on-demand`) | |
| the tool, the frame, its macros, the skeleton around the domain and the conformance run, six crates released on crates.io at one version, 0.2.0, and 0.3.0 next | |

In a repository of your own, with the root manifest [docs/start.md](docs/start.md) shows
(`trustbelt docs start install`):

```sh
cargo install trustbelt --locked
trustbelt setup      # the pinned Verus, once
trustbelt new desk   # a new domain crate, desk-domain, on the frame from crates.io, that passes every gate
trustbelt check      # format, the rules, Clippy, the document, the tests, Verus
trustbelt docs       # everything there is to know, a small page at a time, of the release installed
```

In a checkout of this repository the tool is `cargo run -q -p trustbelt --`, and `new` writes a
crate on the frame of the checkout.

- [docs/start.md](docs/start.md): start here, from nothing to a domain that passes
- [skills/trustbelt-domain](skills/trustbelt-domain/SKILL.md): the skill an agent may install, one
  page that sends it to `trustbelt docs`
- [docs/index.md](docs/index.md): the approach and the architecture
- [docs/domain.md](docs/domain.md): the domain layer
- [docs/conformance.md](docs/conformance.md): the conformance run, and how a store's author uses it
- [docs/writing-a-store.md](docs/writing-a-store.md): what a store does, for the author of an adapter (`trustbelt docs store`)
- [docs/application.md](docs/application.md): the application layer, for the author of an application or an adapter (`trustbelt docs application`)
- [BACKLOG.md](BACKLOG.md): what is open and what is planned

| Example | Read it for |
|---|---|
| the shop ([`example/shop`](example/shop/domain/src/lib.rs), [its document](example/shop/domain/DOMAIN.md)) | read it first: one of everything |
| the lender ([`example/lender`](example/lender)) | a crate of several files, a context in parts, facts across aggregates; and above it an application layer in plain Rust, with a controller in memory that drives it end to end |
| the pair ([`example/pair`](example/pair)) | two bounded contexts that share values |
| the tool hire as several contexts ([`example/hire`](example/hire), [its whole](example/hire/hire/DOMAIN.md)) | a domain of several bounded contexts, each its own crate: four contexts, two ties and the whole, with an application that drives it in memory |
| the grammar ([`example/grammar`](example/grammar/domain/src/lib.rs)) | not to read through: a tool hire in one context, with the forms `trustbelt docs blocks` quotes that no other example writes (`attempt`, `later .. because`, a chain with an attempt) |

Licensed under the Apache License, Version 2.0: [LICENSE](LICENSE), [NOTICE](NOTICE).
