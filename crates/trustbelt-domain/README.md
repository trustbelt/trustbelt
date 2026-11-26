# trustbelt-domain

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate is its frame: the traits of the five
blocks a domain is written in, each with its proof obligations, and the command carried out as a
chain in memory: everything the domain does, and nothing beyond it. The store, the outbox and the
application above a domain are plain Rust, in `trustbelt-application` or in code of your own.

Who needs it: every domain crate, and every crate around them (a store, an application, an
adapter, a crate of tests). A domain crate depends on it, on `trustbelt-macros` and on `vstd`,
each at an exact version; `trustbelt new <name>` writes that manifest. Its proofs hold only when
Verus checks them: run `trustbelt check`, from the crate `trustbelt`.

The guides come with the tool: `trustbelt skill --write` writes the skill an agent follows to
write a domain into your repository, and `trustbelt explain <block>` prints every form of a block.
The repository, <https://github.com/trustbelt/trustbelt>, holds the design and the examples.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
