# trustbelt-domain

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate is its frame: the traits of the five
blocks a domain is written in, each with its proof obligations, the command carried out as a
chain, the contract of a store, the store in memory every other store is compared with, and what
every application layer above a domain shares: a command sent by what its sender said, the answer
to a request, and one step of delivering the outbox.

Who needs it: every domain crate, every application crate, and every crate around them (a store,
an adapter, a crate of tests). A domain crate depends on it, on `trustbelt-macros` and on `vstd`,
each at an exact version; `trustbelt new <name>` writes that manifest. An application crate,
written by hand, depends on it, on `vstd` and on the domain crates it connects to the world. Its
proofs hold only when Verus checks them: run `trustbelt check`, from the crate `trustbelt`.

The guides come with the tool: `trustbelt skill --write` writes the skill an agent follows to
write a domain into your repository, and `trustbelt explain <block>` prints every form of a block.
The repository, <https://github.com/trustbelt/trustbelt>, holds the design and the examples.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
