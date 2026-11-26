# trustbelt-conformance

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate is its conformance run: it drives a store
and the reference store in memory with the same random operations and compares them after each,
and holds the stores that misbehave on purpose to show that the run finds them.

Who needs it: the author of a store or an adapter, in a plain crate of tests beside a domain
crate. Nothing in it is proved.

The documentation is in the repository, <https://github.com/trustbelt/trustbelt>:
`docs/conformance.md`, and `example/shop/conformance` for a run whole.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
