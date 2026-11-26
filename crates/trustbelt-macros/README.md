# trustbelt-macros

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate holds the five blocks a domain is written
in, `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and `scenario!`, each a
procedural macro that hands its input to `trustbelt-dsl` and does nothing else.

Who needs it: every domain crate, beside `trustbelt-domain` at the same exact version. The tool,
the crate `trustbelt`, refuses a workspace whose macros are not the ones it was built with (its
rule `macros`), so a workspace takes the frame, its macros and the tool at one release.

The documentation is in the repository, <https://github.com/trustbelt/trustbelt>: start with
`docs/start.md`; `trustbelt explain <block>` prints every form of a block.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
