# trustbelt-dsl

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). This crate parses the five blocks a domain is
written in and writes what each becomes, and generates the document of a domain from its blocks.

Who needs it: nobody directly. `trustbelt-macros` builds on it, and so does the tool, `trustbelt`,
which reads each block as this crate expands it; the tool refuses a workspace whose copy of this
crate is not, byte for byte, the one it was built with.

The documentation of a domain's author comes with the tool (`trustbelt docs`); the design is in the
repository, <https://github.com/trustbelt/trustbelt>.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
