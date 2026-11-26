# trustbelt-application

TrustBelt is a framework for business applications in Rust whose domain is proved with
[Verus](https://github.com/verus-lang/verus). Only the domain is proved. This crate is what stands
around it, in plain Rust: a skeleton of a store, of the outbox and its delivery, and of the
application that turns what someone sent into a command of the domain, with the reference store in
memory.

Who needs it: whoever writes a store or an application above a domain crate, and only if they
want it. Each piece may be used, replaced or left: nothing in the frame or the tool asks for it,
and the crate's documentation shows the few lines that carry a command out with none of it.

The guides come with the tool: `trustbelt explain store` and `trustbelt explain application`
print them, and `trustbelt skill --write` writes them beside the skill.

Licensed under the Apache License, Version 2.0: `LICENSE`, `NOTICE`.
