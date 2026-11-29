<!-- The tool carries this page and prints it with a page for each rule, which it writes from its
own registry of the rules: `trustbelt docs rules`. -->

# rules: The rules of the tool: what each holds, why, and a case it accepts and one it rejects.

What binds a crate beyond its blocks is a rule of the tool. The gate `rules` of `trustbelt check`,
and `trustbelt verify` before Verus runs, read every crate of the workspace, on what is written
and on what each block becomes, and a finding prints as `rule: path:line: what is wrong and what
to write instead`. With `-p`, they read every crate the run proves or rests on; the others are named
on one line, `rules: not read, ..`.

Each member of the workspace is of one kind, and the kind decides the rules it is held to: the
frame, `trustbelt-domain`, which must be proved; the frame's macros, `trustbelt-macros` and the
`trustbelt-dsl` it builds on; a domain crate, a proved crate other than the frame (its manifest
sets `[package.metadata.verus] verify = true`), written in the blocks; and a plain crate, which
Verus does not verify and which reaches the frame through its dependencies (a store, an
application, an adapter, a crate of tests). A crate that does not reach the frame is held to no
rule; `patches`, `provenance`, `macros` and `tied` hold for the workspace as a whole.

A tie's crate is read with the crates of the contexts it names (`manifest`, `known`, `named`),
and `tied` reads every tie and `joins` of the workspace together.
