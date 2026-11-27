---
name: trustbelt-domain
description: Write or change a business domain in a TrustBelt workspace, where the rules of a business are statements that Verus proves. Use when a crate depends on `trustbelt-domain`, when asked to start or change a domain (a value, an aggregate, a state, a command, an event, an invariant, a policy, a scenario), or when the `trustbelt` tool refuses a crate.
---

# Writing a domain in TrustBelt

TrustBelt is a framework for business applications in Rust. The rules of a business are written
as statements in a domain crate, and Verus proves that the code keeps them. Its command-line
tool, `trustbelt`, checks a domain and carries everything there is to know about writing one.

## Everything else is in the tool

This page holds only what is true of every release. The forms a domain is written in, the rules,
the steps of a change, the examples, how to write a proof and what to do when one fails belong
to a release, and the tool you have installed prints those of its own, a small page at a time:

    trustbelt docs

It says what to read first and lists every area. Read before you write. Never write a form from
memory, from another project or from a copy kept in a file, and do not guess one from Rust.

## What never changes

- Never weaken a statement to make a proof pass. A feature that contradicts a statement is a
  result: stop, and tell your person which statement and in which case. Changing it is theirs.
- A plain `cargo build` that passes proves nothing. Work is done when the tool's own check
  passes, and you report what it printed.
- Where the tool refuses something, its message says what to write instead. Write that.

## Installing and updating the tool

    cargo install trustbelt --locked   # installs it, or replaces it with the newest release
    trustbelt --version                # the release you have

The tool and the workspace it checks are of one release, so an update is a decision of your
person: update when asked, then read `trustbelt docs` again. If the tool is not installed and
you cannot install it, stop and say so.
