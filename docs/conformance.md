# The conformance run

`crates/trustbelt-conformance` is a plain crate, not proved, that holds a store to the reference
store (`trustbelt_application::memory::Memory`) by running the same random operations on both and
comparing. Only the domain is proved: a store, the reference among them, is plain Rust, and this
run is the evidence about it. It also holds the stores that misbehave on purpose, so that tests
reach what `execute` does after a conflict and when other writers act between its attempts.

## What it does

| Part | What it is |
|---|---|
| `run::run` | draws sequences of operations (`proptest-state-machine`, reproducible from a seed, shrunk on failure), runs each on a fresh store under test and a fresh `Memory`, and compares after every operation |
| the oracle in `run` | holds the reference to what `execute` makes of each answer, since both stores share it: a reserved identifier is refused, a kept reply is given to its own actor and command and `IdentifierTaken` answered to anyone else, a reply stored by another writer between attempts is answered and never `Conflict`, an answer past the outbox is `NoRequest`, a command that does not answer the request at its place is `NotAnAnswer` and changes nothing, an answer the domain rejected or decided as nothing is told and not kept, an answer the model draws answers its request, and every unit of work ends |
| `port::Misbehaving` | wraps any store: fails the next writes with a conflict, or carries another command out between the opening of a unit of work and its write, under an identifier of its own or the same one, then fails the write as a store that checks what was read would; counts attempts, writes, and the units of work it hands out and how each ends |
| `port::Dropping` | a planted fault: silently drops one write (an aggregate, an event, a request, a reply); the run must catch each |
| `coverage::Coverage` | what a run made happen; `check` fails if an external command, a rejection, a failure, a repeat, a delivery, an answer or any of the operations below never had its effect, unless the model excuses it with a reason. A rejection is counted once, whatever its reason: the reason is the domain's, which the run compares with the reference's, and each error of a command has its example, proved, in its `command!` |

The operations: a command under a new identifier, as wide as a UUID; an identifier used before sent
again with the same command and actor, with another command, or with the same command by another
actor; an actor sending under the identifier of an answer; delivering the entry the reference gives
as one not delivered (`undelivered`), and a place no entry has; answering a delivered request through `answer` with an answer
the model draws, with a command drawn as an actor's (which `answer` refuses where it does not answer
the request), and at a place that holds no request. The identifier sent again may be an answer's, so an answer delivered twice is in
the run. Actors without the permit and untrue facts come from the domain's generator. Both stores
are wrapped in `Misbehaving` and armed alike, so every run also goes through the repeat after a
conflict, and through a reply for the same identifier stored by another writer between two attempts.

Compared after each operation: what `execute` or `answer` answered, and what the command carried out
in between was answered; how many writes and attempts were asked for, and how many units of work
were left open; what entry was delivered; every aggregate, as the store gives them whole for the
run (`port::Inspect::whole`, in the port that holds the context in memory, `ShopInMemory`); what was
kept of every identifier used so far (the actor, the command and the reply); the journal; and the
outbox, read through `port::Inspect`: each entry, request or command put off, and whether it was
delivered. Each store gives its own places, so the run matches the entries of the store under test
to the reference's commit by commit, by what they hold, and compares them under the reference's
places; and what a store gives as not delivered (`undelivered`) must wait to be delivered. Domain values are compared through their `Debug` text where the domain gives no
`PartialEq`. The store under test may have a working set of its own, over a port of its own, of the
same bounded context: what is compared is what both give.

What each store of `port` does with each method of a store is in its documentation:
`Misbehaving` passes reads on, and a write it fails gives the unit of work back to the wrapped
store with `abandon`; `Dropping` passes everything on but the one write it drops.

## How a store's author uses it

1. Implement the context's port for the rows of your store (`ShopPort`, a body for each named
   method), `trustbelt_application::store::Store` for the store, with
   `<Context>Working<YourRows>` as its working set, and `port::Inspect`: every aggregate, put into
   the context's port in memory (start from `Held::initial()` and call its writes), the journal in
   order, and every entry of the outbox with its place and whether it was delivered. `Inspect::whole` is the run's own way to read every aggregate,
   not a method of the port.
2. Take the domain's model (`Model`), written once beside the domain, as `example/shop/conformance`
   does: how aggregates are compared, how commands are drawn, the actors, the answers to each
   request (each a command its `answered by` names), and the names of the kinds of commands. `example/lender/conformance` is the model of a
   larger domain. A domain of several contexts is one model of the joined context: its working
   set over the port of each context in memory, its kinds through `into_joined` and
   `from_joined` (`example/hire/application/tests/hire.rs` runs it on the reference).
3. In a test, give `run` a function that makes a fresh store holding what `Model::reference`
   holds, and fail on its `Err`. From `example/shop/conformance/tests/conformance.rs`, where the
   store under test is the reference itself:

```rust
fn settings() -> Settings {
    Settings {
        seeds: 0..4,
        cases: 64,
        length: 1..=40,
    }
}

#[test]
fn memory_conforms_to_itself() {
    if let Err(failure) = run::<ShopModel, _>(&settings(), reference) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}
```

The failure names the first difference and lists the shrunk sequence; the same seed draws it again.
Nothing in the generic part assumes the store is in memory or cheap to clone: the store is made once
per sequence and read through `Store` and `Inspect` only.

`example/on-demand` is a store written so, over maps, for the shop and the tool hire: each table in
a map behind the context's port, every call counted, its places its own (from 1000, seven apart),
and the latest entry not delivered the one it gives to deliver next. Its tests show that recording a payment for one
order among five asks for that order and its parcel alone, that the fact of `Join` is answered from
an index of the cards with no member read, and that the run finds both stores answering as `Memory`
does, the tool hire through a model of its own that draws `Join` and `Ask`.

## What it does not do

- A fault in `Memory` itself is not seen by running `Memory` against itself; the oracle and the
  coverage check notice only what they name, and `Memory`'s own tests the rest.
- A command put off is marked delivered by the run, not sent: no model of the examples puts one
  off. `trustbelt-application`'s own tests send one through delivery.
- It runs one writer at a time; the other writer is played by `Misbehaving`, at the first write
  of an attempt.
- It does not check that the draw reaches each error a domain declares: a rejection is counted
  once, whatever its reason. Each error has a proved example in its `command!`.
- Nothing is proved: the run is evidence about the sequences it drew.
