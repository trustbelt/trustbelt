<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs store`. -->

# store: Writing a store around a domain: the port, a command carried out, the outbox, writers.

A store keeps a bounded context for its domain: the aggregates, what happened (the journal), the
outbox, and the reply to each command. Only the domain is proved. A store is plain Rust: nothing
proves it, it rests on Rust's types and on you, and the conformance run compares it with the
reference store in memory. The domain is consistent given that what the store hands it was written
by the domain's own chains.

## given: What the domain gives a store: the port, the working set, and what each method answers.

`bounded_context!` writes two things a store uses: the port, whose conditions your store keeps,
and the working set over it, proved in the domain crate:

| What | Example | What it is |
|---|---|---|
| the port | `ShopPort` | a trait of named methods: a read and a write for each table, and a question for each walk of a whole table a fact makes; you write the body of each |
| the working set | `ShopWorking<R: ShopPort>` | a unit of work over your port: it reads an aggregate through the port when a command first needs it, holds what it wrote in memory, and gives it back through the port's writes when you ask (`written`) |

The working set carries a command out in memory, with everything its policies issue at once
(`trustbelt_domain::work::carry`): that is proved. Writing what came of it is yours.

| Method of the port | One for each | Example | You answer |
|---|---|---|---|
| a read | table, and aggregate alone | `fn order(&mut self, key: OrderId) -> Option<Order>` | the aggregate stored under the key, or none |
| a question | walk of a whole table a fact makes, walk of a list of the command that reads a table, question written by hand | `fn join_any_member(&mut self, command: Join) -> bool` | what the fact's formula says of what is stored: from an index, `SELECT EXISTS (SELECT 1 FROM members WHERE card = $1)`, or in one query for every element, `WHERE id = ANY($1)` |
| a write | table, and aggregate alone | `fn put_order(&mut self, key: OrderId, order: Order)` | keep it under the key, in your transaction |

`trustbelt expand -p <crate> <Context>` prints the port of your context, each method with its
condition. The conditions are proved of the port that holds the context in memory
(`ShopInMemory`); your port is trusted to keep them, and the conformance run tests it.

### whole: `Whole` and `Held`: which working set a store carries out, and which a store in memory holds.

`carry` and `Store::Working` ask `Whole`: the working set of a context over any port, which
`bounded_context!` writes `Whole`, but of a context with a command whose fact a tie states (`facts:
tied`), which is driven only joined with its tie; and the joined working set of a `joins`.
`Memory`, the reference store, asks `Held` too: `initial` and `copied`, which the block writes
for the working set over the port that holds the context in memory (`ShopInMemory`). A store over
your own port needs `Whole` alone.

### joined: A domain of several contexts: the joined working set, its ports, its enums.

A `joins` is one bounded context to a store, written by the block:

| What | Example | What it is |
|---|---|---|
| the working set | `HireWorking<B, C, R, M>` | over a port of each context, in the order of `joins`; `HireWorking<BookingsInMemory, CoursesInMemory, RacksInMemory, MembersInMemory>` in memory |
| its port | `hire_ports(b, c, r, m)`, `hire_ports_apart(port)` | the ports of the contexts, in pairs, and taken apart again |
| its kinds | `HireExternal`, `HireActor`, `HireEvent`, `HireRequest`, `HireRejection`, `HireWaiting` | an enum of each kind, a variant for each context: `HireExternal::Bookings(..).into_joined()` builds what the working set takes, `HireEvent::from_joined(..)` reads what it gives |

Your store implements each context's port as for that context alone. The working set checks a
fact a tie states against the port of the context it reads, carries a command and what it issues
into the other contexts in one unit of work, and gives back each port's writes; write them all in
one transaction.

## carry: A command carried out, with nothing but the frame.

A store needs no crate but the frame. These are the lines that carry a command out:

```rust
use trustbelt_domain::context::Routed;
use trustbelt_domain::work::{Over, Working, carry};

let mut working = ShopWorking::over(rows);          // a unit of work over your port
if !ShopWorking::<Rows>::permits(&actor, &command) {
    return Refused::NotPermitted;                    // nothing read, nothing written
}
if !working.checks(&command) {
    return Refused::Untrue;                          // a fact of the command is not true
}
// `carry` requires the context steady and the command true of it. Your store holds what the
// domain's chains left, and `checks` just found the facts true: keep both.
match carry(&mut working, &Routed::External(command)) {
    Ok(work) => {
        let waiting = working.awaiting(&command);    // what the sender still waits for
        let rows = working.written();                 // each aggregate written through the port
        // In one transaction: the rows, `work.happened` (the journal), `work.outbox` (requests),
        // `work.later` (commands put off) and the reply under the command's identifier.
    }
    Err(rejection) => {
        // Nothing changed. Tell the sender; keep the reply if a repeat must get it again.
    }
}
```

That is all the domain asks. The pages after this one (`trustbelt docs store skeleton` on) are
one way to do the rest, which you may take, change or leave.

## skeleton: The skeleton of a store in `trustbelt-application`, and the reference in memory.

`trustbelt-application` holds a skeleton of a store in plain Rust: `store::Store`, a shape of a
store, and `execute`, `answer` and `send_later`, which carry a command out against one; and
`memory::Memory`, the reference store, everything in memory, one writer.

```rust
use trustbelt_application::store::{
    CommandId, Conflict, ContextOf, DecidedOf, Opened, OutgoingOf, Place, ReceiptOf, Store,
};
use trustbelt_domain::work::{ActorOf, ExternalOf, Work};

impl Store for Database {
    type Working = ShopWorking<Rows>;

    fn replied(&mut self, id: CommandId) -> Option<ReceiptOf<Self::Working>> {
        // SELECT actor, command, reply FROM replies WHERE id = $1
    }

    fn open(&mut self, id: CommandId) -> Opened<Self::Working, ReceiptOf<Self::Working>> {
        // BEGIN; the reply if one is kept (and COMMIT), or a unit of work over this transaction
    }

    fn abandon(&mut self, working: Self::Working) {
        // ROLLBACK
    }

    fn reject(&mut self, id: CommandId, actor: &ActorOf<Self::Working>,
              routed: &ExternalOf<Self::Working>, working: Self::Working,
              decided: &DecidedOf<Self::Working>) -> Result<(), Conflict> {
        // INSERT INTO replies ..; COMMIT, or Err(Conflict) when the database refused it
    }

    fn commit(&mut self, id: CommandId, actor: &ActorOf<Self::Working>,
              routed: &ExternalOf<Self::Working>, working: Self::Working,
              work: Work<ContextOf<Self::Working>>,
              decided: &DecidedOf<Self::Working>) -> Result<(), Conflict> {
        // working.written(); INSERT the journal, an entry of the outbox for each request and
        // each command put off, the reply; COMMIT, or Err(Conflict)
    }

    fn entry(&mut self, place: Place) -> Option<OutgoingOf<Self::Working>> {
        // SELECT entry FROM outbox WHERE place = $1
    }

    fn undelivered(&mut self) -> Option<Place> {
        // SELECT place FROM outbox WHERE NOT delivered LIMIT 1 (FOR UPDATE SKIP LOCKED)
    }

    fn deliver(&mut self, place: Place) {
        // UPDATE outbox SET delivered = true WHERE place = $1
    }
}
```

## execute: What `execute`, `answer` and `send_later` give and write, case by case.

`execute`, `answer` and `send_later` give `Result<Decided, Unavailable>`: what the domain
decided, one of three outcomes by its name (`Decided::Rejected`, `Nothing`, `Happened`), or why the
domain was not asked. What `execute` does with it:

| Case | Answer | Written |
|---|---|---|
| an identifier kept for the outbox (`CommandId::Answer`, `CommandId::Later`) | `ReservedForAnswers` | nothing |
| the actor may not send the command | `NotPermitted` | nothing |
| a reply is kept under the identifier, same actor and command | the reply kept | nothing |
| a reply is kept, another actor or command | `IdentifierTaken` | nothing |
| a fact of the command is untrue | `Untrue` | nothing |
| carried out, and something happened | `Happened { awaited }` | the chain and the reply (`commit`) |
| carried out, and its own step decided nothing | `Nothing { awaited }` | the reply (`commit`, with no event) |
| rejected by the domain | `Rejected(rejection)`, as `carry` gave it | the reply (`reject`) |
| the write failed `tries` + 1 times | `Conflict` | nothing |

`answer` carries out the answer to the request at a place: `NoRequest` where none stands there,
`NotAnAnswer` where the command is not one its `answered by` names. Under an answer's identifier
only an answer that changed something is kept: one the domain rejected, or decided as nothing, is
told to its sender and not kept, so the request stays open for a later answer.

## outbox: The outbox: a place for each entry, never given again, and delivery.

| Rule | Why |
|---|---|
| a place is a key your store gives an entry when it writes it: unique, never given again | an answer's identifier is its request's place, so a place given twice would let one answer stand for two requests |
| places need not follow one another | a database's sequence, a UUID cut to 64 bits, anything unique |
| an entry is a request (`Outgoing::Request`) or a command put off (`Outgoing::Later`), written with the command that issued it | both are delivered by the same step |
| `entry` gives what stands at a place, never something else later | `answer` checks the request at the place before it carries the answer out |
| `undelivered` gives one entry not delivered, any one | which, and who takes it among several workers, is yours |

## writers: One writer or many: each command takes effect on everything before it.

The commands written to your store take effect one after another, each on everything before it.
`commit` and `reject` take effect right after the `open` that handed out the unit of work, or fail
with `Conflict` and change nothing; `execute` then carries the command out again from what is
stored. Every unit of work `open` hands out ends in exactly one of `commit`, `reject` and
`abandon`.

| Means | How | Cost |
|---|---|---|
| rows locked for update, a unique index on the reply's identifier | each read of the port `SELECT .. FOR UPDATE`, in the transaction `open` began | writers of the same rows wait for each other |
| serializable transactions | `open` begins one at the serializable level | failures under load, answered `Conflict` after the tries |
| one lock | one writer at a time, as `Memory` | no parallelism; enough for one process |

Let nothing but the domain's chain write the tables of a context: the domain's invariants hold of
what its chains wrote, and of nothing else.

## conformance: How a store is held to the reference store in memory.

`trustbelt-conformance` runs the same random operations on your store and on `Memory`, and
compares after each: the answers, the aggregates, the replies, the journal, and the outbox, each
entry matched to the reference's by what it holds, commit by commit, since each store gives its
own places. Implement `trustbelt_conformance::port::Inspect` for your store (every aggregate, the
journal, every entry with its place and whether it was delivered), take your domain's model
(`Model`), and in a test:

```rust
use trustbelt_conformance::run::{Settings, run};

#[test]
fn my_store_conforms() {
    let settings = Settings { seeds: 0..4, cases: 64, length: 1..=40 };
    if let Err(failure) = run::<ShopModel, _>(&settings, || Database::empty()) {
        panic!("seed {}: {}", failure.seed, failure.message);
    }
}
```

It is evidence about the sequences it drew, never proof, and it runs one writer at a time.
