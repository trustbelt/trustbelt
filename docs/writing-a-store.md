# Writing a store

A store keeps the bounded context for the domain: the aggregates, what happened, the outbox, the
commands put off, and the reply to each command. The domain layer is proved on the assumption that
the store keeps one contract, `store::Store` in `crates/trustbelt-domain/src/store.rs`. This page
says what the contract asks of you, the author of an adapter. The trait's documentation says the
same in full. No real store is built yet; `memory::Memory` is the reference.

## What the contract asks

Many writers may use your store at once. You promise one thing about them:

> The commands written to the store take effect one after another, in some order, and each is
> carried out on everything before it in that order.

Every condition of the contract speaks of the store in that order. From it follows what each
method may and may not do:

| Method | May | May not |
|---|---|---|
| `open(id)` | show what other writers did since the caller's last call | show a reply and a bounded context read at two different points of the order |
| `replied`, `request`, `pending` | the same | lose a reply, change a request already in the outbox, or unmark a delivered one |
| `commit`, `reject` | fail, and change nothing, whenever another writer came between this attempt's `open` and the write (a store that is alone: never, unless the command already has a reply) | succeed on a bounded context other than the one the working set was opened on |
| `deliver` | mark one request delivered | change anything else |

"What other writers did" is `moved` in the frame: the bounded context stays sound, every stored
reply stays stored unchanged, the outbox, the journal and the commands put off only grow at their
end, and what was delivered stays delivered. Others' commands are not your caller's writes: the
frame counts the writes a program makes through the store (`writes`), and `commit` and `reject` add
one when they succeed and `deliver` adds one.
That other writers keep the bounded context sound is the one thing the frame assumes and you cannot
check alone: it holds when every writer goes through `execute` and `answer`. Do not let anything
else write to the same tables.

`commit` and `reject` take the working set, so a store that compares what was read with what is
stored now can do so. Nothing obliges you to use it.

Every reply is kept under the frame's `store::CommandId`, the same type for every bounded
context: `Sent(u128)`, a number an actor chose (a UUID fits), or `Answer(u64)`, the answer to the
request at a place of the outbox. Key the replies by both parts, so that `Sent(1)` and `Answer(1)`
are two commands. `answer` reads the request at its place through `request`, and carries the
command out only where it answers that request (`NotAnAnswer` otherwise, with nothing written): a
store that gave another request at a place would let the wrong command through under the answer's
identifier, which is why `request` never changes a request already in the outbox.

Every unit of work your `open` hands out ends in exactly one call: `commit`, `reject`, or
`abandon` when the attempt writes nothing (the command's facts turned out untrue). The frame states
it (`busy`): `open` is called only when no unit of work is open, and `commit`, `reject` and
`abandon` only when one is, and each ends it whatever it answers. A transaction or a lock your
`open` began ends there. When `open` finds that the command already has a reply it hands out no
unit of work, so it must hold nothing once it returns.

## One writer or many

A store states whether it has one writer (`alone`), and never changes its answer.

| Choice | It promises | `execute` and `answer` then promise |
|---|---|---|
| alone: only this program writes | every read changes nothing; `commit` and `reject` succeed exactly when the command has no reply yet | what happened, from the store at the call; never `Conflict` |
| shared: others may write | each read may show what others did (`moved`); `commit` and `reject` may fail whenever another writer came between | what happened, from some later point of the order others moved the store to; `Conflict` only after a write failed |

`memory::Memory` is alone. A real store is shared. A store written in plain Rust, outside
`verus!`, states neither to Verus, which does not see it; the conformance run holds it to what
`Memory` does.

## How to keep it

The means are yours. Three that work:

| Means | How | Cost |
|---|---|---|
| Rows locked for update, unique indexes | `open` reads the aggregates it shows with `SELECT ... FOR UPDATE` in a transaction that `commit` or `reject` ends; a unique index on the command's identifier makes a second reply fail. | Writers that touch the same rows wait for each other, and a transaction stays open while the chain is carried out in memory. |
| Serializable transactions | `open` begins a transaction at the serializable level, and the database fails a write that no serial order explains. | Failures come under load and are reported as `Conflict`; `execute` carries the command out again, a bounded number of times. |
| One lock | one writer at a time, as `Memory` is: a lock taken at `open` and given back at the write or at the next call. | No parallelism at all; enough for a small application or a single process. |

Version numbers on each aggregate, kept by the adapter, are a fourth way. The frame names none of
these, and you may pick another.

## How a store is held to it

No proof checks a real store. The conformance run (`crates/trustbelt-conformance`,
[conformance.md](conformance.md)) drives your store and `Memory` with the same random commands and
compares what each holds after every one. It is evidence about the sequences it drew, never proof,
and it runs one writer at a time: what other writers do in between is played by a store that
misbehaves on purpose, not by real concurrent writers. It is built and has run only `Memory`
against itself; no real store has been through it.
