# Writing a store

A store keeps the bounded context for the domain: the aggregates, what happened, the outbox, the
commands put off, and the reply to each command. The domain layer is proved on the assumption that
the store keeps one contract, `store::Store` in `crates/trustbelt-domain/src/store.rs`. This page
says what the contract asks of you, the author of an adapter. The trait's documentation says the
same in full. No store on a database is built yet; `memory::Memory` is the reference, and
`example/on-demand` is a store that loads each aggregate on demand, written as an adapter's author
writes one, over maps.

## The port

A store is represented in a domain in one way only, and a domain reaches a store in one way only:
through named methods that take parameters, and nothing else. `bounded_context!` writes them, from
what the blocks already say, in one trait for each bounded context, its port (`ShopPort`; `trustbelt
expand -p <crate> <Context>` prints it). You write the body of each, with the query of your choice,
the best your database has, and the one atomic write of a command. You are never handed a closure, a
generic table or a command to match on, and no method has a body you did not write.

| Method | One for each | Example | Holds |
|---|---|---|---|
| a read | table, and aggregate alone | `fn order(&mut self, key: OrderId) -> Option<Order>`; `fn book(&mut self) -> Book` | the aggregate `shows()` holds under the key, or none |
| a question | walk of a whole table a fact makes, walk of a list of the command that reads a table by key for each element, and question written by hand | `fn join_any_member(&mut self, command: Join) -> bool`; `fn accredit_all_members(&mut self, command: Accredit) -> bool`; `fn enrol_joined(&mut self, command: Enrol) -> bool` | the fact's own formula over `shows()`, or the helper formula written by hand that the fact calls; you answer it from an index, `SELECT EXISTS (SELECT 1 FROM members WHERE card = $1)`, or in one query for every element, `WHERE id = ANY($1)` |
| a write | table, and aggregate alone | `fn put_order(&mut self, key: OrderId, order: Order)` | `shows()` holds it under the key afterwards |

`shows()` is a formula of the trait: the bounded context at the point of the order the unit of work
was opened on. A read and a question leave it as it was. A question takes the command's key and the
command where the walk reads them; a walk inside the arm of a read by key is asked with that read's
key, and holds where the aggregate under it is in a state of that arm (the lender's
`accept_offer_any_loan(id)`: does the applicant of this application have a loan outstanding, a join
in SQL). Its name is the command's and the table's, numbered where one fact walks the same table
again (a second walk of `loans` would be `accept_offer_any_loan_2`); a walk of a list is named
after the command, `all` or `any` and the list (`accredit_all_members`), and a question written by
hand after the command and the code of its formula (`enrol_joined`, of `spec_joined`). The domain
reads at most the bound of a list, its first places, and a gap among them satisfies no condition:
answer so. The same reads and questions
serve the reading of a command's facts (`work::ReadsFacts`), which the application layer's `send`
asks of the unit of work your `open` handed out, before it carries the command out on that same
unit of work; the reading writes nothing. Without that layer, a caller of `execute` reads them
on a unit of work of its own over your port, which is thrown away, not committed. A method is named after the aggregate its table holds, which the
block knows without guessing a plural (`orders` holds `Order`: `order`, `put_order`); where two
tables hold the same aggregate, after the table (`drafts_at`, `put_drafts`).

What is left to you:

1. A type of your own that implements the port, a handle on your connection or transaction for one
   unit of work. Your `open` makes a unit of work over it, `<Context>Working::over(port)` (the frame's
   `work::Over`), which has read nothing: it asks a read or a question of the port when a command
   first needs an aggregate, keeps nothing it read (caching what you read is yours to decide), and
   holds only what it wrote.
2. Your `commit` calls `working.written()`, which puts each aggregate the command created or changed
   through your writes, in the order written, and gives the port back; then you write what happened,
   the requests, the commands put off and the reply, all in your one atomic write (a transaction).
   You never look inside a working set.
3. The rest of `Store` below, which is the same for every bounded context.

`Memory` keeps the whole context in the port that holds it in memory, `<Context>InMemory`, which the
block writes and proves against every `ensures`, a question by walking every aggregate, or the
list and a read by key for each element, or by calling the code written by hand. Your answer
from an index is trusted to equal the formula, as the rest of this contract is, and the conformance
run holds it to the reference.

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
check alone: it holds when every writer goes through `execute` and `answer`, or through the
application layer's `send` and `send_answer`, which keep it sound too ([The application
layer](application.md)). Do not let anything
else write to the same tables.

`commit` and `reject` take the working set, so a store that compares what was read with what is
stored now can do so through its port. Nothing obliges you to use it.

Every reply is kept under the frame's `store::CommandId`, the same type for every bounded
context: `Sent(u128)`, a number an actor chose (a UUID fits), or `Answer(u64)`, the answer to the
request at a place of the outbox. Key the replies by both parts, so that `Sent(1)` and `Answer(1)`
are two commands. `answer` reads the request at its place through `request`, and carries the
command out only where it answers that request (`NotAnAnswer` otherwise, with nothing written): a
store that gave another request at a place would let the wrong command through under the answer's
identifier, which is why `request` never changes a request already in the outbox.

Every unit of work your `open` hands out ends in exactly one call: `commit`, `reject`, or
`abandon` when the attempt writes nothing (the command's facts turned out untrue, or, through
`send`, the command its facts completed is one its sender may not send). The frame states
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
| Rows locked for update, unique indexes | each read of the port reads its row with `SELECT ... FOR UPDATE`, in a transaction that `open` begins and `commit` or `reject` ends; a unique index on the command's identifier makes a second reply fail. | Writers that touch the same rows wait for each other, and a transaction stays open while the chain is carried out in memory. |
| Serializable transactions | `open` begins a transaction at the serializable level, and the database fails a write that no serial order explains. | Failures come under load and are reported as `Conflict`; `execute` carries the command out again, a bounded number of times. |
| One lock | one writer at a time, as `Memory` is: a lock taken at `open` and given back at the write or at the next call. | No parallelism at all; enough for a small application or a single process. |

Version numbers on each aggregate, kept by the adapter, are a fourth way. The frame names none of
these, and you may pick another.

## How a store is held to it

No proof checks a real store. The conformance run (`crates/trustbelt-conformance`,
[conformance.md](conformance.md)) drives your store and `Memory` with the same random commands and
compares what each holds after every one. It is evidence about the sequences it drew, never proof,
and it runs one writer at a time: what other writers do in between is played by a store that
misbehaves on purpose, not by real concurrent writers. It has run `Memory` against itself, and the
store of `example/on-demand` against `Memory` for the shop and the tool hire; no store on a database
has been through it.
