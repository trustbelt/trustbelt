# The domain layer

A domain crate describes a bounded context in five blocks: `value_objects!`, `aggregate!`,
`command!`, `bounded_context!` and `scenario!`, the procedural macros of `trustbelt-macros`. Each
block writes, inside `verus! { .. }`, the implementations of the frame's traits that it stands for,
and Verus proves them against the obligations the frame (`crates/trustbelt-domain`) states once.
The definitions a block writes from the author's text (`consistent`, `transition`, `permitted`,
`truthful`, `awaited`, `asked_for`, `reaction`, `sound`, `steady`, `step`, `applied`) are not
proved to say what that text says: the macros' tests hold, for each place of each block, that a
text written there stands in the function it becomes. Beside the blocks, by hand inside `verus!`,
stand only proofs, helper formulas, and code proved equal to a formula (the rule `blocks`). Each
name a block declares is declared by one block of the crate, and a name a block writes of yours
(`OrderEvent` of `Order`) that you also declare is refused at your line (the rule `taken`).

Read the shop, `example/shop/domain/src/lib.rs`, 388 lines, beside this page: it is the smallest
complete domain. The other examples, and what each is for, are in the [README](../README.md).
`trustbelt expand -p <crate> [<block>]` prints what a block becomes, as plain Rust inside `verus!`;
`trustbelt document -p <crate>` the document generated from the blocks ([below](#the-document-generated-from-the-blocks)).

## What a domain crate is

- One crate for each bounded context. A small product starts with one.
- It depends on `vstd`, `trustbelt-domain` and `trustbelt-macros`, and on crates of shared values
  of its workspace, and on nothing else (the rule `manifest`; see [Several bounded
  contexts](#several-bounded-contexts)). It has no database, no clock, no
  network, no serialisation and no randomness, so there is nothing in it to mock.
- Everything it knows about the world arrives as a value: the time, an external system's answer,
  who is acting.
- Everything it wants done leaves as a value: an event, or what its policy issues.
- Its manifest sets `[package.metadata.verus] verify = true`, so `trustbelt verify` proves it.
  That one key, which `cargo verus` reads too, makes a crate a domain crate.

Only the domain is proved. A crate Verus does not verify that depends on the frame is a plain
crate: a store, an application, an adapter, a crate of tests. It may hold tests and depend on
anything. It implements no trait of the frame, beside the port of a context, which is the domain's,
and it calls none of the blocks (the rule `plain`): there, the obligations would be erased and
nothing would prove them. `trustbelt-application` holds a skeleton of a store and of an
application in plain Rust, which a plain crate may use or leave ([Writing a
store](writing-a-store.md), [The application layer](application.md)).

### The imports

`trustbelt fmt` writes them, `use trustbelt_macros::{..};` with the blocks a file calls among
them, and the gate `format` fails while a file's imports are not what it writes. Before them, the
gate parses each file as the rule `unparsed` does, and a file that does not parse is reported in
that rule's words and given to no formatter. By hand a file
imports only what a proof by hand names of `vstd` and the frame (under `#[cfg(verus_only)]` where only proofs use it; `trustbelt
docs rules hidden`). A part of a bounded context is read where the declaring block stands, so its
names are imported there.

## The forms of the blocks

`trustbelt docs blocks <block>` prints every form of a block, a page each: what it is for, the
block whole as `trustbelt new` writes it, each field in order with what it decides and how it is
written, and every other form, each quoted from an example where one writes it (`value_objects`,
`aggregate`, `command`, `bounded_context`, `part`, `scenario`). A test expands every form it
prints with the block's own macro.
The sections below say what each block becomes and what Verus proves of it. What a block refuses,
it says at the line, with what to write.

Each entry ends with one mark, the last of a list too: a `,` (`initial: NotPlaced,`, a row
`NotPlaced => 5,`), or a `;` after the head of a command, a row of `examples` and a command of
`commands`. An entry that ends in braces (`Order(id) { .. }` in `waiting` and `policies`) takes
none. The other mark, or none, is refused with the entry written with its own.

## Value objects

Every number and every text of a domain has a type, with a name and a meaning. `value_objects!`
declares them; outside it a bare number or text is refused (the rule `literals`), and so is taking
a value apart with `.0` or building one from a bare number (the rule `inside`).

**What it becomes.** A struct around the integer (`pub struct Attempts(pub u8)`) that can be a key
of a table, its constants, and each operation twice: a formula (`spec_one_fewer`) that counts in
mathematical integers, and code (`one_fewer`) that counts in the type's own integer. Two values of
one number compare as `==` compares them: `<`, `<=`, `>` and `>=` (`after.attempts <= before.attempts`)
are written in every formula and decision with no operation declared, a formula of each (`spec_lt`
and its kin) and `PartialOrd` for the code, whose order `vstd` is told is that of the formulas. A
list of names (`Payment`) becomes an enum, and one of two names the frame's `ChoiceOfTwo` as well,
which a fact that says when a field is one of them reads ([The bounded context](#the-bounded-context)); a record a struct with named fields, a choice whose
variants carry values an enum; neither has operations. An operation that gives `nat` or `int` is a
measure, a formula only (`count`, used by `steps left`). A text and a list become what [A text and
a list](#a-text-and-a-list) below says.

**What Verus proves.** The code of each operation equals its formula, so the code never overflows:
`one_fewer` must check `self > NONE` before it subtracts. Where the check is one Verus does not see alone (a product
checked by a quotient, `self <= LIMIT / length`), a lemma by hand gives it: `fn times(self, length:
Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within { .. }`, which the code calls
first ([Writing a proof](proofs.md)). The code of a comparison gives what its
formula says, as an operation's does.

**The names an author reads.** In an operation, `self` and its parameters, each the number it
holds, and the constants of its type by name (`other <= LIMIT`), each the number it stands for. A
literal equal to a constant of the type is refused there, naming the constant, so that a changed
constant changes the operation with it; an operation compares with a number of its own, as
`at_least_one` does, and two values of the type with an operator.

Example data is the one exception to "no bare number": in `examples`, in the value or the context
after `refuses` beside an invariant of a state or of the context, and in `scenario!`, a value is
written with its number inside, `OrderId(7)`,
a text with its content, `Address("12 Mill Lane")`, and a list with its elements,
`Lines([Line { item: ItemId(3), quantity: Quantity(2) }])`.

**What a value may be made of.** A bare type of Rust names no meaning of the domain, so the blocks
refuse one where a domain holds a value (`bool`, a machine integer, `nat`, `int`, text, a
collection, `()`), at the type, with what to declare in its place:

| Where | What it may be |
|---|---|
| what a number wraps, `Attempts(u8)` | one machine integer alone: `u8` to `u128`, `i8` to `i128`, `usize`, `isize`; a flag is a choice, a value made of others a record |
| what a text wraps, `Address(Text)` | the frame's `Text` alone |
| what a list holds, `Lines(List<Line>, at most 10)` | a value of the domain, a list among them (`List<Lines>`) |
| a field of a record or of a variant of a choice | a value: a number, a choice, a record, a text or a list of `value_objects!`, of this crate or of a crate of shared values it depends on |
| a parameter of an operation | a value, as a field; a number of the block is read inside as the number it holds |
| what an operation gives | `bool` for a condition (what invariants and decisions read), `nat` or `int` for a measure (a formula only), or a value; never a bare integer |

### A text and a list

| | A text, `Address(Text);` | A list, `Lines(List<Line>, at most 10);` |
|---|---|---|
| what it is | text a domain stores, copies and compares for equality, and never looks into: no length, no characters, no joining | at most the number it states of a value of the domain, in the order they were added: every operation reads a list through that bound, so `count` is never more |
| what it becomes | `pub struct Address(pub trustbelt_domain::text::Text)`, a key of a table as a number is | `pub struct Lines(pub trustbelt_domain::list::List<Line>)`, and the frame's operations written for it with its bound (below) |
| what the frame holds | at most 255 bytes of UTF-8, in place (`text::BYTES`) | at most 32 elements, in place (`list::CAPACITY`); the bound written is from 1 to 32 |
| how a value is made | the application gives it: `Text::new("12 Mill Lane")`, `None` for one too long; a decision copies one the command carries | the application gives it: `Lines::new(&[line])`, `None` for more than its bound; a decision writes `Lines::EMPTY` and `.with(line)` for each element, and from another list `.without(..)` and `.replacing(..)` by a condition |
| in example data | with its content, of at most 255 bytes: `Address("12 Mill Lane")` | with its elements, at most its bound: `Lines([Line { item: ItemId(3), quantity: Quantity(2) }])`, or `Lines::EMPTY` |
| what Verus proves | two texts are equal exactly when they hold the same bytes, and two texts of example data with different contents are different, so an example shows the branch of a decision where two texts differ | each operation's code equals its formula, in the frame, once; the block's code of each calls the frame's; and what an invariant over every element needs across `without` and `replacing` (below) |

The operations of a list, each a formula and code proved equal in `crates/trustbelt-domain/src/list.rs`.
A condition, a sum and a replacement are written as a closure that names the type of what it
binds, as a `forall` does; the closure's names are read in its body. A list has no places a domain
names: an element is taken off, or another put in its place, by a condition, as a business says it
("take the line of this item off the order").

| Written | What it is | Code |
|---|---|---|
| `Lines::EMPTY` | the list that holds nothing | the same constant |
| `lines.with(line)` | the list with `line` at its end, or the list as it is once it holds its most: a decision that must not lose a line asks `is_full` first | yes |
| `lines.count()` | how many it holds, a measure (`nat`), for `steps left` and invariants | no: a measure is a formula only |
| `lines.is_empty()`, `lines.is_full()` | whether it holds nothing, whether it holds its most | yes |
| `lines.has(line)` | whether it holds an element equal to `line` | yes |
| `lines.all(\|line: Line\| line.quantity.at_least_one())` | whether every element satisfies the condition | yes |
| `lines.any(\|line: Line\| line.item == command.item)` | whether some element does | yes |
| `rack.tools.first(\|held: Tool\| held.id == command.tool, Tool { id: command.tool, rate: command.rate })` | the first element that satisfies the condition, or the second argument where none does: one element, read by a condition, and what it gives where no element satisfies it is written, never chosen by the frame | yes |
| `lines.sum(Quantity::NONE, \|total: Quantity, line: Line\| total.plus(line.quantity))` | the elements summed from a start, first to last, each step an operation of the domain's own, which says what happens at its bound | yes |
| `lines.without(\|line: Line\| line.item == command.item)` | the list without every element that satisfies the condition, the others in the order they were | yes |
| `rack.tools.replacing(\|held: Tool\| held.id == command.tool, \|held: Tool\| Tool { id: held.id, rate: command.rate })` | the list with every element that satisfies the condition replaced by what the second closure gives of it, an element of the same list; the others as they were, in the same order | yes |

What an invariant needs most of the two is proved in the frame once, and a command that writes
either uses it in its proof that each event lands (`list::group_list`): the list without some
elements, or with some replaced, holds no more than the list did, so a list within its bound stays
within it and `count` does not grow; and what `all` said of the list it still says of the list
without some elements. Of the list with some replaced it still says it when what replaces an
element satisfies the condition too, which Verus sees from the decision (the tool hire's
`Reprice` rejects a rate over the limit), or a proof by hand calls
`List::lemma_replacing_keeps_all`. Of `first`, the same group proves that the element found
satisfies the condition where some element does, is the second argument where none does, and
satisfies what `all` says of the list where some element satisfies the condition or the second
argument satisfies it too: a decision that reads `rack.tools.first(..).rate` reads a rate within
the limit every tool keeps.

An arrow takes these closures as a decision does, so an event carries what changed and not the
whole new list: the tool hire's `Withdrawn { tool: ToolId }: Rack(rack) => Rack { tools:
rack.tools.without(|held: Tool| held.id == tool) }`. A closure's parameter is the closure's own;
anything else the arrow reads is a field of the event or the state it starts from.

A list that arrives from outside, in a command, is made by the application with `Lines::new`,
which refuses more elements than the bound, as `Text::new` refuses a long text; a list made by
hand, field by field, in a plain crate is still read as its first places up to the bound
(`BACKLOG.md`).

An operation a value does not have (`command.lines.last()`, `command.address.is_empty()`) is
refused before the compiler, at its name, with the operations the value has and how one is
declared (the rule `known`), wherever the blocks state the type of what it is called on: a field
of the command or of a state, `self` and a parameter of an operation, a closure's parameter
written with its type. Elsewhere the compiler says `no method named .. found`.

### What a domain cannot hold

Each is refused where it is written, with what to write instead:

| What | Write instead |
|---|---|
| a map (`Map`, `HashMap`, `BTreeMap`) | a table of the bounded context (`orders: Order by OrderId`), or a list of records read by its key with `first` |
| a set (`Set`, `HashSet`, `BTreeSet`) | a list of the block, `Items(List<ItemId>, at most 10);`, and `has`, asked before `with` so that no element is held twice |
| a list or a text held bare (`Vec<Line>`, `List<Line>`, `[Line; 3]`, `String`, `Text`) | a list or a text of `value_objects!`, `Lines(List<Line>, at most 10);`, `Name(Text);` |
| a list of no stated bound, or above 32 | `at most` a bound from 1 to 32; more elements are a table of aggregates, keyed by the owner and a number (one aggregate for each instalment of a schedule) |
| an operation on a text, or anything read in it | nothing: a text is stored, copied and compared |
| a text in a state `initial` builds | an event that carries the text, since a text has no constant |
| time read from a clock (`Instant`, `SystemTime`, `Duration`) | a value the command carries, a number such as `Day(u32);` |

## An aggregate

An aggregate is a container of its states. Its head holds its name and its states, and `handles`,
the commands that change it, is the first field after them, as the tables stand in the head of a
bounded context. Each state says what it holds and the invariant that holds there, and a state
with an invariant gives a value of it that the invariant refuses (`refuses`; `trustbelt docs blocks
aggregate`). An aggregate with `terminal` states is a process, and each command that changes it is
a step of it; `terminal: none` says it is not one, and it then writes no `steps left`.

The end of a process is said once, in `terminal`. `steps left` (the most events still to come)
names only the states that are not terminal, and the block writes 0 for each terminal state. `may
become` says what each state may ever become, `itself` for staying, and what is kept on the way;
a terminal state has no row there: it may become only itself, with every field kept, and the block
writes that row. A row that names a terminal state, in either field, is refused, and so is a
state's own name on the right of its row (`Packed => itself`, not `Packed => Packed`). A row of
several states, in `steps left` or `may become` (and in `decide`, a line of `events`, an arm of a
fact and a row of `waiting`), becomes exactly what one row for each would.

**What it becomes.** A struct for each state that holds something (`OpenOrder`), the enum of the
states (`Order`; a struct for an aggregate of one state), the enum of its events (`OrderEvent`, one
variant for each command of `handles`, holding that command's event), the enum of the invariants of
its states (`OrderInvariant`; the frame's `NoInvariant` where no state has one), and `Aggregate`
for it: `consistent` from the invariants of the states, `transition` from `may become` and the
rows the block writes for the terminal states, `evolved` from the arrows of the commands' events,
and `refused_example` from each `refuses`. A process also gets `Process` (`rank` from `steps left`,
`terminal`), and each of its commands gets `Step`. Each obligation is asserted at the row of the
author's text that says it (the steps left at each state's row of `steps left`, transitivity at the
first row of `may become` from each state, each refused value at its `refuses`, and what the block
writes for a terminal state at that state in `terminal`), so a failure is reported there.

**The names an author reads.** Only those the text binds: an invariant reads the fields of its
state (`attempts`), and a row of `steps left` or `may become` the states it binds (`Open(order)`,
`Open(before) => itself(after)`, `Joined(before) | Rewarded(before) => itself(after)`). In every
block, a name the block writes beside the author's text is its own: a name of the author's
spelled the same neither reads it nor hides it.

**What Verus proves.** Every event is a transition, and every loop of a process is bounded: a
process in a terminal state takes no further event (`lemma_terminal_is_final`). Where Verus does not
see an event go along a way, or lower the steps left, alone (a product of two numbers), `, proved
by lemma_..` after the command in `handles` or after the row of `steps left` names a lemma by hand
the block calls first, with the aggregate before the event and after it. An invariant that
refuses nothing of its state does not verify. The full statement is the row of `Aggregate` in
[the frame's table](#the-frames-blocks-behind-them).

## A command

A command is a request to do something, and it can be rejected. Its block says what can come of
it (`trustbelt docs blocks command`). Each line of `events` is an arrow of the aggregate, and the
events of an aggregate are those of the commands that change it. `decide` is a tree of conditions
over the states, written for every state; an event is decided only in a state it has an arrow
from. Who may send a command is not said here: the bounded context says it, once, for each
command. A command that carries nothing is written by its name alone, `Pack creates Parcel;`,
and so wherever it is sent: `now Pack(id)`, `when Pack`, `sends Pack(OrderId(7))`.

**A command that creates its aggregate** says so, `PlaceOrder { .. } creates Order;`, beside
`RecordPayment { .. } changes Order;`, and the bounded context routes it `creates orders`, as the
rule `known` holds. The frame decides it only where no order stands under its key yet, on the
order's initial value (`created_in`), and rejects it before any decision where one stands. So its
`decide` has the one row of the initial state, `NotPlaced => ..`, its arrows start there and its
examples are given it; the block writes the rest of the decision, nothing, which the frame never
asks for, and no error is declared for a case no context can give. The command implements the
frame's `Creates`, one that changes `Changes`, and the frame's `created_in` takes only the first
and `handled_in` only the second, so a command is decided only where its word says.

**A command that changes its aggregate** is decided only on one that stands under its key: the
frame rejects it where nothing stands there (`handled_in`). Where no arrow leads back to the
initial state, an aggregate that stands is never in it, so `decide` has no row of the initial
state, its arrows do not start there and its examples are not given it; the block writes the arm
of that state, nothing, which is never read. The shop's `RecordPayment` writes `Paid | Closed =>
nothing,`, and `NotPlaced | Paid | Closed => nothing,` is refused by the rule `known` with the row
shown without `NotPlaced`. Where the initial state is met, because an arrow leads back to it, the
context holds the aggregate alone, or it has one state, `decide` names it as every other state.

**A field `from facts`** is a claim about the context, not data of the sender: the row of the
command in `bounded_context!` says after `facts:` what it equals, the working set reads its value
from the context by that fact for the application that sends the command (`work::ReadsFacts`),
and the unit of work holds it true. The tool hire's `Join { card: Card, card_use: CardUse from facts } creates Member;`
carries whether some member already holds the card, and its row says `facts: (command.card_use ==
CardUse::Taken) == members.any(..)`. Such a row is refused with `facts: none`, and so is a fact
that does not read each field `from facts`; the command is `external`, and no row of `policies`
issues it, since facts enter only with a command an actor or the outside sends. A command whose
every field is the sender's implements the frame's `NoFieldFromFacts`, which a row of `facts:
none`, an `internal` row and a row of `policies` that issues it each take, so the compiler holds
the first and the last at the row, and the rule `known` says which field.

A fact holds true what the command claims of the context, so its condition reads at least one
field `from facts`: a condition on the context alone (`facts: orders.any(..)` on a command that
carries no such field) rejects the command where no `decide`, error or example says so, and the
rule `known` refuses it at the condition. And it says exactly what each such field equals, in one
form: an equality, `(command.f == Case) == <condition>` or `command.f == <value>`, whose other side
reads the context and no field `from facts`, alone or under `&&`, parentheses, an arm of a `match`
or a branch of `if`. Under `||` or `!`, compared with itself or with a constant alone, the field is
refused where it stands: `command.card_use == CardUse::Free || members.any(..)` says when the card
may be free, not when it is, and lets two members hold one card. A plain field may be read on the
other side (`held.card == command.card`).

So a fact also says how its fields are read, and it determines them: on every way through it,
under `&&`, in each arm of a `match` and each branch of an `if`, it says once what each field
`from facts` equals, so that in every context one value of each makes it true. The working set
reads that value through the context's port, with the same reads and questions the check asks:

| The fact says | The reading |
|---|---|
| `command.f == <value>` | the value |
| `(command.f == Case) == <condition>`, on a choice of two variants that carry nothing | `Case` where the condition holds, and the other variant where it does not |
| `A && B` | what `A` says, then what `B` says |
| a `match` on what a table holds under a key, an `if` | the arm or the branch the context takes |

What does not determine its field is refused, at the place, by the rule `known` and by the block:
`true` as an arm, which leaves every field free in the states of the arm; an arm or a branch that
says nothing of a field another says; a field said twice on one way, where two values may be said;
and `(command.f == Case) == <condition>` where the type of `f` is a choice of three variants or
more, or one whose variant carries values, since where the condition is false the field may be
any of the others (the rule names the variants; for a type of another crate the compiler says it
at the case, through the frame's `ChoiceOfTwo`). Where what a field equals depends on a state, the
`match` stands on the side of the value, with a value in every arm, as the lender's `AcceptOffer`
writes it: `(command.room == BookRoom::HasRoom) == match applications.get(id) {
Some(Offered(application)) => <room for the principal>, Some(NotApplied) | .. | None => true }`,
since where no offer stands the chain posts nothing, which the book has room for. A reading
proved against its fact is what makes the frame's promise hold without a condition: for every
command sent and every context, the reading gives the command with each field `from facts` true
of that context and every other field as it came.

**A state in a pattern** is written by its name alone where nothing of it is read, `Open`, whether
it holds something or not, and with a name where what it holds is read, `Open(order)`; a name
bound and not read is refused, so a binding always says that something is read. The same holds in
`events`, `decide`, a row of `waiting`, a fact's `match`, a `match` of an invariant of the context
over what a table holds, and `aggregate!`; a helper formula by hand is Verus, and writes a state
with its aggregate's path.

**The examples** of a command each name the arrow or the error they give, `given` the aggregate
they start from, and the command sent `when`: `Paid: given open, when RecordPayment { payment:
Payment::Succeeded };`. The state after `given` says which arrow an example walks, so the examples
of an event from several states share its label (`Expired:`), one for each state. `let <name> =
<value>;` at the top of `examples` names a state or a command two rows or more use; a row writes
the name, or `Open { attempts: Attempts::ONE, ..open }` for a value that differs from it in the
fields written. The block puts the values in place before it reads anything, so what Verus is
given is what the values written out give, and the document prints each example written out.

An error's kind is the error without what it carries, and each kind has one example, as each kind
of event has. Give data to an error only where it says something: of the lender's four errors of
`Repay`, only `MoreThanOwed` carries any. The error reaches whoever sent the command as it is,
with what it carries: the bounded context's `Rejection` holds it in the command's own case
(`Rejection::Repay(RepayError::MoreThanOwed { owed })`, "The bounded context").

**The names an author reads.** `command` in `decide`, the command decided; and the names the
text binds: the state in `decide` and in an arrow (`Open(order)`), what a `match` in `decide`
binds, and the fields an arrow's event carries. A binding called `command` in `decide` is refused,
and so is a name of `let` that begins with a capital or is a word of the block (`given`, `when`).

**What it becomes.** The command's struct, and `Decider` for it, so the command is its own decider:
the enums of its events (`RecordPaymentEvent`), of their kinds, of its errors (the shop's
`PackError`) and of their kinds, and of its arrows (one for each state an event starts from,
`ExpiredFromQuoted`); with `errors: none`, the frame's `NoError`; the decision twice, as a formula
(`decided`) and as code (`decide`), for a command that creates its row of the initial state and
nothing elsewhere, for one that changes its rows and nothing in a state they leave out; how each event changes the aggregate (`applied`, `apply`); `Creates` or
`Changes`; and `NoFieldFromFacts` where no field comes `from facts`, or `FieldsFromFacts` where
one does, whose `sent_alike` names the fields that are the sender's.
The proofs are written as one assertion at the line of each arrow and each example, so a failure
is reported there.

**What Verus proves.** Every decision is one of the events and leaves the aggregate consistent;
every arrow is walked by its example, and every error is given by its own. Where Verus does not see
that what an arrow builds keeps the invariant alone (a product of two numbers), `, proved by
lemma_..` after the arrow names a lemma by hand the block calls first, with the aggregate before
the event and after it. So an event or an error
no input gives does not verify, and is deleted.

## The bounded context

`bounded_context!` holds the aggregates in tables, says who may do what, the policy of each event,
what each state waits for and the invariants across the aggregates (`trustbelt docs blocks
bounded_context`). The key of a table, each value a request or a thing awaited holds, and what an
actor carries are values of `value_objects!`; a command binds its key by its name alone,
`PlaceOrder(id)`, as `policies` binds `Order(id)`, and its type is its table's, said once. A type
written in a formula (`forall |id: OrderId|`), in a helper formula or in a proof is no value a
domain holds: a helper over the lender's list of loans counts its places in `int`.

**One row for each command.** Everything the context says of a command stands in its row of
`commands`: `external` or `internal`, its key, `creates` or `on` and its table, and for an
external command, in this order, who may send it (`sent by`), what it says of other aggregates
(`facts:`, a condition, or `none` where it says nothing of them), the lemma written by hand that
proves it where the block does not (`proved by`), and the scenario in which a permitted actor sends it and its chain is carried out (`shown by`):

```rust
commands {
    external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,
        shown by an_order_is_placed_and_its_payment_asked_for;
    external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
        proved by lemma_recording_a_payment_keeps_the_invariants,
        shown by a_paid_order_is_packed_in_the_same_unit_of_work;
    internal Pack(id) creates parcels;
}
```

An internal command has none of them. A row has a doc comment only where it states a fact, and it
says what the fact is: the command's own sentence is the doc comment of its `command!`, which the
document prints. `facts` is always written, `facts: none` where the command says nothing of other
aggregates, because nothing else decides it. A field the fact holds true is declared `from facts`
in `command!` (the tool hire's `card_use`, the lender's `taken`), and then `facts: none` is
refused at the row. A fact a command should carry and does not, where no field says so, is found
by Verus only where an invariant of the context states the rule, as one the command does not
keep (the lender's `one_person_per_pan` and `Register`), so a rule over a table is stated as an
invariant as well.

**Who may send a command (`sent by`).** The permit, which whoever carries a command out checks
before anything else (`Working::permits`).
An actor that carries who it is is always named with the value it must carry, and one that
carries nothing never is. In a context of two or more actors, a list that names every actor, each
without a value, is refused with the advice to write `sent by anyone`, so that a command every
actor may send is said so, and is not mistaken for a list. A context of one actor names it
(`sent by Customer`), and the permit stays that actor's alone when a second actor is declared;
`sent by anyone` there means every actor, so a second actor declared later may send each command
written so, with no block changed. What the permit cannot see is the aggregate: "only the
applicant accepts the offer" is the permit (`sent by Borrower(command.by)`) and an error of the
decider (`if command.by != application.applicant { reject NotTheApplicant }`) together. A permit
holds the sender to the value it names and to nothing more, so a field of the command it compares
is read by `decide`, in a condition or in the value of an event, or by the fact on its row; one
that nothing reads is refused at the permit (the rule `known`), since every actor of that name
could send the command by naming themselves. The lender's `Decide` records who decided,
`Approved { by: command.by, due: .. }`, and `Repay` compares it, `if command.by != loan.borrower {
reject NotTheBorrower }`.

**What the context asks of the outside (`requests`).** Each request with a doc comment and the
type of each value it carries, then `answered by` and the external commands that may answer it,
joined by `|`, or `nothing` where nothing comes back:

```rust
requests {
    /// Ask for a payment of the order.
    AskPayment(OrderId), answered by RecordPayment;
    /// Ship the paid order's parcel, of so many items, to its address.
    Ship(OrderId, Address, Quantity), answered by nothing;
    /// Say that the order is closed, unpaid.
    TellClosed(OrderId), answered by nothing;
}
```

What answers a request is a decision, so it is always written, `answered by nothing` too; left
out, the block refuses the request and shows this form. It becomes `answers`, a `match` with an
arm for each request, and its code `answering`: whoever carries an answer out asks it first
(`answer` of `trustbelt-application` carries a command out under the identifier of a request's
place only where the command answers that request, and refuses any other,
`Unavailable::NotAnAnswer`), so what the delivery brings back is what the block says. The tie is
by the kind of command, not by its key: as far as the frame knows, `RecordPayment(OrderId(8))`
answers `AskPayment(OrderId(7))`. A name after `answered by` is an external command of the context,
each named once: an internal command only a reaction issues, so it is refused there. A row of
`waiting` is asked only by a request something answers, since a state cannot wait for what nothing
brings back.

**What each state waits for (`waiting`).** One table for the whole context, in the shape of
`policies`: a group for each aggregate a table holds by key, with its key, and in it a row for
every state but the initial and the terminal ones, the state on the left, then what the actor is
told with the type of each value it carries, then the requests that bring the answer; or
`nothing`, where the state waits for nothing:

```rust
waiting {
    Application(id) {
        /// The application waits for the KYC provider until this day.
        AwaitingKyc(application) => AwaitingKyc(id: ApplicationId, application.due: Day),
            asked by AskKyc(id), WakeOn(id, application.due);
    }
    Loan(id) {
        // The borrower repays unasked, and a closed loan takes no repayment.
        Outstanding | Closed => nothing;
    }
}
```

A row of `nothing` tells the frame what no row would: the actor is told `Done`, and no request is
owed. It is written so that a state added to an aggregate is not taken to wait for nothing until
someone remembers the table: a state without a row is refused at the table (the rule `known`).
The initial state and the terminal ones have no row, since nothing is awaited before an aggregate
stands or after it ends, and a row of one is refused as following from the aggregate; an aggregate
of one state has only its initial one. A context none of whose aggregates has another state
writes `waiting: none`. A state waits for one thing, which is what the actor is told, so a table names
each state once; one that waits for one of two things (an answer, or its due day) is one row asked
by both requests. The tool hire's requested booking waits for a reviewer whom nobody asks, and the
row is asked by the clock alone (`asked by WakeOn(id, booking.due)`): what the row promises is
that the booking does not wait for ever, not that a reviewer was asked; its quoted booking waits
for the member to accept, asked by the clock on the same day. It becomes two things:

- **`awaited`**, what the actor of an external command is told once the command is carried out:
  what the aggregate it was sent to then waits for (`Reply::Waiting(Payment(OrderId(7)))`), or
  `Done` where its state waits for nothing. A command does not say it (there is no `waits` on a
  command), so the lender's six commands on an application do not each write the same `match`.
- **`asked_for`**, for each event, the requests the row of the state its aggregate is left in names,
  and with it the frame's obligation `Chained::waiting_is_asked_for`: whenever a step leaves an
  aggregate in a state the table names, the policy of that event sends each of those requests,
  among whatever else it issues, unless the aggregate already waited for the same request before
  the step (the same request with the same arguments, read in the context before the step) and the
  command of the step does not answer it (`answered by`; an internal command answers nothing). The
  block proves it with no proof by hand, and asserts it at each row of `policies`: drop `outside
  AskPayment(id)` from the shop's `RecordPayment::FailedWithAttemptsLeft` and Verus refuses it at
  that row, saying which state waits, what it is asked by, and when nothing need be sent. So a
  process that waits for something nobody asked for does not verify.

A request sent when the aggregate entered a state that waits is still open until a command that
answers it is carried out. The event of any other command leaves it open, so nothing needs to be
asked again: the tool hire's review that quotes a price leaves the booking waiting for the clock on
the same due day as the requested booking did, `WakeOn(id, booking.due)`, and its row,
`Review::Quoted => nothing;`, sends nothing. The event of a command that answers closes the
request, so a state that still waits asks again: a failed payment leaves the order `Open`, waiting
for `Payment(id)` as before, and since `RecordPayment` answers `AskPayment`, its row sends
`AskPayment(id)` again. A command that creates its aggregate finds nothing under the key before
its step, where `asked_for` gives no request, so its event sends every request its state is asked
by. A row that sends a request again where it need not is accepted: sending again is the author's
choice.

What the table does not cover is a request no state waits for. The lender's pay-out (`PayOut`,
sent when an accepted offer opens its loan) is not awaited by any state: the loan is outstanding
whether the money left or not, so dropping it from the policy still passes every invariant, which
sees only the context and never what is sent. A scenario catches it: every row of `policies` that
issues something (`now`, `attempt`, `outside` or `later`, not `nothing`) has its event in the
`events` of a scenario that ends in `then` (the rule `reached`; see [A scenario](#a-scenario)), and
the lender's `accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work` states
that the chain of an accepted offer sends `PayOut`, so without it that scenario does not verify.

`events` (in each `command!`) is where a reader sees the arrows of an aggregate, and `policies` is
where they see the flow of the bounded context. They are read as written, or drawn in the document
generated from the blocks (below).

**A thing for each element of a list (`each`).** A row is a list of things issued, in order, in
any combination: `now`, `attempt`, `outside`, `later`, and `each`, which issues one of those four
for each element of a list its event carries, in the list's order: after `each`, the field of the
event that holds the list, which the row names, and a closure that names the type of each element,
as a list's `all` does, and gives what is issued for an element with its word, read from the
element. From the tool hire, whose course held certifies each member on it and has their
certificates printed, and whose accreditation certifies each member of the group the command
carries:

```rust
        Course {
            Enrol::Enrolled             => nothing;
            Hold::Given { attendees }   =>
                each attendees, |attendee: MemberId| now Certify(attendee),
                outside PrintCertificates(attendees);
            Accredit::Accredited { members } => each members, |member: MemberId| now Certify(member);
        }
```

An order placed that reserves each line and asks for the payment is `Place::Placed { lines } =>
each lines, |line: Line| now Reserve(line.item), outside AskPayment(id);`. The commands may go to
a different aggregate for each element, or to the same one twice, and an empty list issues
nothing. What is fixed, and refused at the author's word otherwise:

| | |
|---|---|
| the word | `each` first, and what it issues after the closure with its word: `now each ..`, `attempt each ..`, `outside each ..` and `later each ..` are refused, each with the form to write |
| the list | a field of the event the row names (`Hold::Given { attendees }`), whose value is a list of `value_objects!` (the rule `known`), at most 32 |
| the closure | one element, its type written, the type of the list's elements; what it reads of an element is a field the element has (the rule `known`) |
| what it issues | one thing, of the kind its word asks, as in a fixed thing (`now` and `attempt` an internal command, `later` an external one with its reason, `outside` a request); no `each` inside an `each`: a list inside each element is not walked ([BACKLOG.md](../BACKLOG.md)) |
| a command it issues | may lead on at once; its weight counts in the row's, so that a cycle through an `each` is refused at the block |
| a request it sends | does not count as what a state that waits is asked by, since the list may be empty: send that request beside the `each` |

Its reaction is the fixed things of each stretch in `seq!` and the list's `spec_each` of the
closure for each `each`, joined with `+` in the row's order; its code the same in `vec!` and the
list's `each`, joined with the frame's `policy::in_turn`. The chain is the links of each stretch in
turn (`lemma_carried_joined`, `lemma_linked_joined`): a fixed stretch link by link, and a stretch
for each element the frame's fold of whole chains over the elements (`context::linked_each`,
`lemma_linked_each`), each command with everything it leads to at once meeting the context the one
before it left. Every command of the fan is carried out in the unit of work, so nothing in it may
reject the command (`Sound::command_keeps_sound`): the first link checks what an element needs, or
an invariant of the context holds it, as the tool hire's `everyone_on_the_course_is_a_member`
holds that each member on the course joined, or a fact of
the command says it of each element of a list it carries, as the tool hire's `Accredit` says that
each member of the group joined (`command.members.all(|member: MemberId| match members.get(member)
{ .. })`, below). Such a fact reads each element against the context before the command: where
the commands of the elements before it change what it reads (two lines that post to one account,
each with room alone), the fact does not say that the later one fits, and the proof fails; say
then what the whole list needs. A command whose row has an `each` is proved by hand ([Writing a
proof](proofs.md)). It is not a mass operation: a command for each aggregate of a
table (a schedule over every loan) is still sent from outside, one command for each.

**A fact** of an external command is a condition over the command's key and the command, checked
by the unit of work against what the store shows before any decision, and again on every repeat; it
reads a table in one of three ways: one aggregate by its key, every aggregate, or one aggregate by
its key for each element of a list the command carries; and an aggregate alone by its name, as an
invariant does (the lender's `Repay`: `book.cash.debit.can_add(command.amount)`). A condition over a
whole table is written as it means, `members.any(|member| ..)`, which the proofs read; nothing of a
query or an index is written in a domain. The unit of work asks it of the store as a question of
the context's port, a named method that takes the command (and its key, where the condition reads
it) and answers the condition (`join_any_member(command)`); the store promises that the answer
equals the condition over the context it shows, and may answer it from an index of its own without
reading a member. Its `ensures` is the condition as written; the reference store answers it by
walking every aggregate, proved, and the conformance run holds any other store to it.

A condition on each element of a list the command carries is the frame's `all` or `any` of a
field of the command, the element's type written, whose closure reads a table by key, as the tool
hire's `Accredit`:

```rust
        external Accredit on course, sent by Staff,
            facts: (command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {
                Some(Joined) | Some(Rewarded) => true,
                Some(NotJoined) | None => false,
            }),
```

It is a question of the port too (`accredit_all_members(command)`), which a store may answer with
one query over every element's key; the reference store walks the list with the frame's `all`,
reading the table for each element, proved. Inside the closure a table is read by key alone: a
walk of a whole table, another list that reads one, a list held by an aggregate and `sum`,
`without` or `replacing` are refused at the word, each with this form.

**A question written by hand.** Where none of these says what a fact needs, it calls a helper
formula written by hand, given each table it reads, each aggregate alone, `command` and the key, each
by its name, as the tool hire's `Enrol`: `facts: (command.standing == Membership::Member) ==
spec_joined(members, command)`. Beside it in `verus!` stand the formula, a `spec fn` whose name
begins with `spec_`, with a doc comment, over each table as a `Map` (the document prints it), and
its code of the same name without `spec_` over each table held in memory, whose one `ensures` is
the formula over what the table holds:

```rust
pub open spec fn spec_joined(members: Map<MemberId, Member>, command: Enrol) -> bool {
    is_member(members, command.attendee)
}

pub fn joined(members: &Table<MemberId, Member>, command: Enrol) -> (out: bool)
    ensures
        out == spec_joined(members@, command),
{ .. }
```

The block opens neither: the fact is a question of the port (`enrol_joined(command)`) whose
`ensures` is the formula over what the store shows, the port that holds the context in memory
answers it by calling the code, proved against it, and `checks` and the reading of a field `from
facts` call the port as for any question. It stands inside no walk.

**An invariant of the context** is its name, its formula and, after the word `refuses`, a context
it refuses, its tables in braces as a state's refused value is, with no `;` between them. A
`forall` names its trigger at its binder, `forall |id: OrderId| #![trigger parcels.has(id)] ..`,
the one form, which the document leaves out. In a `match` over what a table holds (`match
orders.at(id) { .. }`) a state is written as in a fact, bare, with a binding where what it holds
is read, and the block writes its aggregate's path; a helper formula by hand is Verus, and writes
the path itself.

**A table that lists its keys** (`listed in opened`) holds the list in the bounded context, and the
unit of work holds it as a ghost: each creation that stores an aggregate adds the new key at its
end. The frame keeps the list holding every key of its table, each once (`listed_once`, part of
`steady`), so a proof by hand and an invariant read it from a steady context and write nothing to
carry it (the lender's sum over its loans, `outstanding_of(loans, opened)`, counts each loan once
by it). A context written out that holds something in a listed table writes its list beside it,
`opened: [LoanId { application: ApplicationId(1) }]`.

**An aggregate alone** is there from the start, so no command creates it, and a command to it names
no key, in a scenario too. Its actor is told `Done`, and a proof by hand of it takes the context
and the command alone (`proof fn lemma_..(lender: Lender, command: Adjust)`).

**The names an author reads.** In a fact and in the value of an actor in `sent by`, `command`,
the command sent, and its key by the name its row gives it (`id` in `RecordPayment(id)`); in a
fact and an invariant, each table by its name (`orders.get(id)`,
`orders.has(id)`); and the names the text binds: the key of a row of `policies` (`Order(id)`) and
the fields of its event the row names, which it reads and nothing else (`RecordPayment::Paid {
address, items }`, and the event alone, `PlaceOrder::Placed`, where it reads none; the block writes
the `..`), the key a group of `waiting` binds and the state its row binds, and what a walk, an arm
or a `forall` binds. A binding that would hide `command` or the key is refused. In a part, the same.

**What it becomes**, in short; `trustbelt expand` shows the rest:

| Written | Becomes |
|---|---|
| the block | the context's struct (a `Map` for each table, in specifications only), the enums `External`, `Internal`, `ExternalKind`, `DomainEvent`, `Request`, `Actor`, `Rejection`, `Awaited`, and `BoundedContext`, `Chained` and `Sound` for it |
| `sent by` | `permitted` (a formula) and `permits` (its code) |
| `facts` | `truthful`, and `checks` through the context's port, each fact in a function of its own whose one `ensures` says it gives `truthful` of the context the store showed; a question of the port for each walk of a whole table the fact makes, each walk of a list that reads a table, and each question written by hand; `ReadsFacts` of the working set for each command with a fact, its reading through the same reads and questions |
| `waiting` | `awaited` (and `awaiting`, its code) and `asked_for` |
| `commands` | `step`, an arm for each command, each the frame's one step on a table (`context::stepped_in`); `Meets` for each external command, the aggregate it decides on; for each external command without `proved by`, the lemma of its one step; `example_is_carried` from each `shown by` |
| `policies` | the reaction, as formula and as code, and the weight of each command, so that a cycle of reactions is refused at the block |
| `invariants` | a formula for each invariant over the tables it reads, `sound` that joins them, and `unsound_example` from each context after `refuses` |
| the working set | the port, `<Context>Port`: a read and a write for each table, and the questions; `<Context>Working<R>` over any port, which holds what the unit of work wrote and asks the port for the rest, with `Working` and `Over`, `Happens` for each table, a function of `apply` for each command, so that the code of no function reads every command, and a function for each table that gives the port what the unit of work wrote of it, which `written` calls, so that no proof reads the writes of every table at once; and `<Context>InMemory`, the port that holds the whole context in memory, with `Whole` for the working set over it |

**Why a command is rejected.** `Rejection` says it, and nothing narrows it on the way out. It has a
case for each external command, which holds the error of that command's own decision with what it
carries, and the frame's three refusals, which are no decision of a command:

| Case | When |
|---|---|
| `Repay(RepayError)`, one for each external command | the command's own `decide` rejects it: `Rejection::Repay(RepayError::MoreThanOwed { owed: Paise(3000000) })` |
| `NotFound` | no aggregate stands under the key the command names |
| `AlreadyExists` | an aggregate stands already under the key of a command that `creates` one |
| `ChainRejected` | a command the chain issues at once is rejected, and the whole command with it: never in a sound context with the command's facts true (`Sound::command_keeps_sound`) |

So the reason a command meets is its own error, `NotFound` or `AlreadyExists`, and the order in
which its errors are checked is the order of its `decide`, which the author writes. A command of
`errors: none` has its case too, holding the frame's `NoError`, which its decision never gives: a
block sees only its own text, so `bounded_context!` names the error of each command by its
`Decider` and cannot leave out those that have none. No command may be named `NotFound`,
`AlreadyExists` or `ChainRejected`. `step` gives the reason as a formula (`context::refused_in`,
`refused_creating`, `refused_alone`), and the working set's `apply` gives the same as code, proved
equal, from what the table says (`table::NotHandled`).

Each arm of `step`, `applied` and `reaction` is a formula of its own, and every proof the block
writes hides `step` and reads the arms of its own chain alone, so that a proof costs about the
same in a context of any size; an obligation that speaks of every command is proved a piece at a
time, the commands of one table, twelve at most, in a lemma of their own, so that no query holds
an arm for every command ([How large a context can be](#how-large-a-context-can-be)).

**What Verus proves.** Every step keeps the context steady and is the context before it with its
one event applied; every chain ends; every external command keeps the invariants, and each kind is
carried out in its example, in a context the commands reach, so a command always rejected, one
nobody may send or a fact never true does not verify; and the reading of each fact gives, in every
context, a command its fact holds true. An invariant that refuses nothing beside the
others, or that the states' invariants already imply, does not verify at its `refuses`. The full
statement is the rows of `BoundedContext`, `Chained`, `Sound` and `Meets` in [the frame's
table](#the-frames-blocks-behind-them).

### A bounded context in parts

A large context may be written in parts, in other files of its crate, each beside its aggregate
(`trustbelt docs blocks part`). The block that declares the context names each part in `parts`, which
only a context in parts writes; the tables, `parts` and `actors` stand there alone.
A crate is still one bounded context: one declaring block.

**Each field once.** A part, and the block that declares a context in parts, write only the fields
they hold something in, and a part never writes `<field>: none`. Of `commands`, `requests`,
`waiting`, `policies` and `invariants`, one that no block of the context holds anything in is
written `<field>: none` once, in the declaring block, so that "nothing waits" is still a statement
someone wrote; a field left out everywhere is refused there, with its name. A context in one block
writes all five, each a body or `none`.

**The order.** What the context says is the declaring block's entries, then each part's, in the
order of `parts`, field by field. After that everything is as for one block: the same checks, the
same expansion, the same proofs and the same document, split by aggregate and not by part.

**Names are read where the declaring block stands.** A type, a command, a lemma or a scenario a
part names is imported in the file of the declaring block, and `trustbelt fmt` writes it there; a
part's file needs only `use trustbelt_macros::bounded_context;`. A proof by hand a part names
stands in the part's file and is read there: that file imports what the proof names, and the
declaring file the lemma ([Writing a proof](proofs.md)).

**What a part becomes.** A part is read in its own file first, so an error in its text is
reported at its line there; then it becomes a `macro_rules!` that holds its text, and the last
part expands the whole context where the declaring block stands. Every rule reads a finding in a
part at the part's line. `trustbelt expand` prints the gathered context for the declaring block,
and for a part the `macro_rules!` it becomes.

## A scenario

A scenario is one command carried out in a stated bounded context, and all that comes of it,
proved on concrete values (`trustbelt docs blocks scenario`). A domain crate holds no test: what a test
would show is proved as a scenario. It starts from one of three contexts, written in `given`:

| `given` | The context | What is proved of it |
|---|---|---|
| `initial` | the bounded context before anything happened | that it is reached, by no command |
| `after <scenario>` | the context that scenario ends in, its `then` | that it is reached from the initial context by the commands of the scenarios before it, each true and carried out, from their endings |
| `supposing Shop { .., rest: empty }` | a context written out, which no command need reach: the rows it names, every other table empty | that each aggregate keeps the invariant of its state; nothing more |
| `supposing Shop { .., rest: after <scenario> }` | the context that scenario ends in, with the rows it names put in | the same, the rest being a context reached and so steady |

The shop's scenarios are one history: `an_order_is_placed_and_its_payment_asked_for` starts from
`initial`, the payment's stories start `after` it, and the last failed payment after the second.
A scenario `after` names, or `rest: after` of a context supposed, ends in `then`, and every chain
of `after` starts from `initial` (the rule `named`). A scenario that a row of `commands` names
after `shown by` starts from `initial` or `after` another. Any other scenario may suppose its
context, and says so in the word `supposing`, which the document prints: the shop's rejection
inside a chain starts where an order is placed, with its parcel packed already, a context that
breaks an invariant across aggregates and that no command reaches. A context supposed always ends
in `rest:`, so that it says where it departs from: from nothing, or from a context reached.

**`then` says what changed.** A table written in `then` names only the aggregates the command and
its chain changed or created; every other aggregate of that table, every table it does not name,
each list of keys and each aggregate alone it does not name, is as it was in `given`. An aggregate
that stays in its state writes the fields that changed and `..before` for the rest; one that moves
to another state is written whole; a list of keys that changed is written whole. A command that
changes nothing ends `then: nothing,`.

```text
then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },
```

Verus is given the context `given` with these rows put in (`given().orders.insert(OrderId(7),
..)`, a field kept read from what `given` held under that key), a closed term, so the whole context
is still stated; and, at the line each is about, that the aggregate written with `..before` stood
in that state in `given`, that each row differs from what `given` held there ("this is what it
was: delete the row"), and that each field written beside `..before` differs too. So what `then`
lists is exactly what changed. `before` stands only after `..`, so that no ending is computed from
the beginning.

**An ending states values.** `events`, `outside` (the requests the policies send out, the word of
the policy) and `reply` are written in every scenario that is carried out, also when a list is
empty (`outside: []` says nobody is asked or told); `later` only where the chain puts a command
off, and the block proves that nothing is put off where it is not written. An operation called in
an ending (`due: Day(100).later_by(Days(7))`) is refused: the ending states the value, so that it
checks the operation instead of computing it again. A constant (`Attempts::THREE`) is a value. A
list too long for a line is written one entry a line.

**Values named once.** `let <name> = <value>;` at the top of a scenario names a value two places
of it or more write, and a field written alone, `{ buyer: BuyerId(1), address, lines }`, takes the
value of that name, as in `command!`'s `examples`; a name used once or never is refused, and a
short key such as `OrderId(7)` reads better written out. A scenario does not see another
scenario's names, and the document prints each scenario written out.

A scenario ends in `then` and the fields after it; in `rejected:`, with the error of its own
command (`rejected: Repay::MoreThanOwed { owed: Paise(3000000) }`, proved in the aggregate the
command meets, with exactly that value) or with the frame's refusal it meets (`rejected:
NotFound`, `AlreadyExists` or `ChainRejected`), and either way the block proves that the chain
gives exactly that `Rejection` (`Rejection::Repay(RepayError::MoreThanOwed { owed: Paise(3000000)
})`); in `untrue` (the command's facts are not true of `given`, so the unit of work turns it away
before any step); or, for an actor who may not send the command, in `unauthorized` with no
`given`: whether an actor may send a command does not depend on a context. Where the command's own
decision rejects it, a scenario that names a refusal of the frame fails at that word and asks for
the error. `rejected: NotCarriedOut`, the word of the release before, is refused at that word with
the three refusals to name instead. An actor that
carries who it is is written with its value, so `unauthorized` shows another person of the same
role turned away, as the lender's `another_borrower_cannot_accept_in_the_applicants_name` does.

**Every row of `policies` that issues something is shown by a scenario.** No invariant sees what
a command sends or puts off, so the rule `reached` asks, of each row that issues something (`now`,
`attempt`, `outside` or `later`; not `nothing`), a scenario that ends in `then` and names the
row's event, of that command on that aggregate, in its `events`, wherever it starts. One is
enough for an event, whatever it carries and however many arrows it has. Verus proves the
scenario's `events`, `outside` and `later` exactly, the lists of the whole chain, so a scenario in
which something is dropped from the row no longer verifies. A command issued at once that gives no
event in the chain shown leaves no trace in it, so dropping it from the row is not noticed. A row
no scenario shows is still proved as written, so `trustbelt verify` does not refuse it; `check`
does.

**What it becomes**, in short; `trustbelt expand` shows the rest:

| Written | Becomes |
|---|---|
| the scenario's name | its lemma, and beside it a module of the same name that holds everything else it writes (`a_paid_order::then()`), so that one import brings both; under `#[cfg(verus_only)]` |
| `given`, `when` | formulas for its bounded context, actor and command; from `initial` or `after` another, its `history` and a lemma that the history reaches its context (`is_reached`) |
| `when` with a fact | a lemma at the line of `when` that the fact is true of `given` |
| `then`, `events`, `outside`, `later`, `reply` | a lemma for each part of the ending, at its line, which walks the chain with the frame's lemmas, never unfolding it, and reads the arms of its own chain alone; `later` at the scenario's name where it is not written |
| `then` | the context `given` with its rows put in, compared table by table at each table's line and field by field at `then`; and a lemma that each row, field beside `..before`, list and aggregate alone differs from `given` (`then_names_what_changed`) |
| a context supposed | that every aggregate keeps the invariant of its state and each list holds the keys of its table once, each at its own line; after a scenario, that its ending is reached and so steady |
| `rejected:` | the chain walked as far as a rejection a level in, and the rejection it gives stated with its value; with a refusal of the frame, a lemma at that word that the command's own decision does not reject it |
| `proved by` | `ended()`, the ending as one value, and each part asserted from the lemma named, no walk |

**Three walks.** The block reads which walk a chain takes from the events `events:` writes, as the
policy of each says (each event's `issued_one_by_one` and `issues_at_once`, which
`bounded_context!` writes), and walks each part of the ending in a lemma of that walk:

| The chain | The walk | As far as |
|---|---|---|
| a line: each event issues at once one command, written first and alone in its row, or nothing | `lemma_one_command_follows`, level by level | 20 events |
| the things a first event issues, none of whose commands leads on at once; an `each` among them, beside fixed things or alone | `lemma_link`, a link for each thing and for each element | the things the ending counts |
| any other shape: a fan after a line, a fan whose commands lead on, a row of two commands at once that each lead on | depth first, in the order the events happen, one thing issued at a time (`lemma_walk_begins`, then `lemma_walk_on` for each link) | 7 events |

A list a row issues something for each element of (`each`) is written out in the scenario's data,
so that its length is known: the tool hire's
`the_course_is_held_and_each_member_on_it_certified` shows each member certified under their own
key and the certificates printed,
`a_member_on_the_course_twice_and_rewarded_before_is_left_as_they_are` a member on it twice whose
certification decides nothing, `a_voucher_is_raised_written_and_each_posting_posted` a fan after a
line (the voucher raised issues `now Write(id)`, whose event issues `each postings, |posting:
Posting| now Post { .. }`), `the_fees_of_the_day_are_billed_each_charged_and_posted` a fan whose
commands lead on (each fee charged posts it at once), and
`a_voucher_with_a_fee_is_written_posted_and_its_fee_charged` a row of two commands at once that
each lead on. The 7 events are measured: a walk of 7 events proves at under 4% of the solver's
limit in each lemma, and Z3 follows the links of 8 no further, far within that limit. A chain
neither of the first two walks takes, of more events than that, is told at the scenario's name
(`` the chain of `Raise` is too long for the walk of its shape ``), with what to do: fewer
elements in the scenario's data, the command that leads on first and alone in its row, which
makes the chain a line, or `proved by`.

**`proved by`.** Where no walk takes a true scenario, its author proves the ending by hand and
names the lemma after the ending, the last field, written only there:

```text
        reply:   Done,
        proved by lemma_a_voucher_of_five_postings_and_a_fee,
```

The lemma has one statement for every scenario: carrying the command out in `given` gives the
ending, written by the block as one value, `ended()`:

```text
pub proof fn lemma_a_voucher_of_five_postings_and_a_fee()
    ensures
        carried(<scenario>::given(), Routed::External(<scenario>::command()))
            == Ok::<Carried<Hire>, Rejection>(<scenario>::ended()),
```

The block walks nothing and asserts each part of the ending from the lemma, at the part's line,
so the ending stays a statement of the block and Verus still proves it; a lemma that proves
something else fails at the part it does not give. The rule `named` holds the lemma to exist,
and the document names it under the story (`The ending is proved by hand, in ..`). How
to write it short, splitting the chain and walking each part with the frame's lemmas, is in
[Writing a proof](proofs.md#a-scenario-proved-by-hand).

**What Verus proves.** The ending, part by part, and that a context reached is reached.

**The names an author reads.** None: a scenario writes values, and names the scenario it starts
after.

## What one block names of another

A block is a macro and sees only its own text. What one block names of another (an aggregate a
command `changes`, a state `decide` or `waiting` names and what it holds, a row of `policies` for
each event, the actor of a scenario and what it carries) the rule `known` reads over every block of
the crate, before the compiler, and says at the author's line what to write; `trustbelt docs
rules known` says it in full. A state is spelled the same in every block: `Open` where nothing of it is
read, `Open(order)` where it is. While a block names another wrongly, the rule
`reached` says nothing: what it would find unreached is then most often that mistake.

## Where what a block writes stands

Verus proves a crate a module at a time, each module in one process of the solver, the functions
of a module one after another; before each module it prunes the crate to what that module's
functions reach. A proof by hand reaches the whole context, and standing in one module with what a
block proves, it made Verus prove the block's functions against the whole context too. So each
block writes what it becomes in a module of its own, a child of the module of its file, and gives
every name back where it stands, so that a name is read as before, from the file and from every
other (`crate::shop::Order`, `Shop::lemma_step_pack`, `group_context`); what you write by hand
beside the blocks is a module of Verus of its own, with nothing to move:

| Block | Its module | What stands in it |
|---|---|---|
| `value_objects!` | `<first value>_values` (`order_id_values`) | the implementations of its values: their operations as formula and as code, and the frame's traits; the types stand where the block does |
| `aggregate!` | `<aggregate>_aggregate` (`order_aggregate`) | everything: its states, event and invariants, `Aggregate`, and `Process` and `Step` where it is a process; `pub use order_aggregate::*;` gives each name back |
| `command!` | `<command>_command` (`record_payment_command`) | everything: the command, its event, kinds, errors and arrows, `Decider`; given back the same way |
| `bounded_context!` | `<context>_context` (`shop_context`) | its types, the frame's traits for the context and its working set, the port that holds it in memory; given back the same way |
| `bounded_context!`, more than 15 commands | `<context>_proofs_<n>` and `<context>_working_<n>`, a piece of about ten commands each | the lemmas of its commands and tables, and the working set's functions, each piece a share of every kind, so that the pieces weigh alike |
| `scenario!` | none | its lemma and the module of its name stand in its file, as before |

The types the compiler derives functions for (`Clone`, `PartialEq`) move with their block: those
functions too would be proved beside the proof by hand. A child module reads every name of its
parent (`use super::*;`), so the text of a block means in it what it means beside the block; a
path in the text that starts at the parent (`super::values::Money`) is written one module deeper,
and a `broadcast use` written by hand at the top of the file, inside `verus!`, which reaches every
function of that module, is said again in the block's module, so that it reaches what the block
proves, as the lender's `broadcast use lemma_sum_along_one;` does. Each module costs Verus memory
that grows with the crate ([How large a context can be](#how-large-a-context-can-be)), so a block
writes one, and a context a piece for each ten commands, never one for each item. `trustbelt
expand` shows each module; rustc and Verus name a type by the module it stands in
(`shop_context::Shop`).

## Where a proof the blocks write fails

[Where Verus refuses a domain](failures.md) has a row for every obligation that can fail in a
domain crate: what you wrote, where Verus points, what it says, what it means and what to do.

## Writing a proof

Each external command needs one proof that it keeps the invariants: the block writes the proof of
its one step where its row names no lemma, as for one whose events issue nothing at once, and a
lemma by hand, named after `proved by`, proves it otherwise ([Writing a proof](proofs.md)).

Four other proofs a block writes may be given an argument by hand where Verus does not find it
alone (a product of two numbers, a quotient, a helper that calls itself): a lemma named after
`proved by` beside an arrow of `command!`, a command of `handles` or a row of `steps left` of
`aggregate!`, or an operation of `value_objects!`. The block calls it and then asserts the
obligation as it does without it, so the statement stays the block's ([Writing a
proof](proofs.md), "An argument for a proof a block writes").

## The frame's blocks behind them

Each block writes implementations of the frame's traits. Read this table when an error names a
trait, or when you change the frame. Every trait carries `#[diagnostic::on_unimplemented]`: the
compiler's note says which block writes the trait and what in the block is missing.

| Trait | Written by | What the frame requires of it |
|---|---|---|
| `aggregate::Aggregate` | `aggregate!` | the aggregate is `Copy`; `evolve` equals `evolved`; the initial aggregate is consistent; every event is a `transition`; `transition` is reflexive and transitive; a value is consistent exactly where it `keeps` each invariant of `Invariant`; the `refused_example` of each invariant is `of_state` and does not `keep` it, or (`NoInvariant`) every value is consistent |
| `process::Process` | `aggregate!`, with `terminal` states and `steps left` | the rank, the steps left, is 0 exactly at the terminal states |
| `process::Step` | `aggregate!`, for each command of a process | every event lowers the rank |
| `decider::Decider` | `command!` | `decide` equals `decided` and `occurred` equals `aggregate_event`; `event_lands`; `example_walks_its_arrow`; `example_gives_its_error` |
| `decider::Creates`, `decider::Changes` | `command!`, for a command that `creates` its aggregate or `changes` one | nothing: a command is created in a table (`created_in`, decided on the aggregate's initial value) only if it implements `Creates`, and handled in one or alone (`handled_in`, `handled_alone`) only if it implements `Changes` |
| `table::Key` | `value_objects!` for each number, record and text | `same_key` is equality |
| `context::BoundedContext` | `bounded_context!` | the commands, the domain events, requests, rejections, actors, `permitted`, `answers`, `awaited`, `asked_for`, `truthful`, `external_kind`, `initial`, `step`, `applied`, `reaction`, `weight`, `steady` and `sound` |
| `context::Chained` | `bounded_context!` | every step keeps the bounded context steady; every step is the context before it with its one event applied, or as it was where nothing happened, and nothing else changed (`step_is_what_happened`); a command put off carries no fact; a command issued at once weighs less than the command that led to it; the policy of every event that leaves an aggregate in a state that waits sends what `asked_for` names, but a request the aggregate already waited for before a step whose command does not answer it (`waiting_is_asked_for`) |
| `context::Sound` | `bounded_context!` | a context is sound exactly where it is steady and `keeps` each invariant of `Invariant`; the `unsound_example` of each invariant is steady and does not `keep` that invariant, or, where it gives none, every steady context keeps it (for `NoInvariant`, the one invariant of `invariants: none`, every steady context is sound); the initial bounded context is sound; `command_keeps_sound`: every external command, carried out whole, leaves a sound context sound, and nothing after its own step rejects it; `example_is_carried` for each kind of external command, in a context its example's history reaches from the initial one |
| `context::Commands` | `bounded_context!`, for `External` | that the context it names has these external commands: a bound the compiler checks |
| `context::Meets` | `bounded_context!`, for each external command, with the key of its table, or `()` on an aggregate alone | `step` rejects the command where `meets` gives no aggregate, and otherwise exactly where the decision on the aggregate it gives rejects it (`step_decides_on_what_it_meets`) |
| `table::Happens` | `bounded_context!`, for each table | `made` equals `of` |
| `work::Working` | `bounded_context!` (the working set) | `apply`, `react`, `permits`, `answering`, `checks` and `awaiting` equal `step`, `reaction`, `permitted`, `answers`, `truthful` (of `opened_on`, the context the store showed) and `awaited`, and none changes `opened_on`; `checks` and `awaiting` leave the view as it was; `same_command` and `same_actor` are equality; `kept_aside` copies the writes and `back_to` returns to them |
| `work::ReadsFacts` | `bounded_context!`, for the working set, for each external command whose row states a fact | `read_facts` gives the command `sent_alike` the one given, with its fact true of `opened_on`, and changes neither the view nor `opened_on` |
| `decider::FieldsFromFacts` | `command!`, for a command with a field `from facts` | nothing: `sent_alike` holds two commands alike in every field but those `from facts` |
| `decider::ChoiceOfTwo` | `value_objects!`, for a choice of two variants that carry nothing | `other` is the variant that is not the one given |
| `work::Over` | `bounded_context!`, for the working set over every port of the context | `over` shows what the port shows, with nothing written; `written` gives a port that shows the view |
| `work::Held` | `bounded_context!`, for the working set over the port that holds the context in memory | `initial` holds the initial bounded context; `copied` holds what it copies |
| `work::Whole` | `bounded_context!`, for the working set over every port, but of a context with a command whose fact a tie states (`facts: tied`); `joins`, for the joined working set | nothing: a marker that `carry` and a store's `Working` ask, so that a context whose fact a tie states is carried out only joined with its tie |
| `work::Joinable`, `work::Completes` | `bounded_context!`, for a context that writes `open` | an entry and a command carried out as one side of a pair: `Joinable` the step of each, `Completes` the command with each field `from facts` read, those a tie states left as they came |
| `both::Open` | `bounded_context!`, for a context that writes `open` | `entry` and `admits` what `open` says; each entry admitted is carried out whole and keeps the context sound and what `stands` says (`entered`); `stands` holds after `stage` (`staged`) |
| `both::Tie`, `both::Joint`, `both::Link` | a tie (`tie of .. to ..;`) | the facts it states, what an event of the left issues into the contexts after it and the invariants across, as formulas; every command of the left `faithful` in the pair; every command and entry of a context after it keeps the invariants across |
| `pair::Knit` | a tie, for the working sets of the pair | `issues`, `checks` and `completes` equal the tie's formulas |

A part of a bounded context writes none of these: they are written once, for the whole context,
where the declaring block stands. What the frame assumes of the names the blocks write and Verus
cannot state (the kinds are the events, errors and external commands by name, each arrow is of its
kind, each `meets` reads its command's table and key) the rule `unstated` holds, in `verify` too.

## Carrying a command out

A command is carried out as one unit of work: its own step, which gives one event or none, then
everything the policy of that event issues `now`, depth first and in order, each seeing the
bounded context the ones before it left. The frame defines this once, as `context::carried`, and proves the code (`work::carry`)
equal to it.

- **A rejection anywhere rejects the whole command.** Nothing of it is written. An `attempt` is
  the stated exception: it is skipped. And the frame asks that nothing after the first step
  rejects it (`Sound::command_keeps_sound`): in a sound context with its facts true, a command
  whose own step is carried out is carried out whole. So every rejection a command meets is one
  its own block writes (`decide`, `sent by`, `facts`), where a reader sees it, or a refusal of the
  frame at its first step (`NotFound`, `AlreadyExists`); the block's lemma of one step states it,
  and after a lemma by hand the block asserts it at the lemma's name.
- **That nothing happened is told apart from done.** A command whose own step decides nothing (a
  late or a repeated answer) is carried out with no event: its chain is the context as it was,
  with nothing sent out and nothing put off, and a chain has no event exactly there
  (`context::lemma_nothing_happened`). `work::carry` gives the chain's events as code, so the
  caller reads "nothing happened" as its events empty.
- **A chain ends**, because a command issued at once weighs less than the command that led to it.
- **A command starts a chain, or happens only inside one, and the two are different types.**
  Sending a command and a `later` take only an external command, `now` and `attempt` only an internal one,
  so sending an internal command on its own, or putting one off, does not compile.
- **Facts enter only with an external command.** An internal command carries no fact, and a
  command put off carries none either. What a later link must know, the first link checks, or an
  aggregate of its own holds.
- **Between the steps, aggregates are consistent; after the command, the invariants hold.** In the
  shop, an order is paid exactly when its parcel exists: marking the order paid breaks that until
  the parcel is packed.
- **What happened gives the context back.** Each step leaves the context before it with the step's
  one event applied to the aggregate it names by that aggregate's `evolved`, or as it was where
  nothing happened, and nothing else changed; an event of a command that `creates` is applied to
  the aggregate's `initial()`, since its key is free. The block proves it of its `step` with no
  call at all, since every arm is the frame's one step on a table, which stores what its event
  gives, with no proof by hand. The frame lifts
  it: the context after a whole command, with everything its policies issue at once, is the
  context before it with everything that happened replayed (`lemma_carried_is_replayed`), and the
  context a history of external commands reaches from the initial one is the initial one with the
  whole journal of the history replayed (`context::journal`, everything that happened along the
  history; `lemma_reached_is_replayed`). So keeping only what happened would be enough to
  give the context back; a store that keeps only its journal is not built, and nothing ties a
  store's context to its journal.

The author of a domain does not choose a transaction boundary. It follows from `policies`: what is
`now` or `attempt` is in the unit of work, what is `outside` or `later` is not. Putting a command
off names its reason.

A bounded context is never loaded. At run time a unit of work holds in memory only what it wrote,
in `table::Table`s, over what the store shows at the point of the order it was opened on
(`opened_on`), and `view` says which bounded context it shows: an aggregate it did not write is
asked of the store, through the context's port, when something first reads it. It keeps nothing it
read. A rejected `attempt` returns to the writes kept aside before it; what the store showed does
not change while the unit of work is open.

A fact is never taken on trust. `checks` is `truthful` as code, proved so through the port's
questions, and whoever carries a command out runs it inside the unit of work, against what the
store shows: a command whose fact is untrue is turned away and nothing is written. Nor is it
guessed: `read_facts`, of `work::ReadsFacts`, gives a command back with each field `from facts`
read on the context the unit of work was opened on, as the fact says, and every other field as it
came, so the command is true of what it meets. What a store answers to a question is trusted to be
what the question's formula says; the conformance run tests it.

## The store

A store is plain Rust, not proved: only the domain is. A domain reaches a store through the port of
its context alone, named methods that take parameters, which the block writes and the store's
author implements: a read and a write for each table, and a question for each walk of a whole table
a fact makes, each walk of a list that reads a table and each question written by hand. A store
opens a working set over its port, checks the command's permit and facts, carries it out
(`work::carry`, proved: the whole chain, or the rejection) and writes what came of it in one write
of its own. The domain is consistent given that only its chains write the store's tables.
`trustbelt-application` holds a skeleton of it, with the reference store in memory
(`memory::Memory`, over the port that holds the whole context in memory, which the block writes and
proves; it asks the working set `Whole` and `Held`), and the conformance run compares a store with it ([Writing a store](writing-a-store.md),
[conformance.md](conformance.md)). The actor is told a `reply::Reply`, which the domain decides:
`Rejected`, `Done`, or `Waiting` with what `waiting` names. The skeleton gives it as
`store::Decided`, which tells three outcomes apart: rejected and why, nothing happened (the
command's own step decided nothing), or something happened.

## Several bounded contexts

A system larger than one context is one domain crate for each bounded context, in one of two
ways. Contexts that only ask each other share a crate of values and send each other requests:
`example/pair`, ordering and billing ([its README](../example/pair/README.md)). Contexts where a
command of one needs what another holds, in the same unit of work, are tied and joined into one
context: `example/hire`, the tool hire as four contexts, two ties and the whole.

### Contexts that ask each other

| Between two contexts | How |
|---|---|
| what is shared | a crate of shared values: a domain crate of `value_objects!` alone, with the helper formulas and codes of formulas over its values (`pair-values`: a customer, an order's number, a sum of money, and `within_limit`) |
| what one wants of the other | a request of the one (`outside AskCharge(id, customer, amount)`), answered by an external command of the other (billing's `Charge`), sent by an actor that stands for whatever delivers it (billing's `Ordering`); the answer comes back the same way (billing's `TellCharged`, ordering's `RecordCharge`) |
| what each says of the answer | each context says it of its own requests: ordering's request names what comes back to it (`AskCharge(OrderId, CustomerId, Money), answered by RecordCharge;`), and billing's requests, which bring nothing back to billing, say `answered by nothing`; that billing's `Charge` is what carries ordering's `AskCharge` is the delivery's, and no block says it |
| what is refused | a domain crate that depends on another holding an `aggregate!`, a `command!`, a `bounded_context!` or a `scenario!` (the rule `manifest`, at the line of the dependency), but the crate of a tie on the contexts it names and the crate of a `joins` on its contexts and their ties: a context does not read another's aggregates, it sends a request |
| what is not built | a delivery between them ready made: `trustbelt-application` delivers one context's outbox to an `Outside` its author writes, whose `hand` may send the other context the command ([The application layer](application.md)); and, between contexts that are not tied, any proof about the two together: nothing says that what one asks the other answers, or answers once |

A context that depends on a crate of shared values imports its values by name, as any import of
another crate (`trustbelt fmt` leaves it as written), and uses them as its own: in fields, keys and
actors, in example data written with their numbers (`CustomerId(1)`, `Money(2500)`), with their
constants, operations and comparisons (`Money::LIMIT`, `amount <= Money::LIMIT`), and in its
conditions, which may
call the crate's helper formulas (billing's `invariant within_limit(amount)`), imported under
`#[cfg(verus_only)]` where only a formula names one. Every rule reads the values of the crates of
shared values a crate depends on as its own: `literals` and `inside` take their example data,
`hidden` takes a `#[cfg(verus_only)]` import from such a crate, and `taken` refuses at the import a
shared value whose name a block of the file takes or declares again. Each context's document
prints the helper formulas of a shared crate that its blocks call, under their crate's name, and
links that crate's own document; in the crate of shared values every helper is offered to the
contexts that depend on it, so each needs a doc comment whether a block of its own calls it or
not (the rule `named`). Each crate passes every gate on its own: `trustbelt check -p
billing-domain` reads `pair-values` and proves billing alone.

### Contexts tied and joined

A context of 30 to 90 commands is proved in some 20 s to a minute and a half on 12 cores, and one
holds at most 150 ([How large a context can be](#how-large-a-context-can-be)); a domain larger
than that is split into contexts, each a crate proved alone, and joined back into one context that
a store drives as it drives one. The forms are the pages of `trustbelt docs blocks tie`.

| Crate | What it holds |
|---|---|
| each context | its blocks as alone, and `open` last: the tables and questions it lets the contexts tied to it read, the entries they may issue into it at once, each with the condition after `where` that admits it, the scenario their examples start after (`stage`), and what holds there and every entry keeps (`stands`); `open: nothing,` for one that opens nothing; `facts: tied` on a command whose fact a tie states |
| its tie | `tie of Bookings to Members;` and three things it states: `facts`, what each `facts: tied` command says of the contexts after it, a table read by key or a question they open; `policies`, what an event of the left issues `now` into them; `invariants`, each across the left and one context after it, with `refuses`; and `proofs`, lemmas by hand |
| the whole | `Hire joins { Bookings tied by BookingsTie, Courses tied by CoursesTie, Racks untied, Members, }`, the contexts in order, and `theorems`, lemmas by hand about the whole, or `theorems: none` |

**The order is the order of the ties**: a context is tied only to contexts after it, as crates
depend one way, so the last has no tie, and two contexts that each issue into the other are one.
The rule `tied` holds the workspace to it: each row names its context's tie, none is left out, a
context has one tie and stands in one `joins`, and every entry is issued by a tie.

**What is proved, and by whom.** Each context is proved alone, as any. A tie's block proves, with
what Verus finds alone: every command of the left whose chain stays in it, every command and entry
of a context after it, and a crossing whose chain in the left is a line of at most 8 commands;
each keeps the invariants across, each entry is admitted where it is issued, and each fact it
states is the one the left's examples meet after the other context's `stage`. Any other chain that
crosses is a lemma by hand named in `proofs` (`trustbelt docs proofs crossing`). The frame proves,
once, that the whole is sound for every history (`both::Both`, `Link`); a theorem says what the
ties give together, and the document of the joined crate prints it with its statement and each
helper formula it calls.

**What an application and a store see**: one bounded context. Its working set is
`HireWorking<BookingsInMemory, CoursesInMemory, RacksInMemory, MembersInMemory>` in memory, over a
port of each context in the order of `joins`, with one enum for each kind of thing
(`HireExternal`, `HireEvent`, ..); a command that crosses is one unit of work, and a fact a tie
states is read from the other context's store. A context whose fact a tie states is never driven
alone: its working set is not `Whole`, which `carry` and a store ask
([Writing a store](writing-a-store.md)).

## The document generated from the blocks

Each domain crate keeps a document for a reader who has never seen the code: how each aggregate
moves, what happens when someone sends a command, and which invariants hold. It is Markdown with
Mermaid diagrams, laid out the same way in every domain: an index, `DOMAIN.md` (the whole bounded
context, its aggregates, its invariants and how each command is proved to keep them, the helper
formulas the blocks call, as written, and the value objects), and a file for each aggregate in
`DOMAIN/` (`Order` is `DOMAIN/order.md`: its diagram and states, its commands, what never goes
back, what happens when each external command is sent, and its stories). A crate of shared values
has one file, `DOMAIN.md`, of its values and helpers; so has a tie's crate (its facts, what
crosses, its invariants across, its proofs by hand) and a joined crate (its contexts in order, each
with its tie, and its theorems with their `requires` and `ensures`), each with the helper formulas
of its crate, as written.

It is generated from the blocks, read by the parser the macros use, and the helper formulas they
call, and from nothing else; it is never an input to a proof or a rule, and it says nothing of what
Verus proved, since it is published once every gate has passed. So a doc comment is required on
everything it names, a helper among them: a block refuses one left out, and the rule `named` a
helper without one. Never edit it by hand; after a change to a block or a helper it calls, write
it again:

```sh
trustbelt document -p shop-domain            # prints each file under a line that names it, `==> DOMAIN/order.md <==`
trustbelt document -p shop-domain --write    # writes example/shop/domain/DOMAIN.md and DOMAIN/
trustbelt document -p shop-domain --check    # fails when a file is missing, stale or of no aggregate
```

The gate `document` of `trustbelt check` runs the check on every domain crate, after Clippy and
before the tests and Verus.

The gate holds the document current; a test of `trustbelt-dsl` (`src/document/complete.rs`) holds
it complete. It changes each name, number, text and doc comment of every example's blocks, and of
each helper formula they call, one at a time, and asks that the document change or the block be
refused. What the document leaves out on purpose is listed there by place, with its reason: a
trigger, a part's doc comment and where the parts stand, the name the rows of `policies` give a
key.

## What Verus does not check

A proof is only as wide as what Verus is shown. Four things passed `--no-cheating` and proved
nothing, and a rule of the tool now refuses each:

| What | What it allowed | What refuses it now |
|---|---|---|
| an implementation of a frame trait outside `verus!` | Verus accepts it as meeting the trait and never proves it | the rules `unverified` and `blocks` |
| `#[verifier::exec_allows_no_decreases_clause]` | code that never returns, accepted as equal to its model | the rule `escapes` |
| a `#[cfg(...)]` on code | code hidden from Verus and shipped in the plain build | the rule `hidden` |
| a name imported under `#[cfg(verus_only)]` that executable code calls | Verus proves a decision with the function the import names, and the plain build, which has no such import, calls another of that name, from a `*` or a prelude (shown on the shop: an order left open with no attempt left) | the rule `hidden`: such a name stands only where the plain build erases it, in specifications and proofs |

The tool runs these rules on what is written by hand and on what each block becomes, expanded by
its own copy of the macros; it refuses to run on a workspace whose macros are not that copy, byte
for byte (the rule `macros`), so what the rules read of a block is what the compiler builds.
`trustbelt docs rules` lists every rule, and the page of each shows a case it accepts and a case it
rejects.

One thing nothing refuses: a caller in plain Rust. `work::carry` requires a steady context and a
command whose facts are true of it; a store, an application or a test can call it on a context
built by hand, or with facts it did not check, and then it promises nothing. That is the line the
frame draws: the domain is consistent given what is passed in.

## A worked example: a buyer cancels an order

This adds one command with one event to the shop's order, from the first line written to
`trustbelt check` passing. It was run on 23 November in a scratch copy of this repository, and
every message below is copied from that run, shortened only where marked with `...`. Commands
were run as `cargo run -q -p trustbelt -- check -p shop-domain`, written `trustbelt check` here;
the runs of the last step check the three packages the example changes.

The tool's test `the_worked_example_plays_as_written` (`crates/trustbelt/tests/examples.rs`)
plays this section on a copy of the repository, Verus included, so a change of the shop or of a
message changes this section and the test together.

**1. The command.** An open order can be cancelled, by the buyer who placed it and by nobody
else; a paid one cannot. The command names who cancels (`by`), and the decision compares it with
the buyer the order holds: the permit (step 3) holds the actor to `by`, and cannot see the order.

```rust
command! {
    /// The buyer cancels an order not yet paid.
    Cancel { by: BuyerId } changes Order;

    events {
        /// The order is closed unpaid.
        Cancelled: Open => Closed,
    }
    errors {
        /// Only the buyer who placed the order cancels it.
        NotTheBuyer,
        /// A paid order is not cancelled.
        AlreadyPaid,
    }

    decide {
        Open(order) => if command.by != order.buyer { reject NotTheBuyer } else { Cancelled },
        Paid => reject AlreadyPaid,
        Closed => nothing,
    }
}
```

The block has no `examples`. The rules gate refuses it, names the field and shows one:

```text
unparsed: example/shop/domain/src/lib.rs:196: `command!` (line 196): `command!` for `Cancel` has no `examples` here: for each arrow and each error, the aggregate the example is `given` and the command sent `when`, which give it; `let` names a value several rows use. Write it, for example:
    examples { Packed: given NotPacked, when Pack; reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place }; }
Nothing is left out and nothing is by default: every field is written, in this order: `events`, `errors`, `decide`, `examples`
```

**2. The examples**, one for the arrow and one for each error, each `given` the order it starts
from and sending the command `when`; the open order two of them start from is named once, with
`let`:

```rust
    examples {
        let open = Open { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                          lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };

        Cancelled:          given open, when Cancel { by: BuyerId(1) };
        reject NotTheBuyer: given open, when Cancel { by: BuyerId(2) };
        reject AlreadyPaid: given Paid, when Cancel { by: BuyerId(1) };
    }
```

Left out, the error's example is named too: ``the error `AlreadyPaid` has no example: write an
aggregate and a command that give it in `examples`, as in `reject AlreadyPaid: given <state>,
when Cancel { .. };`; an error no input gives is deleted``. The block now expands, and `known`, which
reads every block of the crate together, says that the order does not name it. `reached`, which
says what nothing reaches (here, that nothing sends the command), waits until no block names
another wrongly, since what it would find unreached is most often that mistake seen from
elsewhere:

```text
known: example/shop/domain/src/lib.rs:198: `Cancel` changes `Order`, and `Order` does not name it in `handles` (`aggregate!` at example/shop/domain/src/lib.rs:62): an aggregate names every command that changes it, and its events are theirs; write `handles: PlaceOrder, RecordPayment, Cancel,`
```

**3. The aggregate.** It names the commands that change it, in `handles`:

```rust
    handles: PlaceOrder, RecordPayment, Cancel,
```

`may become` needs no change: it already allows `Open => Paid | Closed`. The event now belongs
to the order, and `known` asks what follows it:

```text
known: example/shop/domain/src/lib.rs:202: the event `Cancelled` of `Cancel` has no row in `policies` of `Shop` (`bounded_context!` at example/shop/domain/src/lib.rs:227): every event of `Order` says what follows it, `nothing` or what it issues; write in the rows of `Order(id) { .. }`: `Cancel::Cancelled => nothing;`, or what it issues, as `Cancel::Cancelled => outside <a request>(..);`
```

**4. The policy.** Under `policies`, in the order's rows: the buyer is told, as when the last
payment fails.

```rust
            Cancel::Cancelled                      => outside TellClosed(id);
```

No block names another wrongly now, so `reached` speaks. Nothing routes the command yet, which
step 5 writes; and the row issues something, so `reached` asks for a scenario that shows it,
which step 6 writes:

```text
reached: example/shop/domain/src/lib.rs:198: no routed command of the bounded context carries `Cancel`, so nothing ever decides it: name it in `commands` of `bounded_context!` (`external Cancel(id) on .., sent by .., facts: .., shown by ..;` or `internal Cancel(id) on ..;`), or delete the command
reached: example/shop/domain/src/lib.rs:276: no scenario shows what the row `Cancel::Cancelled` of `Order` issues (`outside TellClosed(..)`): no `scenario!` of the crate that ends in `then` has `Order(..): Cancel::Cancelled` in its `events`. No invariant sees what a command sends or puts off, so a request or a command dropped from this row would pass every gate. Write a scenario in which that event happens: Verus then proves everything its chain issues, this row's among it, each request it sends in `outside`, each command it puts off in `later`, and what a command it issues at once gives in `events`. For example:
...
```

**5. The external command.** In `bounded_context!`, a row under `commands`, which says everything
the context says of the command. The buyer carries who they are (`Buyer(BuyerId)` in `actors`),
and the permit lets in only the buyer the command names. The command says nothing of other
aggregates (`facts: none`), and its policy issues nothing at once (`outside TellClosed(id)`), so the block writes the proof of its
one step and the row names no lemma. Last, the row names the scenario that shows the command
carried out, which step 6 writes:

```rust
        external Cancel(id) on orders, sent by Buyer(command.by), facts: none,
            shown by an_open_order_is_cancelled;
```

The gate names the scenario still missing:

```text
named: example/shop/domain/src/lib.rs:248: `shown by` names `an_open_order_is_cancelled`, which no `scenario!` of this crate declares; write `scenario! { an_open_order_is_cancelled { given: .., when: <actor> sends <command>(..) { .. }, then: .., events: [..], outside: [..], reply: .. } }` in which a permitted actor sends the command and its whole chain is carried out
```

**6. The scenario**, at the end of the file. It is the example of a command, so it starts
somewhere the shop reaches: where the order is placed (`given: after ..`), not from a context
written out. Its `then` names the one order the command changes, its `events` names the row of
step 4, and `outside` states what that row sends; it writes no `later`, since nothing is put off.

```rust
scenario! {
    /// The buyer cancels the order just placed: it is closed, and the buyer is told.
    an_open_order_is_cancelled {
        given:   after an_order_is_placed_and_its_payment_asked_for,
        when:    Buyer(BuyerId(1)) sends Cancel(OrderId(7)) { by: BuyerId(1) },
        then:    Shop { orders: { OrderId(7) => Order::Closed } },
        events:  [Order(OrderId(7)): Cancel::Cancelled],
        outside: [TellClosed(OrderId(7))],
        reply:   Done,
    }
}
```

Every rule now passes and Clippy builds the crate; the gate `document`, which comes after Clippy
so that it reads blocks the compiler accepts, says that two files of the document are not what
they give, the index and the order's file:

```text
document: example/shop/domain/DOMAIN.md is not what the blocks of `shop-domain` and the helper formulas they call give today (it differs from line 18): write it with `trustbelt document -p shop-domain --write`
document: example/shop/domain/DOMAIN/order.md is not what the blocks of `shop-domain` and the helper formulas they call give today (it differs from line 19): write it with `trustbelt document -p shop-domain --write`
```

**7. The document.** Write it with `trustbelt document -p shop-domain --write`. Its diff is the
change seen as a reader sees it. In the index, the buyer sends `Cancel` to the order too, and
`Cancel` stands in the table of proofs, proved in one step. In `DOMAIN/order.md`, the arrow
`p_Open --> p_Closed : Cancel<br/>Cancelled`, a section for `Cancel` with its tables, a tree "When
the buyer sends Cancel", and the story "An open order is cancelled", which starts where the story
of the order placed ends. Then `trustbelt check -p shop-domain` passes every
gate: `verify: shop-domain: 290 verified, 0 errors`.

**8. The rest of the workspace.** `trustbelt check -p shop-domain -p shop-conformance -p
trustbelt-dsl` builds the shop's conformance crate (`example/shop/conformance`), a plain crate
whose model names every external command. The compiler shows its `match` on `External` that
does not cover `Cancel` (`kind`):

```text
error[E0004]: non-exhaustive patterns: `&shop_domain::External::Cancel(_, _)` not covered
   --> example/shop/conformance/src/lib.rs:169:15
...
help: ensure that all possible cases are being handled by adding a match arm with a wildcard pattern or an explicit pattern as shown
```

Do not follow the help: an arm written for `Cancel`, not a wildcard or `todo!()`, keeps the next
command failing the build here too. Add `Cancel` to the `match`, to `KINDS`, and to the commands
the run draws, one in five, by either buyer and mostly sent by the buyer it names. Its errors need
nothing here: the run counts a rejection once, whatever its reason, and compares the reason with
the reference's. The weight is not free: drawn one in three, `Cancel` leaves
the shop's test `a_dropped_reply_is_caught` failing on a store the run did catch (as "the answers
differ"), since that test accepts one of the ways a dropped write is caught
([BACKLOG.md](../BACKLOG.md)). One more thing is particular to this repository: two tests of
`trustbelt-dsl` (`document/tests.rs`) read the shop and count its scenarios and its processes:

```text
---- document::tests::the_model_holds_the_blocks_as_written stdout ----
...
  left: 8
 right: 7
...
---- document::tests::a_process_is_the_tree_of_decide_and_policies stdout ----
...
  left: 3
 right: 2
```

The counts become 8 and 3. That changes a file of `trustbelt-dsl`, so `cargo run` builds the
tool again, and its copy of the macros is the workspace's: a build of the tool from before the
change refuses the workspace (the rule `macros`). Then `trustbelt check -p shop-domain -p
shop-conformance -p trustbelt-dsl`, the packages the example changes, passes every gate:

```text
verify: shop-domain: 290 verified, 0 errors
verify: 1 of 1 crates proved without error
check: summary
  format   passed
  rules    passed
  clippy   passed
  document passed
  test     passed
  verify   passed
check: all 6 gates passed
```

The whole `trustbelt check` passes as well. Its gate `test` runs
`the_worked_example_plays_as_written` on the finished example too: the test finds the example
played, undoes it, and plays it again.

**What a broken change meets.** Each was run on the finished example, one at a time, with
`trustbelt check -p shop-domain`:

| The change | The message |
|---|---|
| a bare number in `decide`: `Open(order) => if command.by != order.buyer { reject NotTheBuyer } else if order.attempts.count() > 2 { Cancelled } else { nothing },` | ``literals: example/shop/domain/src/lib.rs:212: `2` is a bare number in a block; every number of a domain has a type and a name in `value_objects!`: declare a constant there (`Attempts(u8) { const THREE = 3; }`) and write `Attempts::THREE` here, or an operation of the value (`attempts.more_than_one()`)`` |
| the state `Closed` left out of `decide` | ``known: example/shop/domain/src/lib.rs:212: `decide` of `Cancel` says nothing of `Closed`, a state of `Order`: the decision is written for every state, so write a row for it, `Closed => nothing,` ...``, at `decide`, before the compiler |
| an example that does not walk its arrow: `Cancelled: given open, when Cancel { by: BuyerId(2) };` | the gate `document` first (the document prints the examples); written again, Verus: ``error: the example of `Cancelled` does not walk its arrow`` at ``--> example/shop/domain/src/lib.rs:221:``, that line of `examples`, and says that `decide` does not give `Cancelled` from `Open` to `Closed` for the aggregate and the command the example writes |
| an arrow that breaks an invariant: `Cancelled: Open => Paid,` (paid, with no parcel) | the gate `document` first; written again, Verus: ``error: the invariant `paid_orders_are_packed` is not kept by `Cancel` without a proof`` at ``--> example/shop/domain/src/lib.rs:247:``, the command's name in its row of `commands`, and ``error: `orders` is not what the command leaves in it`` at the scenario's `then:`; `trustbelt verify --explain -p shop-domain` opens the invariant there and marks `after.orders.index(id) is Paid ✘` |
| a command that `changes` a type that is no aggregate: `Cancel { by: BuyerId } changes Payment;` | ``known: example/shop/domain/src/lib.rs:198: `Cancel` changes `Payment`, and no `aggregate!` of this crate is `Payment`: a command changes one aggregate of the crate, one of `Order` and `Parcel`; write it after `changes`, as in `Cancel { .. } changes Order;` `` |
| the scenario's actor written without who they are: `when: Buyer sends Cancel(OrderId(7)) { by: BuyerId(1) },` | ``known: example/shop/domain/src/lib.rs:428: `Buyer` carries who it is (`Buyer(BuyerId)` in `actors`): write which one sends the command, `when: Buyer(BuyerId(1)) sends ..` `` |

## What `trustbelt verify` does, and what it holds

`trustbelt verify`, and the last gate of `trustbelt check`, proves each proved crate with Verus,
`--no-cheating`, in this order:

1. **The rules**, on every crate the run proves, takes from a record, or that a crate named
   depends on, and the rules of the workspace; Verus runs once they hold. A crate whose rules
   were not read is named on one line, `rules: not read, ..`.
2. **The records.** A crate proved with no error has a record under `target/trustbelt/proved/`:
   the sha256 of every file the compiler read for it and for the crates of path or git below it,
   its manifests, `Cargo.lock`, the root manifest, cargo's configuration, the toolchain, the Verus
   that `setup` checked, the tool's release, the flags, the count, and the records of the proved
   crates it depends on. A crate whose record stands is not proved again and is said `N verified,
   0 errors (proved before, nothing changed)`; any other is cleaned and proved with every crate
   above it. A record is never written after a failure or a run cut short. `--again` proves every
   crate from a clean state: a record is trusted as `target/` is, so a gate that must not trust the
   machine runs it.
3. **The jobs and threads.** Crates that do not depend on each other are proved side by side: as
   many jobs as can run at once, up to the cores but one, and the threads shared among them, both
   fewer until the estimate of the largest crates fits in 95% of the memory free (under the limit
   of the group of control, else the machine's). One line says how many and why;
   `TRUSTBELT_VERIFY_THREADS` sets the threads.
4. **Whose result is whose.** Verus prints a crate's result without its name, so the tool stands
   between cargo and the Verus driver (`target/trustbelt/between/`) and reads each result where
   its crate was built; a crate is proved only with its own clean result, no error of the
   compiler, and cargo's report that it built.

One run holds a workspace at a time, by a lock on `target/trustbelt/run.lock`; a second says it
waits. The last line counts the crates the run was asked for, the same on every run, and how many
of them this run proved and how many stand on a record. A `.cargo/config.toml` above the
workspace, which cargo reads for every build and no record holds, is refused with the file and
the two ways out.

## How many lines a person writes

The lines written by hand, not blank, for a typical task, counted with `git diff` against the
shop; both tasks passed every gate. The test of the worked example counts the last two columns of
its row on every run; the second row was counted once, on an earlier shop.

| Task | `value_objects!` | `aggregate!` | `command!` | `bounded_context!` | proof by hand | `scenario!` | domain crate | conformance crate |
|---|---|---|---|---|---|---|---|---|
| a command with one event: the worked example, `Cancel` | 0 | 1 changed | 26 | 3 | 0 | 11 | 41 (40 new, 1 changed) | 12 new, 3 removed or re-laid out |
| an aggregate with one command: `Review`, which a customer rates once (`Rate`) | 2 | 14 | 21 | 10 new, 1 changed | 17 | 12 new, 5 changed | 82 (76 new, 6 changed) | 26 new, 15 removed or re-laid out |

## How large a context can be

**A context holds at most 150 commands**, and `bounded_context!` refuses more at its name: Verus
proves a crate in one process, whose memory grows with each command and with each thread of
Verus. The refusal names the limit, the memory and the cure, contexts tied and joined into one
([Several bounded contexts](#several-bounded-contexts)); the context is written all the same beside
it, and `trustbelt fmt` imports its names, so that the compiler says the refusal and not an error
at every name of the context. The lender has 11 commands.

Measured on 29 November by `crates/trustbelt/tests/scale.rs`, which writes a context of the
lender's shape, ten commands and three tables a group, each aggregate in a file of its own with a
part of the context, two of the three files with a proof by hand (`TRUSTBELT_SCALE=<n> cargo test
-p trustbelt --test scale generate_only -- --ignored` writes it into the copy that
`TRUSTBELT_SCALE_COPY` names), and `trustbelt verify -p scale-domain` run on it, its build
included and the frame on its record, under a cap of 10 GB with no swap (`systemd-run --user
--scope -p MemoryMax=10G -p MemorySwapMax=0`), on 12 arm64 cores; the threads are those `verify`
gives Verus there, and the peak is the scope's `memory.peak`, the tool, Verus and Z3 together:

| Commands | Verus | Threads | `verify` | Peak |
|---|---|---|---|---|
| 30 | 1,317 verified | 11 | 18 s | 2.4 GB |
| 80 | 3,407 verified | 11 | 1 min 10 s | 5.6 GB |
| 120 | 5,079 verified | 11 | 2 min 5 s | 8.4 GB |
| 150 | 6,333 verified | 4 | 4 min 37 s | 8.9 GB |

So a context of 30 to 90 commands is proved in some 20 s to a minute and a half, and the last
tens of commands below the limit cost the most. 200 commands, with the limit lifted in a copy on
27 November, took 17 min 22 s with one thread and 8.7 GB.

**A tied domain** (`generate_tied_only` of the same file: contexts of 30 or 32 commands written
in parts, a hub every context states a fact of through its tie, an entry admitted where the
invariants across say so, each context tied to its neighbour and to the hub, all joined, with a
theorem of the whole), measured the same day under the same cap, 5 jobs of 3 threads, nothing
killed:

| Commands | Contexts | Crates | From no record | From nothing | Memory | One line changed | Nothing changed |
|---|---|---|---|---|---|---|---|
| 289 | 9 and a hub | 22 | 2 min 5 s | 2 min 30 s | 8.2 GB | 49 s | 11 s |
| 1,025 | 32 and a hub | 68 | 8 min 22 s | 8 min 8 s | 8.3 GB | 3 min 2 s | 40 s |

A line changed in one context proves it, its two ties and the whole again; the joined crate is
proved alone at the end, 12 s at 289 commands and 1 min 53 s at 1,025, and the rules take 36 s of
the run at 68 crates, which is most of a run with nothing changed. The memory is the scope's
anonymous memory at its peak: its `memory.peak`, which counts the files cached, stood at 8.7 GB
for 289 commands and at the limit for 1,025.

What grows, and what was done, each measured on 27 November unless it says otherwise:

- **Verus proves a module at a time.** It refuses to prove a part of a crate with
  `--no-cheating` (`--verify-module` among the options it refuses), so the gate proves a context
  in one process. Inside it, each module of Rust (an inline `mod {}` counts) is proved by one
  process of the solver, its functions one after another, the modules in parallel on Verus's
  threads; before each module Verus prunes the crate to what that module's functions reach, at a
  cost that grows faster than what is reached.
- **A proof by hand shared its module with what the blocks beside it prove**, the frame's traits
  and what the compiler derives for the blocks' types, and reached the whole context: each of those
  functions was proved against the whole context. At 150 commands with 2 threads the 30 modules of
  files with a proof by hand took 495 s of Verus's time. Each block now writes what it becomes in a
  module of its own ([Where what a block writes stands](#where-what-a-block-writes-stands)): the
  30 take 83 s, and the blocks' own modules under a second each.
- **The context's own proofs were one module of Verus**, proved one after another in one thread:
  318 s of Verus's time at 150 commands. They now stand in pieces of about ten commands, each a
  share of every kind of function, the lemmas apart from the working set's functions
  (`office_proofs_1`, `office_working_1`, ..): at 150, 220 s in 30 modules, the longest 19 s,
  beside 29 s for the frame's traits of the context in `office_context`. One module for both
  halves of a piece (15 modules, not 30) took more of the solver (284 s, 255) and more memory (8.9
  GB, 8.8, with 4 threads).
- **Each module costs Verus memory and time that grow with the crate.** Verus sets up state for
  every module at the start and keeps it to the end, some 8 MB a module at 150 commands, and takes
  some 0.75 s for each before any query: the 195 modules of the aggregates and commands at 150
  take 146 s of 673 s of Verus's time with 4 threads, and the layout holds 0.3 GB more than before
  with 2 threads. So a block writes one module, and a context a piece for each ten commands;
  `#[verifier::spinoff_prover]`, a module for one function, made Verus fail on the context's
  proofs (`hide(step)` in a function spun off) and doubled the time of the frame's slowest lemma.
- **Each thread of Verus needs memory that grows with the context**, the second most and each
  after it less (28 November, once the tool no longer held 0.8 GB while Verus ran): at 150
  commands 5.4 GB with one thread, 7.9 with two and 8.6 with four; at 80, 3.1 GB with one, 4.3
  with four and 5.3 with 11. `trustbelt verify` estimates what the largest context needs
  (`MEMORY_ONE`, `MEMORY_SECOND`, `MEMORY_MORE`, fitted to these runs and rounded up), reads the memory free to
  it (under the limit of its group of control, else what the machine has available), gives Verus
  the most threads whose estimate fits in 95% of it, and says so in one line;
  `TRUSTBELT_VERIFY_THREADS=<n>` sets another number.
- **The frame's slowest lemma read a case for each of 32 places at each place.**
  `lemma_without_holds_no_more` took 17.5 s and `lemma_without_keeps_all` 4.1 s; each now hides
  `spec_with` and reads what a place adds through the lemma of one more element: 0.3 s and 0.2 s,
  and the frame takes 4 s of Verus's time where it took 24.
- **What the compiler and Verus read before any proof grows with the context** (26 November):
  some 26 MB a command, 3.8 GB at 150; some two thirds of what the blocks write is the scenarios'.
- **An obligation that speaks of every command was one query** (26 November):
  `step_keeps_steady`, `waiting_is_asked_for` and `issued_commands_weigh_less` passed the
  solver's limit at 120 commands. Each obligation over every command is proved a piece at a time,
  the commands of one table, twelve at most, in a lemma of their own.
- **A proof by hand that reads every arm of `step` grows with the context** (26 November): the
  scale test's proofs of a command whose event issues another at once took 0.19 s at 20 commands
  and 1.6 s at 100 (4.2 s at worst). Hidden, as [Writing a proof](proofs.md) says to write first,
  it reads the arms of its own chain: 0.07 s at 20 commands, 0.22 s at 120 and at 140.

**By tables.** Measured earlier on 26 November, before the changes above, by the test
`measure_tables` of the same file, which writes
a context of so many tables, each holding an aggregate of its own with commands of its own, and
runs `trustbelt check` on it (`TRUSTBELT_TABLES=17,30,50,100 TRUSTBELT_SHAPE=listed cargo test -p
trustbelt --test scale measure_tables -- --ignored --nocapture`), on the same machine shared with
other work, so that the times are rough. `plain` is an aggregate of two states and one command;
`listed` one of three states and two commands, in a table that lists its keys (`listed in`):

| Tables | Shape | Commands | Before: Verus | Before: `verify`, peak memory | After: Verus | After: `verify`, peak memory |
|---|---|---|---|---|---|---|
| 17 | plain | 17 | 956 verified | 38 s, 1.4 GB | 973 verified | 1 min 7 s, 1.4 GB |
| 17 | listed | 34 | 1,466 verified | 1 min 4 s, 2.3 GB | 1,483 verified | 37 s, 2.3 GB |
| 30 | plain | 30 | Verus stops on a stack overflow | — | 1,688 verified | 1 min 56 s, 2.3 GB |
| 30 | listed | 60 | Verus stops on a stack overflow | — | 2,588 verified | 1 min 56 s, 4.2 GB |
| 50 | plain | 50 | not measured | — | 2,788 verified | 6 min 55 s, 3.7 GB |
| 50 | listed | 100 | not measured | — | 4,288 verified | 6 min 45 s, 8.4 GB |
| 100 | plain | 100 | not measured | — | 5,538 verified | 9 min 20 s, 9.4 GB |
| 100 | listed | 200 | not measured | — | more than 16 GB, stopped | — |

- **What failed before was `written`, the function of `Over` that gives the port what a unit of
  work wrote.** It held a loop over the writes of each table, one after the other in one function,
  each with an invariant over the whole context: a function whose proof grew with the square of the
  tables. Verus stopped on its stack at 30 tables; in an earlier measurement, of a context of a
  line of sixteen commands each on a table of its own, the solver met its limit there at 17. Each table's loop is now a
  function of its own (`write_order`), whose `ensures` names its table, and `written` calls them
  in turn: no proof reads the writes of two tables.
- **The cost follows the commands, not the tables.** The verified count grows by some 55 a
  table of the plain shape and 85 of the listed one. After the changes above, 100 tables of the
  plain shape (100 commands, `TRUSTBELT_TABLES=100 TRUSTBELT_SHAPE=plain` with `generate_only`)
  verify in 8 min 38 s, 6,139 verified, with a peak of 6.7 GB and 4 threads, where they took 9.4
  GB.

## Not built yet

[BACKLOG.md](../BACKLOG.md) holds everything that is open, grouped by how likely an author is to meet
it.
