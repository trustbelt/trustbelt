<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs limits`. -->

# limits: What a domain cannot hold in this release, its numbers, and what to write instead.

Each limit is a limit of the release, refused where it is written or met as its page says. Write
what the page says instead, tell your person which limit the business met, and go on.

## map: A map or a set: no block has one.

- **The business needs**: a map, a set.
- **The limit**: no block has one.
- **Write instead**: a table of the context (`orders: Order by OrderId`); a list of records read
  with `first`; a list of the block, and `has` before `with`.

## long: A long list or a long text: a list holds at most 32 elements, a text 255 bytes.

- **The business needs**: a long list or text.
- **The limit**: a list holds at most 32 elements; a text at most 255 bytes, compared and stored,
  never read into.
- **Write instead**: a table of aggregates keyed by the owner and a number (`instalments:
  Instalment by InstalmentKey`); a key of the long text, which lives outside the domain.

## place: One element of a list by its place: a list has no places.

- **The business needs**: one element of a list, by its place.
- **The limit**: a list has no places.
- **Write instead**: by a condition: `first` reads one, `without` takes one off, `replacing` puts
  another in its place; or the element as an aggregate of its own, read by key.

## order: A list kept in order, or without repeats: no operation says it.

- **The business needs**: a list kept in order, or without repeats.
- **The limit**: no operation says it.
- **Write instead**: `has` before `with` for no repeats; for an order, a table keyed by the owner
  and a number.

## clock: The time, a clock: none in a domain.

- **The business needs**: the time, a clock.
- **The limit**: none in a domain.
- **Write instead**: a value the command carries (`Day(u32);`).

## fit: A fact that the elements of a list fit one aggregate together.

- **The business needs**: a fact that the elements of a list fit one aggregate together (two lines
  to one account).
- **The limit**: a fact over each element speaks of the context before the command, each element
  alone.
- **Write instead**: a question written by hand that adds the elements up (`trustbelt docs blocks
  bounded_context fact-question`), and a proof by hand that carries the sum.

## each: An `each` inside an `each` in a row of `policies`: refused at the inner `each`.

- **The business needs**: an `each` inside an `each` in a row of `policies`.
- **The limit**: refused at the inner `each`.
- **Write instead**: the event carries the inner elements in a list of their own.

## chain: A scenario of a long chain: walked as far as 20 events in a line, 7 depth first.

- **The business needs**: a scenario of a long chain.
- **The limit**: a line is walked as far as 20 events, a chain of another shape depth first as far
  as 7; a `rejected:` scenario only a level in.
- **Write instead**: the command at once first in its row, which makes a line; fewer elements in
  the scenario's data; or the ending proved by hand, `proved by lemma_..,` (`trustbelt docs proofs
  scenario`).

## parts: A context in very many parts: at most 120 parts.

- **The business needs**: a context written in very many parts.
- **The limit**: `parts` names at most 120, refused at the first past the limit: rustc gathers
  each part one expansion inside the one before it, and stops 128 deep.
- **Write instead**: fewer parts: a part holds the rows of as many commands and aggregates as you
  put in it, so join the parts of the aggregates of one file or module into one.

## size: A very large context: at most 150 commands.

- **The business needs**: a very large context.
- **The limit**: at most 150 commands, refused at the context's name past that. Verus holds a
  context in one process, whose memory grows with each command and each thread: 150 commands need
  some 5.4 GB and 9 minutes with one thread, or 8.9 GB and 4 min 37 s with the four `trustbelt
  verify` gives them under 10 GB;
  a context of 30 to 90 commands is proved in some 20 s to a minute and a half on 12 cores.
- **Write instead**: several contexts, each a crate, tied and joined into one (`trustbelt docs
  blocks several`); or, where they only ask each other, contexts that share a crate of values.

## tie: What a tie and a `joins` hold: each limit, told at your line, and what to write instead.

| The business needs | The limit | Write instead |
|---|---|---|
| more than 60 contexts as one | a `joins` joins at most 60 | merge two small contexts into one |
| a `joins` of joins | not built | one `joins` of every context |
| two contexts that each issue into the other | ties run one way: a context is tied only to contexts after it | one context; or one way at once and the other by a request |
| an entry whose chain issues into a third context | an entry's chain stays in its context | issue the further command from the context that issues the entry too |
| `attempt`, `later` or `each` into another context | a tie issues `now`, one command for each entry it names | an entry that carries the list, fanned out with `each` in its own context; an event for the case where nothing changes |
| a fact that walks a whole table of another context | a tie reads another context's tables by key | a question that context opens, written by hand (`trustbelt docs blocks tie fact-read`) |
| an invariant across three contexts | an invariant across reads the left and one context after it | one invariant for each pair, or the contexts merged |
| an invariant that an entry keeps only with the left beside it | every entry of the other context keeps it alone | the rule stated so each entry keeps it (a member rewarded stays rewarded), in the context that owns the table |
| a crossing chain of another shape | the block walks a line of at most 8 commands | the crossing by hand (`trustbelt docs proofs crossing`) |

Each is refused at the word it is about, with what to write; the last two are told by Verus, at
the invariant or the row (`trustbelt docs failures tie`).

The sizes, measured on 12 cores under 10 GB with no swap: a tied domain of 289 commands, nine
contexts and a hub, is proved from nothing in some 2 min 30 s; one of 1,025, thirty-two contexts
and a hub, in some 8 min, 8.3 GB at most. A line changed in one context proves it, its two ties
and the whole again: 49 s at 289 commands, 3 min at 1,025, most of it the joined crate.
