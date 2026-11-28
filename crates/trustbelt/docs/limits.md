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

## requests: A context that asks nothing outside: `requests: none` does not verify.

- **The business needs**: a context that asks nothing outside.
- **The limit**: `requests: none` does not verify.
- **Write instead**: one request that no row sends.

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
- **The limit**: at most 150 commands, refused at the context's name past that: 150 need some
  6.2 GB and 9 minutes with one thread of Verus, 8.8 GB and 6 minutes with two. `trustbelt verify`
  gives Verus the threads that fit in the memory there is, and says how many.
- **Write instead**: two contexts that share a crate of values.
