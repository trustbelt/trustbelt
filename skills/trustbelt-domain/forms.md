<!-- What `trustbelt explain <block>` prints of each block; never edited by hand: `trustbelt skill --write` writes it again. -->

# `value_objects!`

Every number and every text of a domain has a type, with a name and a meaning: a number, a choice, a record, a text or a list. Outside it no bare number or text is written (the rule `literals`), and no value is taken apart with `.0` (the rule `inside`); a field, a key or a parameter is never a bare `bool`, integer or text. Example data (`examples`, the value a state `refuses`, the context an invariant of the context `refuses`, `scenario!`) writes a value with its number, `ItemId(1)`.

## The block, whole

As `trustbelt new desk` writes it:

```rust
value_objects! {
    /// The number of an item.
    ItemId(u64);

    /// How many of an item.
    Quantity(u16) {
        const NONE = 0;
        fn at_least_one(self) -> bool { self >= 1 }
    }
}
```

## Other forms

- A number: one machine integer (`u8` to `u128`, `i8` to `i128`, `usize`, `isize`), with a name that says what it counts.

  ```rust
  /// The number of an order.
  OrderId(u64);
  ```

- A number with constants and operations. Inside an operation `self`, each parameter that is a number of the block, of this type or another, and each constant of this type, by its name alone, are the number they hold, and a literal equal to a constant is refused, so that a changed constant changes the operation with it; an operation is written once and becomes a formula, counting in mathematical integers, and code, counting in the type's integer, proved equal, so its code must not overflow. It gives `bool` for a condition, a value, or `nat` (or `int`) for a measure, which is a formula only (what `steps left` reads). Two values of one number are compared as `==` compares them, `<`, `<=`, `>` and `>=`, in every formula and decision, with no operation: an operation compares with a number of its own, as `at_least_one` does.

  ```rust
  /// How many attempts to pay are left.
  Attempts(u8) {
      const THREE = 3;
      const ONE = 1;
      const NONE = 0;
      fn at_least_one(self) -> bool { self >= ONE }
      fn count(self) -> nat { self }
      fn one_fewer(self) -> Attempts { if self > NONE { self - ONE } else { self } }
  }
  ```

- A choice among names: an enum whose cases carry nothing. Where a `bool` would say yes or no, a choice says what each case means.

  ```rust
  /// What the payment provider answered.
  Payment { Succeeded, Failed }
  ```

- An operation whose parameter is another number of the block, and that reads a constant of its type by its name: a day and a number of days give a day, at most the last. From `example/lender/domain/src/value_objects.rs`:

  ```rust
  const LAST = 4294967295;
  /// The day `wait` days after this one. A wait past the last countable day ends on it, so
  /// a due day is never earlier than the day it was set.
  fn later_by(self, wait: Days) -> Day { if wait <= LAST - self { self + wait } else { LAST } }
  ```

- An operation whose code Verus does not see stays inside its integer alone (a product, a quotient): `proved by` and a lemma written by hand after what it gives, with no comma before it. The code calls the lemma first, with `self` and each parameter as the operation reads them, a number as the `int` it holds (`proof fn lemma_a_rate_times_a_length_stays_within(rate: int, length: int)`); it ensures what Verus needs, and the block still asserts at the operator that the result stays inside. Without `proved by` the operation is written as before; a measure, a formula only, takes none. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// The price of `length` metres at this rate a metre, or the limit where it would pass it.
  fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {
      if length >= 1 && self <= LIMIT / length { self * length } else { LIMIT }
  }
  ```

- A choice whose cases carry values, each field a value of the block.

  ```rust
  /// What the credit bureau answered.
  Bureau {
      /// The applicant's score.
      Scored { score: Score },
      /// The bureau knows nothing of the applicant, which is common for a first loan.
      NoRecord,
  }
  ```

- A record: values held together under one name, each field a value of the block.

  ```rust
  /// One line of an order: an item, and how many of it.
  Line { item: ItemId, quantity: Quantity }
  ```

- A text: stored, copied and compared for equality, never looked into (no length, no characters), at most 255 bytes. In example data it is written with its content, `Address("12 Mill Lane")`.

  ```rust
  /// Where the parcel goes. Stored and compared, never looked into.
  Address(Text);
  ```

- A list of a value of the block, with the most it holds (1 to 32), in the order its elements were added. Its operations are the frame's: `EMPTY`, `with`, `count` (a measure), `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `first`, `without` and `replacing`; a condition, a sum or a replacement is a closure that names the type it binds, `lines.all(|line: Line| line.quantity.at_least_one())`. A list has no places to name: `first` reads the first element that satisfies a condition, or what its second argument gives where none does, `without` takes elements off by a condition, and `replacing` puts what a second closure gives in the place of each element that satisfies one. The application makes a list with `Lines::new(&[..])`, `None` for more than its bound. More than 32 elements are a table of aggregates, keyed by the owner and a number. In example data it is written with its elements, `Lines([Line { item: ItemId(3), quantity: Quantity(2) }])`.

  ```rust
  /// The lines of an order.
  Lines(List<Line>, at most 10);
  ```

An aggregate holds these values in its states: `trustbelt explain aggregate`.

# `aggregate!`

An aggregate is a container of its states: each says what it holds and the invariant that holds there, and a state with an invariant gives a value of it that the invariant refuses. Its events are those of the commands that change it (`handles`).

## The block, whole

As `trustbelt new desk` writes it:

```rust
aggregate! {
    /// An item: placed once, with how many of it.
    Item {
        /// Not placed yet: the item before its first event.
        NotPlaced,
        /// Placed, with at least one of it. Nothing more happens to it.
        Placed { quantity: Quantity }
            invariant quantity.at_least_one()
            refuses { quantity: Quantity::NONE },
    }
    handles: Place,
    initial: NotPlaced,
    terminal: Placed,
    steps left {
        NotPlaced => 1,
    }
    may become {
        NotPlaced => itself | Placed,
    }
}
```

## Its fields, in this order

- **The head**: its name and its states, each with a doc comment and what it holds; a state with an invariant writes after it `refuses` and the fields of a value of that state the invariant refuses, a state without one writes neither. An aggregate of one state writes `of one state` after its name, and what it holds.

  ```rust
  /// An item: placed once, with how many of it.
  Item {
      /// Not placed yet: the item before its first event.
      NotPlaced,
      /// Placed, with at least one of it. Nothing more happens to it.
      Placed { quantity: Quantity }
          invariant quantity.at_least_one()
          refuses { quantity: Quantity::NONE },
  }
  ```

- **`handles`**: the commands that change the aggregate, after its states; its events are theirs.

  ```rust
  handles: Place,
  ```

- **`initial`**: the state a new aggregate starts in, with what it holds.

  ```rust
  initial: NotPlaced,
  ```

- **`terminal`**: the terminal states of the aggregate, a process: where it ends, each staying as it is; `none` when it is not a process.

  ```rust
  terminal: Placed,
  ```

- **`steps left`**: the most events still to come in each state that is not terminal, above 0 (the block writes 0 for a terminal state); written only for a process, not after `terminal: none`.

  ```rust
  steps left {
      NotPlaced => 1,
  }
  ```

- **`may become`**: what no event changes: each state that is not terminal, with each state it may ever become (`itself` for staying) and what it keeps on the way; a terminal state may become only itself, as it is, and the block writes that row.

  ```rust
  may become {
      NotPlaced => itself | Placed,
  }
  ```

Nothing is by default: a field left out is refused with its name, what it decides and an example, a field whose words above name `none` writes `<field>: none,` where it holds nothing, and one whose words say it is written only in some case is written in that case alone. What follows from another line is not written, and is refused with what to do where it is.

## Other forms

- An aggregate that is no process, which never ends: no terminal state, and so no `steps left`. From `example/grammar/domain/src/lib.rs`:

  ```rust
  terminal: none,
  may become {
  ```

- The end of a process said once, in `terminal`: `steps left` and `may become` name only the states that are not terminal. The block writes 0 steps left for a terminal state, and lets it become only itself, with every field kept; a row that names one is refused. Staying is `itself` on the right, in a row of one state too. A state nothing is read from is written by its name alone, `Open`, also where it holds something. From `example/shop/domain/src/lib.rs`:

  ```rust
  terminal: Paid | Closed,
  steps left {
      NotPlaced => 5,
      Open(order) => order.attempts.count() + 1,
  }
  may become {
      NotPlaced => itself | Open | Paid | Closed,
      Open(before) => itself(after): after.attempts <= before.attempts,
      Open => Paid | Closed,
  }
  ```

- A row of several states, joined by `|`: it holds for each of them, and `itself` on its right is each state of its left and no other of them, so a joined member stays joined and never becomes rewarded by this row. What a way keeps: after `:`, a condition over the state it comes from and the state it becomes, each bound to a name; `itself(after)` binds each state of the left for what it keeps. A row binds one name in each of its states, or none, and reads only fields each of them holds. From `example/grammar/domain/src/lib.rs`:

  ```rust
  may become {
      NotJoined => itself | Joined | Rewarded,
      Joined(before) => Rewarded(after): after.card == before.card,
      Joined(before) | Rewarded(before) => itself(after): after.card == before.card,
  }
  ```

- An argument written by hand for a proof the block writes, where Verus does not find it alone (a product of two numbers, a helper that calls itself): `, proved by` and a lemma after a command of `handles` (each of its events goes along a way of `may become`) or after a row of `steps left` (each event from its states lowers them). The block calls the lemma with the aggregate before the event and after it, `proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)`, which ensures what Verus needs, and then asserts the obligation as without it; the statement stays the block's. A row of `steps left` calls it for the event of every command from its states, so it states what it gives as implications and requires nothing. Without `proved by`, nothing is called. From `example/grammar/domain/src/lib.rs`:

  ```rust
  handles: Rent, Narrow, proved by lemma_a_narrower_bay_covers_less, Vacate,
  initial: NotRented,
  terminal: Vacated,
  steps left {
      NotRented => Metres::LONGEST.area(Metres::LONGEST) + 2, proved by lemma_a_rented_bay_fits_the_yard,
      Rented(bay) => bay.width.area(bay.depth) + 1, proved by lemma_a_narrower_bay_covers_less,
  }
  ```

- An aggregate of one state, which has nothing to tell apart: the state is written with the aggregate's name, after `of one state`. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// A till: what it has taken. Staff open it, and every collection settles into it later.
  Till of one state { takings: Money }
      invariant takings <= Money::LIMIT
      refuses { takings: Money(2000000) },
  handles: Open, Settle,
  initial: Till { takings: Money::ZERO },
  terminal: none,
  may become {
      Till(before) => itself(after): before.takings <= after.takings,
  }
  ```

Each command it handles is a `command!`: `trustbelt explain command`.

# `command!`

A command is a request to do something, and it can be rejected. Its block says what can come of it: each event with its arrow, from the state it starts at to the state it leads to, each error, the decision, and an example of each event and each error. Who may send it is the bounded context's to say.

## The block, whole

As `trustbelt new desk` writes it:

```rust
command! {
    /// Place an item, with how many of it.
    Place { quantity: Quantity } creates Item;

    events {
        /// The item is placed.
        Placed { quantity: Quantity }: NotPlaced => Placed { quantity },
    }
    errors {
        /// An item is placed with at least one of it.
        NoQuantity,
    }

    decide {
        NotPlaced =>
            if command.quantity.at_least_one() { Placed { quantity: command.quantity } }
            else { reject NoQuantity },
    }

    examples {
        Placed:            given NotPlaced, when Place { quantity: Quantity(1) };
        reject NoQuantity: given NotPlaced, when Place { quantity: Quantity::NONE };
    }
}
```

## Its fields, in this order

- **The head**: its name, the fields it carries in braces (each a value of `value_objects!`; nothing for a command that carries none), and `creates` or `changes` and the aggregate, which names it in `handles`.

  ```rust
  /// Place an item, with how many of it.
  Place { quantity: Quantity } creates Item;
  ```

- **`events`**: what the command can do: each event with its arrow, from the state it starts at to the state it leads to.

  ```rust
  events {
      /// The item is placed.
      Placed { quantity: Quantity }: NotPlaced => Placed { quantity },
  }
  ```

- **`errors`**: the reasons to reject the command, or `none` when its decision never rejects it.

  ```rust
  errors {
      /// An item is placed with at least one of it.
      NoQuantity,
  }
  ```

- **`decide`**: the decision in each state of the aggregate, or in its initial state alone for a command that `creates` it, and in every state but the initial one for a command that `changes` it where nothing leads back there: an event, `nothing` or `reject`.

  ```rust
  decide {
      NotPlaced =>
          if command.quantity.at_least_one() { Placed { quantity: command.quantity } }
          else { reject NoQuantity },
  }
  ```

- **`examples`**: for each arrow and each error, the aggregate the example is `given` and the command sent `when`, which give it; `let` names a value several rows use.

  ```rust
  examples {
      Placed:            given NotPlaced, when Place { quantity: Quantity(1) };
      reject NoQuantity: given NotPlaced, when Place { quantity: Quantity::NONE };
  }
  ```

Nothing is by default: a field left out is refused with its name, what it decides and an example, a field whose words above name `none` writes `<field>: none,` where it holds nothing, and one whose words say it is written only in some case is written in that case alone. What follows from another line is not written, and is refused with what to do where it is.

## Other forms

- A command that carries nothing, written by its name alone, and that creates its aggregate: the frame decides it only where no aggregate stands under its key, so `decide` has the one row of the initial state, its arrows start there and its examples are given it; the block writes what the frame never asks. From `example/shop/domain/src/lib.rs`:

  ```rust
  /// Pack the parcel of a paid order.
  Pack creates Parcel;

  events {
      /// The parcel is packed.
      Packed: NotPacked => Packed,
  }
  errors: none,

  decide {
      NotPacked => Packed,
  }

  examples {
      Packed: given NotPacked, when Pack;
  }
  ```

- A field `from facts`: a claim about the context, not the sender's data, which the application reads from the context. The row of the command in `bounded_context!` holds it true: its fact reads it and says what it equals, in an equality whose other side reads the context (`facts: (command.card_use == CardUse::Taken) == members.any(..)`), `facts: none` is refused, a fact on a command without such a field is refused, and the command is `external` and issued by no row of `policies`, since facts enter only with a command an actor or the outside sends. The document says of the field that it comes from facts. From `example/grammar/domain/src/lib.rs`:

  ```rust
  Join { card: Card, card_use: CardUse from facts } creates Member;
  ```

- A command its decision never rejects. From `example/shop/domain/src/lib.rs`:

  ```rust
  errors: none,
  ```

- Values named once at the top of `examples`, `let <name> = <value>;`, each used by two rows or more: a row writes the name for the value, or `{ <the fields that make this case>, ..<name> }` for a value that differs from it in those fields. The block puts the values in place before it reads anything, and the document prints each example written out. From `example/shop/domain/src/lib.rs`:

  ```rust
  examples {
      let open = Open { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                        lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };

      Paid:                   given open, when RecordPayment { payment: Payment::Succeeded };
      FailedWithAttemptsLeft: given open, when RecordPayment { payment: Payment::Failed };
      ClosedOnLastAttempt:    given Open { attempts: Attempts::ONE, ..open }, when RecordPayment { payment: Payment::Failed };
  }
  ```

- A tree of conditions in `decide`, each branch an event, `reject` with an error, or `nothing`, which means nothing happens (how a late or repeated answer is ignored); a row of several states for what they share. A command that changes its aggregate has no row of the initial state where no arrow leads back to it: the frame rejects the command where nothing stands under its key, and the block writes that arm, which is never read. From `example/shop/domain/src/lib.rs`:

  ```rust
  decide {
      Open(order) =>
          if command.payment == Payment::Succeeded {
              Paid {
                  address: order.address,
                  items: order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| total.plus(line.quantity)),
              }
          }
          else if order.attempts.more_than_one() { FailedWithAttemptsLeft }
          else { ClosedOnLastAttempt },
      Paid | Closed => nothing,
  }
  ```

- A `match` in `decide` on a choice the command carries: an arm for each case, written with its path, and a case that carries values binds them as a pattern does (`Bureau::Scored { score }`). A value bound under the name of the field of the event it is given to is bound under another name, `Scored { score: found }` and then `score: found`: Clippy refuses `score: score`, and the block a field written alone. From `example/lender/domain/src/application/record_score.rs`:

  ```rust
  Scoring => match command.answer {
      Bureau::Scored { score } =>
          if score >= command.offer_from { OfferedForGoodScore { due: command.today.later_by(command.wait) } }
          else if score >= command.refer_from { ReferredForMiddlingScore { due: command.today.later_by(command.wait) } }
          else { DeclinedForPoorScore },
      Bureau::NoRecord => ReferredForNoRecord { due: command.today.later_by(command.wait) },
  },
  ```

- A list taken from by a condition, in an arrow, so that the event carries what changed and not the whole list: a list has no places to name, so `without` gives it without every element its closure holds of, the others in their order, and `replacing` with each such element replaced by what a second closure gives of it, the others as they were (`rack.tools.replacing(|held: Tool| held.id == tool, |held: Tool| Tool { id: held.id, rate })`). Each closure names the type it binds, and its parameter is its own: the arrow reads the event's fields and the state it starts from. The frame proves each operation's code equal to its formula, and that the list holds no more than it did and that what every element satisfied, every element of the list without some still satisfies, so an invariant over every element holds across it. From `example/grammar/domain/src/lib.rs`:

  ```rust
  events {
      /// The tool is off the rack, and the other tools stay in the order they were: the event
      /// carries the tool taken off, and the arrow takes it off by a condition.
      Withdrawn { tool: ToolId }: Rack(rack) => Rack { tools: rack.tools.without(|held: Tool| held.id == tool) },
  }
  ```

- One element of a list, read by a condition: `first` gives the first element that satisfies it, or its second argument where none does, which the decision writes, as nothing is given by default. The frame proves that the element found satisfies the condition where some element does, and satisfies what `all` says of the list. From `example/grammar/domain/src/lib.rs`:

  ```rust
  decide {
      Rack(rack) =>
          if command.rate > Money::LIMIT { reject TooDear }
          else if rack.tools.first(|held: Tool| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate == command.rate { nothing }
          else { Repriced { tool: command.tool, rate: command.rate } },
  }
  ```

- An argument written by hand for the proof that what an arrow builds keeps the invariant of its state, where Verus does not find it alone (a product of two numbers, a helper that calls itself): `, proved by` and a lemma after the arrow. The block calls the lemma with the aggregate before the event and after it, `proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)`, where the decision gave the event, and then asserts the invariant as without it; the lemma may require what the decision makes true there. A line from several states calls it for each arrow. Where an arrow can break the invariant, no lemma helps: fix the arrow or `decide`. From `example/grammar/domain/src/lib.rs`:

  ```rust
  Narrowed { width: Metres }: Rented(bay) => Rented { width: bay.width.shorter_of(width), depth: bay.depth }, proved by lemma_a_narrower_bay_covers_less,
  ```

- An event from several states: one arrow from each, and an example for each, which starts from that state. From `example/grammar/domain/src/lib.rs`:

  ```rust
  events {
      /// The due day passed with nothing done.
      Expired: Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) => Expired { member: booking.member },
  }
  ```

- The example of an arrow from one of several states: the state after `given` says which arrow it walks. From `example/grammar/domain/src/lib.rs`:

  ```rust
  Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;
  ```

- An event that carries data: its fields on its line; the decision gives each a value, and its arrow reads them and the state it starts from. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// The price is quoted; the arrow reads it from the event and the rest from the state.
  Quoted { price: Money }: Requested(booking) => Quoted { member: booking.member, price, due: booking.due },
  ```

- An error that carries data: its fields on its line, a value for each where the decision rejects, and its example states the exact error it expects. From `example/lender/domain/src/loan/repay.rs`:

  ```rust
  /// An overpayment would have to be refunded, which this example does not model. `owed` is
  /// what is owed, the most the borrower may repay.
  MoreThanOwed { owed: Paise },
  ```

- Where the decision rejects with an error that carries data. From `example/lender/domain/src/loan/repay.rs`:

  ```rust
  else if command.amount > loan.outstanding { reject MoreThanOwed { owed: loan.outstanding } }
  ```

- The example of an error that carries data. From `example/lender/domain/src/loan/repay.rs`:

  ```rust
  reject MoreThanOwed { owed: Paise(5000000) }: given outstanding, when Repay { amount: Paise(6000000), ..repay };
  ```

The bounded context routes it and says who sends it: `trustbelt explain bounded_context`.

# `bounded_context!`

The bounded context holds every aggregate in a table, says who may send each command, the policy of each event, what each state waits for, and the invariants across the aggregates. A command and everything its policies issue at once (`now`, `attempt`) is one unit of work.

## The block, whole

As `trustbelt new desk` writes it:

```rust
bounded_context! {
    /// The desk: every item, by its number.
    Desk {
        items: Item by ItemId,
    }

    actors {
        /// Whoever places an item.
        Customer,
    }

    commands {
        external Place(id) creates items, sent by Customer, facts: none, shown by an_item_is_placed;
    }

    requests {
        /// Say that the item is placed.
        TellPlaced(ItemId), answered by nothing;
    }

    waiting: none,

    policies {
        Item(id) {
            Place::Placed => outside TellPlaced(id);
        }
    }

    invariants: none,
}
```

## Its fields, in this order

- **The head**: its name and its tables: each a name, the aggregate it holds and the type of its key, a value of `value_objects!`.

  ```rust
  /// The desk: every item, by its number.
  Desk {
      items: Item by ItemId,
  }
  ```

- **`actors`**: who can act in the context: each a name, or a name with the one value of `value_objects!` that says who it is.

  ```rust
  actors {
      /// Whoever places an item.
      Customer,
  }
  ```

- **`commands`**: each command in one row: `external` (it starts a chain) or `internal` (only a reaction issues it), its key by name, the table it changes (`on`) or creates an aggregate in (`creates`); an external command then says who sends it, its fact (`facts:`, a condition or `none`), the lemma that proves it where the proof is written by hand, and the scenario that shows it; or `none`.

  ```rust
  commands {
      external Place(id) creates items, sent by Customer, facts: none, shown by an_item_is_placed;
  }
  ```

- **`requests`**: what the context asks of the outside, each with the external commands that may answer it after `answered by`, or `nothing`; or `none`.

  ```rust
  requests {
      /// Say that the item is placed.
      TellPlaced(ItemId), answered by nothing;
  }
  ```

- **`waiting`**: what each state waits for: for each aggregate with its key, a row for every state but its initial and terminal ones, with what an actor is told while an aggregate stands in it and the requests that bring the answer, or `nothing` where it waits for nothing; `none` only where no aggregate has such a state.

  ```rust
  waiting: none,
  ```

- **`policies`**: the policy of each event of each aggregate: `now`, `attempt`, `outside`, `later` with its reason, or `nothing`; or `none`.

  ```rust
  policies {
      Item(id) {
          Place::Placed => outside TellPlaced(id);
      }
  }
  ```

- **`invariants`**: the invariants that hold across the aggregates after every command, each named and with a context it refuses after `refuses`, or `none`.

  ```rust
  invariants: none,
  ```

Nothing is by default: a field left out is refused with its name, what it decides and an example, a field whose words above name `none` writes `<field>: none,` where it holds nothing, and one whose words say it is written only in some case is written in that case alone. What follows from another line is not written, and is refused with what to do where it is. A context written in parts writes `parts:` after its tables, and in this block and its parts each of these fields only where it holds something (`trustbelt explain part`).

## Other forms

- A table that lists its keys in the order their aggregates were created, and an aggregate alone, which is there from the start and named by no key. The frame keeps the list holding every key of its table, each once, between every two steps (`listed_once`, in `steady`), so a proof and an invariant may use it, and a context written out writes the list beside its table (`opened: [..]`). From `example/lender/domain/src/context.rs`:

  ```rust
  loans:        Loan by LoanId, listed in opened,
  book:         Book,
  ```

- A context written in parts, in other files of the crate: each part by its path, read after this block in this order (`trustbelt explain part`). From `example/lender/domain/src/context.rs`:

  ```rust
  parts:
      crate::person::people,
      crate::application::context::applications,
      crate::loan::context::loans,
      crate::ledger::book,
  ```

- An actor that carries who it is, the one value of `value_objects!` that names them, beside an actor that carries nothing. From `example/shop/domain/src/lib.rs`:

  ```rust
  actors {
      /// A signed-in buyer, who places an order.
      Buyer(BuyerId),
      /// Records the answer to each attempt to pay.
      PaymentProvider,
  }
  ```

- One row for each command holds everything the context says of it: its key by name, whose type its table says (`orders: Order by OrderId`), and the table it creates an aggregate in or changes one of; for an external command then, in this order, who may send it, what it says of other aggregates (`facts:`, a condition, or `none` where it says nothing of them), the lemma written by hand that proves it keeps the invariants where the block does not (`proved by`), and the scenario in which a permitted actor sends it and its chain is carried out (`shown by`). The block proves the one step of every external command without `proved by`. Who may send it: `sent by Buyer(command.buyer)` lets in only the buyer who carries the value written, an expression over the command and its key; `sent by PaymentProvider` the actor of that name, which carries nothing; `A(..) | B` either; `sent by anyone` every actor, those declared later too. A context of one actor names it. A row has a doc comment only where it states a fact, and it says what the fact is: the command's own sentence is the doc comment of its `command!`. From `example/shop/domain/src/lib.rs`:

  ```rust
  external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,
      shown by an_order_is_placed_and_its_payment_asked_for;
  external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
      proved by lemma_recording_a_payment_keeps_the_invariants,
      shown by a_paid_order_is_packed_in_the_same_unit_of_work;
  ```

- An internal command: only a policy issues it, at once (`now`) or as an attempt; it names no actor, carries no fact, is proved with the command that leads to it and starts no scenario, so its row ends after its table. `on` changes an aggregate that exists, `creates` makes one under a free key. From `example/shop/domain/src/lib.rs`:

  ```rust
  internal Pack(id) creates parcels;
  ```

- A command to an aggregate alone, which names no key. From `example/lender/domain/src/ledger.rs`:

  ```rust
  external Adjust on book, sent by Accountant(command.by), facts: none,
      shown by an_accountant_enters_capital_paid_in;
  ```

- A fact: what an external command says of other aggregates, a condition over the command, its key and the tables, which the unit of work checks before any decision, with a doc comment on the row that says what it is. It reads one aggregate by its key (`members.get(..)`), every aggregate (`members.any(..)`), or one aggregate by its key for each element of a list the command carries (`command.members.all(..)`), and an aggregate alone by its name (`book`); where none of these says it, it asks a question written by hand (`spec_joined(members, command)`); a `match` names every state. A command that says nothing of other aggregates writes `facts: none`, and its row has no doc comment. `facts` is always written, because nothing else decides it. A field of the command that the fact holds true is declared `from facts` in `command!`: then the fact reads it, and `facts: none` is refused. A fact a command should carry and does not, where no field says so, is found by Verus only where an invariant of the context states the rule, as one the command does not keep, so a rule over a table is stated as an invariant as well. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// Whether the member asking joined, as the command says: the fact reads one member by
  /// their key.
  external Ask(id) creates bookings, sent by Customer(command.member),
      facts: (command.membership == Membership::Member) == match members.get(command.member) {
          Some(Joined) | Some(Rewarded) => true,
          Some(NotJoined) | None => false,
      },
      shown by a_member_asks_and_a_review_is_awaited;
  ```

- A fact that reads an aggregate alone, under no key: by its name, as an invariant reads it. From `example/lender/domain/src/loan/context.rs`:

  ```rust
  /// Whether the book has room for the repayment's entry, as the command says: the fact
  /// reads the book, on the two sides the entry posts to.
  external Repay(id) on loans, sent by Borrower(command.by),
      facts: (command.room == BookRoom::HasRoom)
          == (book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount)),
      proved by lemma_repaying_keeps_the_invariants,
      shown by a_repayment_posts_to_the_book_in_the_same_command;
  ```

- A fact that reads a table by key for each element of a list the command carries: the frame's `all` or `any` of a field of the command, `command.members.all(|member: MemberId| ..)`, its element's type written, whose closure reads a table by key alone, no walk of a whole table and no other list that reads one. The store answers it as a question of the context's port, as a walk of a whole table, and may read every element's aggregate in one query (`accredit_all_members(command)`). A command whose event issues a command for each element (`each`) carries this fact so that none of those commands is rejected. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// Whether each member of the group joined, as the command says: the fact reads each by
  /// their key.
  external Accredit on course, sent by Staff,
      facts: (command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {
          Some(Joined) | Some(Rewarded) => true,
          Some(NotJoined) | None => false,
      }),
      proved by lemma_accrediting_keeps_the_invariants,
      shown by a_group_trained_elsewhere_is_accredited;
  ```

- A fact that asks the store a question written by hand, where no other form says what the fact needs: a call of a helper formula, `spec_joined(members, command)`, given each table it reads, each aggregate alone, `command` and the key, each by its name. Beside it in `verus!` the author writes the formula, a `spec fn` with a doc comment over each table as a `Map` (the document prints it), and its code over each table held in memory, `fn joined(members: &Table<MemberId, Member>, command: Enrol) -> (out: bool) ensures out == spec_joined(members@, command)`. The block makes it a question of the context's port whose `ensures` is the formula over what the store shows, which the port that holds the context in memory answers with the code, proved; a store answers it with the query of its choice. From `example/grammar/domain/src/lib.rs`:

  ```rust
  /// Whether the member put on the course joined, as the command says: the fact asks the
  /// store a question written by hand, the helper `spec_joined` and its code `joined`.
  external Enrol on course, sent by Staff,
      facts: (command.standing == Membership::Member) == spec_joined(members, command),
      shown by a_member_is_put_on_the_course;
  ```

- A fact determines each field `from facts`: on every way through it, under `&&`, in each arm of a `match` and each branch of an `if`, it says once what each field equals, and the working set reads it so before the command is sent (`work::ReadsFacts`, which the block writes for each command that states a fact, through the questions `checks` asks). `command.f == <value>` reads the value; `(command.f == Case) == <condition>` reads `Case` where the condition holds and the other variant where it does not, on a choice of two variants that carry nothing alone. Where what a field equals depends on a state, the `match` stands on the side of the value, with a value in every arm. `true` as an arm, an arm that says nothing of a field another says, and `(command.f == Case) == ..` on a choice of three variants determine nothing, and a field said twice may be said two values: each is refused. From `example/lender/domain/src/application/context.rs`:

  ```rust
  external AcceptOffer(id) on applications, sent by Borrower(command.by),
      facts: ((command.open_loans == OpenLoans::HasOne) == match applications.get(id) {
          Some(AwaitingKyc(application)) | Some(Scoring(application)) | Some(AwaitingDecision(application))
          | Some(Offered(application)) | Some(Accepted(application)) | Some(Declined(application))
          | Some(Expired(application)) =>
              loans.any(|loan| match loan {
                  Outstanding(open) => open.borrower == application.applicant,
                  NotOpened | Closed => false,
              }),
          // Nobody applied: there is no applicant to ask about, and the command is rejected.
          Some(NotApplied) | None => false,
      })
          && ((command.room == BookRoom::HasRoom) == match applications.get(id) {
              Some(Offered(application)) =>
                  book.receivable.debit.can_add(application.terms.principal)
                      && book.cash.credit.can_add(application.terms.principal),
              Some(NotApplied) | Some(AwaitingKyc) | Some(Scoring) | Some(AwaitingDecision)
              | Some(Accepted) | Some(Declined) | Some(Expired) | None => true,
          }),
      proved by lemma_accepting_an_offer_keeps_the_invariants,
      shown by accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work;
  ```

- What the context asks of the outside: each request with a doc comment and the types it carries, then `answered by` and the external commands that may answer it, joined by `|`, or `nothing` where nothing comes back. It is a decision, so it is always written. An answer comes back as a command under the place of its request (`answer` of `trustbelt-application` refuses a command the request does not name there, `NotAnAnswer`, through `Working::answering`); the tie is by the kind of command, not by its key. A name there is an external command of the context, each once, and a row of `waiting` is asked only by a request something answers. From `example/shop/domain/src/lib.rs`:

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

- What a state waits for, in the shape of `policies`: a group for each aggregate a table holds by key, with its key, and in it a row for every state but the initial and the terminal ones, the state on the left, then what an actor is told while the aggregate stands in it, each value it carries over the key and the state with its type, and the requests that bring the answer, or `nothing` where the state waits for nothing (the actor is told `Done`, and no request is owed); states that wait for nothing share a row, joined by `|`. A timer is a request to the clock. The initial state and the terminal ones have no row, since nothing is awaited before an aggregate stands or after it ends; `waiting: none` is written only where no aggregate has another state. The policy of every event that leaves an aggregate in a state that waits must send the row's requests, but one the aggregate already waited for before the step, with the same arguments, where the command of the step does not answer it. From `example/shop/domain/src/lib.rs`:

  ```rust
  waiting {
      Order(id) {
          /// An open order waits for a payment, which the provider was asked for.
          Open => Payment(id: OrderId), asked by AskPayment(id);
      }
      Parcel(id) {
          // A packed parcel is shipped from outside, and nothing comes back.
          Packed => nothing;
      }
  }
  ```

- A row of `waiting` that binds the state, so that what the actor is told and the requests read what it holds, and that is asked by two requests, joined by `,`: the party waited for, and the clock, to wake the aggregate on its due day. From `example/lender/domain/src/application/context.rs`:

  ```rust
  /// The application waits for the KYC provider until this day.
  AwaitingKyc(application) => AwaitingKyc(id: ApplicationId, application.due: Day),
      asked by AskKyc(id), WakeOn(id, application.due);
  ```

- A row of `policies` that issues several things: `now` an internal command in the same unit of work, `attempt` one whose rejection is expected and leaves no trace, `later` an external command put off to a unit of work of its own, `because HotAggregate` or `because UnboundedFanOut`, and `outside` a request. A row names the fields of its event it reads, and the event alone where it reads none; a command that carries nothing is written by its name and key. From `example/grammar/domain/src/lib.rs`:

  ```rust
  Collect::Collected { member, price } =>
      now Take(id) { amount: price },
      attempt Reward(member),
      later Settle(TillId::COUNTER) { amount: price } because HotAggregate,
      outside HandOver(id);
  ```

- A row of `policies` that issues one thing for each element of a list its event carries, in the list's order, beside fixed things: `each`, the field of the event that holds the list, and a closure that names the type of each element, as a list's `all` does, and gives what is issued for an element with its word, `now`, `attempt`, `outside` or `later`, read from the element; never an `each`. A row joins any number of fixed things and of `each`, in any order. The commands may go to a different aggregate each, or to one twice, a command issued for each element may lead on at once, and an empty list issues nothing; a request sent for each element does not count as what a state that waits is asked by. The reaction is the stretches joined in order, and the chain the links of each stretch in turn (`lemma_carried_joined`): a stretch for each element is the fold of whole chains over the elements (`lemma_linked_each`), which a proof by hand takes apart one element at a time (`lemma_linked_each_keeps`). From `example/grammar/domain/src/lib.rs`:

  ```rust
  Hold::Given { attendees } =>
      each attendees, |attendee: MemberId| now Certify(attendee),
      outside PrintCertificates(attendees);
  ```

- An invariant across the aggregates, named, with after `refuses` a context it refuses, in braces as a state's refused value is: the tables it holds something in, and `rest: empty` for the others. A `forall` names its trigger at its binder, `#![trigger ..]`, which the document leaves out. From `example/shop/domain/src/lib.rs`:

  ```rust
  invariants {
      /// The shop packs what is paid for and nothing else. Between the steps of a command this is
      /// broken; after the command it holds again.
      paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]
          (parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid))
          && (parcels.has(id) ==> parcels.at(id) is Packed)
          refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },
  }
  ```

- An invariant that reads what a state holds, through a helper formula (`spec fn`) written by hand in `verus!` beside the block and given the tables it reads. There a table is a `Map` (`contains_key`, `[key]`), and every state is written with its aggregate's path, `match booking { Booking::NotRequested => true, Booking::Requested(b) => is_member(members, b.member), .. }`: a helper is Verus, where a bare `Requested` would be a name that catches every case. In a `match` the invariant itself writes over what a table holds (`match bookings.at(id) { .. }`), a state is written as in a fact, bare, and the block writes the path. From `example/grammar/domain/src/lib.rs`:

  ```rust
  bookings_belong_to_members_and_are_paid: forall |id: BookingId| #![trigger bookings.has(id)]
      bookings.has(id) ==> belongs_and_is_paid(members, payments, id, bookings.at(id))
  ```

- A command proved by a lemma written by hand, which the block's proof of its one step cannot be: one whose events issue a command at once (`now` or `attempt`), or whose step needs an argument Verus does not find. The lemma is named after `proved by`, before `shown by`. From `example/grammar/domain/src/lib.rs`:

  ```rust
  external Collect(id) on bookings, sent by Staff, facts: none,
      proved by lemma_collecting_keeps_the_invariants,
      shown by a_collection_is_paid_rewarded_and_settled_later;
  ```

Each external command names its scenario after `shown by`: `trustbelt explain scenario`. A large context is written in parts: `trustbelt explain part`.

# A part of `bounded_context!`

A part of a bounded context: the same block, `bounded_context!`, written in another file of the crate beside its aggregates, and gathered into the block that declares the context, which names it in `parts`. The tables, `parts` and `actors` stand in the declaring block alone. A part writes only the fields it holds something in, each as in the declaring block, and never `<field>: none`; a name a part uses is imported where the declaring block stands, and a proof by hand a part names stands in the part's file.

## The block, whole

This part, of the lender (`example/lender/domain/src/ledger.rs`):

```rust
bounded_context! {
    /// What the lender does with the book: the policies of a loan's events post to it, and an
    /// accountant enters a movement of the owners' money by hand.
    part book of Lender;

    commands {
        internal Post on book;
        external Adjust on book, sent by Accountant(command.by), facts: none,
            shown by an_accountant_enters_capital_paid_in;
    }

    policies {
        Book {
            Post::Posted             => nothing;
            Adjust::CapitalPaidIn    => nothing;
            Adjust::CapitalWithdrawn => nothing;
        }
    }
}
```

## Its fields, in this order, each where it holds something

- **The head**: its name and the context it is a part of.

  ```rust
  /// What the lender does with the book: the policies of a loan's events post to it, and an
  /// accountant enters a movement of the owners' money by hand.
  part book of Lender;
  ```

- **`commands`**: each command in one row: `external` (it starts a chain) or `internal` (only a reaction issues it), its key by name, the table it changes (`on`) or creates an aggregate in (`creates`); an external command then says who sends it, its fact (`facts:`, a condition or `none`), the lemma that proves it where the proof is written by hand, and the scenario that shows it; or `none`.

  ```rust
  commands {
      internal Post on book;
      external Adjust on book, sent by Accountant(command.by), facts: none,
          shown by an_accountant_enters_capital_paid_in;
  }
  ```

- **`requests`**: what the context asks of the outside, each with the external commands that may answer it after `answered by`, or `nothing`; or `none`.

- **`waiting`**: what each state waits for: for each aggregate with its key, a row for every state but its initial and terminal ones, with what an actor is told while an aggregate stands in it and the requests that bring the answer, or `nothing` where it waits for nothing; `none` only where no aggregate has such a state.

- **`policies`**: the policy of each event of each aggregate: `now`, `attempt`, `outside`, `later` with its reason, or `nothing`; or `none`.

  ```rust
  policies {
      Book {
          Post::Posted             => nothing;
          Adjust::CapitalPaidIn    => nothing;
          Adjust::CapitalWithdrawn => nothing;
      }
  }
  ```

- **`invariants`**: the invariants that hold across the aggregates after every command, each named and with a context it refuses after `refuses`, or `none`.

A part writes only the fields it holds something in, in this order, and never `<field>: none`: where no block of the context holds anything in a field, the block that declares it writes `<field>: none,` once.

## Other forms

- Where the block that declares the context names the part: by the path of its module from the crate's root and its name. That block, too, writes only the fields it holds something in; of `commands`, `requests`, `waiting`, `policies` and `invariants`, one that no block of the context holds anything in is written `<field>: none` once, there. From `example/lender/domain/src/context.rs`:

  ```rust
  parts:
      crate::person::people,
      crate::application::context::applications,
      crate::loan::context::loans,
      crate::ledger::book,
  ```

The fields are written as in the declaring block: `trustbelt explain bounded_context`.

# `scenario!`

A scenario is one command carried out in a stated bounded context, and all that comes of it, proved on concrete values. A domain crate holds no test: what a test would show is a scenario. Each external command names one after `shown by` in its row of `commands`, in which a permitted actor sends it and its chain is carried out, and each row of `policies` that issues something has its event in the `events` of one.

## The block, whole

As `trustbelt new desk` writes it:

```rust
scenario! {
    /// A customer places an item: it is placed, and the customer is told.
    an_item_is_placed {
        given:   initial,
        when:    Customer sends Place(ItemId(1)) { quantity: Quantity(1) },
        then:    Desk { items: { ItemId(1) => Item::Placed { quantity: Quantity(1) } } },
        events:  [Item(ItemId(1)): Place::Placed { quantity: Quantity(1) }],
        outside: [TellPlaced(ItemId(1))],
        reply:   Done,
    }
}
```

## Its fields, in this order

- **The head**: its doc comment and its name, a function's name in small words.

  ```rust
  /// A customer places an item: it is placed, and the customer is told.
  an_item_is_placed {
  ```

- **`given`**: the context the command meets: `initial`, the context before anything happened; `after <scenario>`, the context that scenario ends in; or `supposing <context>`, a context written out that no command need reach, ending in `rest: empty` or `rest: after <scenario>`.

  ```rust
  given:   initial,
  ```

- **`when`**: who sends which command: an actor, with the value it carries where it carries who it is (`Buyer(BuyerId(1))`).

  ```rust
  when:    Customer sends Place(ItemId(1)) { quantity: Quantity(1) },
  ```

- **`then`**: what the command and everything that follows it at once changed: in each table it names, each aggregate changed or created, under its key, an aggregate that stays in its state with the fields that changed and `..before`; every other is as it was in `given`. `nothing` where nothing changed.

  ```rust
  then:    Desk { items: { ItemId(1) => Item::Placed { quantity: Quantity(1) } } },
  ```

- **`events`**: everything that happened, in order: each aggregate with its key, and the event; `[]` where nothing happened.

  ```rust
  events:  [Item(ItemId(1)): Place::Placed { quantity: Quantity(1) }],
  ```

- **`outside`**: the requests the policies sent out (`outside`), in order; `[]` where nobody is asked or told.

  ```rust
  outside: [TellPlaced(ItemId(1))],
  ```

- **`later`**: the commands the policies put off, in order, each with its reason; written only where the chain puts a command off.

- **`reply`**: what the actor is told: `Done`, or what it still waits for.

  ```rust
  reply:   Done,
  ```

- **`proved by`**: the lemma written by hand that proves the ending, written only where no walk of the block takes the chain: it ensures `carried(<scenario>::given(), Routed::External(<scenario>::command())) == Ok(<scenario>::ended())`, and the block asserts each part of the ending from it, at the part's line.

Nothing is by default: a field left out is refused with its name, what it decides and an example, a field whose words above name `none` writes `<field>: none,` where it holds nothing, and one whose words say it is written only in some case is written in that case alone. What follows from another line is not written, and is refused with what to do where it is.

## Other forms

- A scenario that starts where another ends, in its `then`: a history of commands from `initial`. `then` says what changed: in each table it names, the aggregates the command and its chain changed or created; everything else is as it was in `given`. An aggregate that stays in its state writes the fields that changed and `..before` for the rest; one that moves to another state is written whole; a list of keys that changed is written whole. `then: nothing,` where nothing changed. The block proves that each row, and each field beside `..before`, differs from what `given` held. From `example/shop/domain/src/lib.rs`:

  ```rust
  given:   after an_order_is_placed_and_its_payment_asked_for,
  when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },
  then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },
  ```

- `let` at the top of a scenario names a value two places of it or more write; a field written alone, `{ address }`, takes the value of that name. A name used once or never is refused, and a short key such as `OrderId(7)` is better written out. A scenario does not see another scenario's names. From `example/shop/domain/src/lib.rs`:

  ```rust
  let address = Address("12 Mill Lane");
  let lines   = Lines([Line { item: ItemId(3), quantity: Quantity(2) }]);
  given:   initial,
  when:    Buyer(BuyerId(1)) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines },
  ```

- What the actor is told while the aggregate waits (`waiting`). `events`, `outside` and `reply` are written in every scenario carried out, `[]` where a list is empty; an ending states values and calls no operation, so that it checks the operations of the domain rather than computing them again. From `example/shop/domain/src/lib.rs`:

  ```rust
  reply:   Waiting(Payment(OrderId(7))),
  ```

- A command put off, with its reason. `later` is written only where the chain puts a command off. A list too long for a line is written one entry a line. From `example/grammar/domain/src/lib.rs`:

  ```rust
  events:  [
      Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) },
      Payment(BookingId(1)): Take::Taken { amount: Money(5) },
      Member(MemberId(1)): Reward::Rewarded,
  ],
  outside: [HandOver(BookingId(1))],
  later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
  ```

- A context no command need reach, written out and said to be supposed: the rows it supposes, and last `rest: after <scenario>`, the context that scenario ends in with these rows put in, or `rest: empty`, every other table empty. Only a scenario no `shown by` names may suppose its context. `rejected: ChainRejected` ends one whose command is carried out and a command its chain issues at once is rejected, which rejects the whole command: never in a context a command reaches, which is sound. From `example/shop/domain/src/lib.rs`:

  ```rust
  given:    supposing Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed_and_its_payment_asked_for },
  when:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
  rejected: ChainRejected,
  ```

- A command rejected by its own decision, with the error and what it carries: the chain gives the command's case of the context's `Rejection`, `Rejection::Repay(RepayError::MoreThanOwed { owed: Paise(3000000) })`, which the block proves. From `example/lender/domain/src/scenarios.rs`:

  ```rust
  rejected: Repay::MoreThanOwed { owed: Paise(3000000) },
  ```

- A command the frame refuses before any decision, since no aggregate stands under its key: `Rejection::NotFound`. Where its own decision rejects it, the scenario names the error, and the block proves that it does not. From `example/grammar/domain/src/lib.rs`:

  ```rust
  when:     Staff sends Review(BookingId(9)) { verdict: Verdict::Quote, price: Money(5) },
  rejected: NotFound,
  ```

- A command that creates, refused before any decision since an aggregate stands already under its key: `Rejection::AlreadyExists`. From `example/grammar/domain/src/lib.rs`:

  ```rust
  when:     Staff sends Join(MemberId(1)) { card: Card(30), card_use: CardUse::Free },
  rejected: AlreadyExists,
  ```

- A command whose facts are not true of `given`: the unit of work turns it away before any step. From `example/lender/domain/src/scenarios.rs`:

  ```rust
  when:  Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {
      by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,
  },
  untrue,
  ```

- An actor who may not send the command is turned away, whatever the context: no `given`. From `example/shop/domain/src/lib.rs`:

  ```rust
  /// Only the payment provider records a payment; a buyer who sends one is turned away.
  an_actor_without_the_permit_is_turned_away {
      when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
      unauthorized,
  }
  ```

- A command to an aggregate alone, sent with no key. From `example/lender/domain/src/scenarios.rs`:

  ```rust
  when:    Accountant(StaffId(3)) sends Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) },
  ```

A scenario ends in `then` and the fields after it, in `rejected: ..`, in `untrue` or in `unauthorized`, as the forms above show.
