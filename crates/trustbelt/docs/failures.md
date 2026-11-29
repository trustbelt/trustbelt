<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs failures`.
A test reads each message quoted after **Verus says**, piece by piece between `` and `` and cut
at each `…` (`tests/documents.rs`). -->

# failures: Where Verus refuses a domain: each obligation, what it means, and what to do.

`trustbelt verify` (and the last gate of `trustbelt check`) proves each domain crate. When a
proof fails, Verus prints `error:` and a message, and `-->` the line it points at. Most failures
an author meets point at a line of a block, with a message the block wrote in its own words; the
rest are Verus's own words, at a line of a proof written by hand or, for a few obligations of the
frame, in the frame. Each obligation that can fail in a domain crate has a page below, under its
block: what you wrote that it comes from, where Verus points, what it says (from a run on a copy
of the shop, the tool hire or the lender; `…` marks a cut), what that means for the business, and
what to do. An invariant a command does not keep is `trustbelt docs failures bounded_context
not-kept`; what an arrow builds that breaks the invariant of its state, `trustbelt docs failures
command arrow`.

From the tool hire, `Accepted => 0,` in `steps left` where `Accepted` is not `terminal`:

```text
error: the steps left in `Accepted` here can be 0, and `Accepted` is not `terminal`: a process is in a terminal state exactly where no step is left, so a state it goes on from has more than 0, for every value that keeps the state's invariant; write a number above 0 for `Accepted` here, or name it in `terminal`
  --> example/grammar/domain/src/booking.rs:56:9
   |
56 |         Accepted => 0,
   |         ^^^^^^^^ assertion failed
```

## reading: Reading a failure: one can hide the next, and `--explain` opens a condition.

- Verus takes an assertion that failed as true after it, so in one lemma a failure can hide the
  next: a table of `then:` that is false hides the part `then:`, and an aggregate of the context
  an invariant `refuses` that breaks its state hides whether the context breaks the invariant.
  Fix the first and verify again. One mistake can also be met twice: a way of `may become` from a
  state to itself that does not hold fails at its row and again at each command whose events
  leave that state as it was.
- `trustbelt verify --explain` opens a failed condition into its parts and marks the part that
  broke. Verus does not open a condition that carries a message, so under `--explain` the blocks
  write their conditions without one (the tool sets `TRUSTBELT_EXPLAIN` for that build): read the
  meaning in a run without `--explain`, and the parts in one with it.

## aggregate: Where Verus refuses an `aggregate!`: a state's invariant, `initial`, `may become`, `steps left`.

The frame's `Aggregate`, `Process` and `Step` (`src/aggregate.rs` and `src/process.rs` of the
crate `trustbelt-domain`).

`aggregate!` writes the rest of these traits from your text alone (`evolve` equals `evolved`, a
value is consistent exactly where it keeps each invariant, `new` is `initial`): no text of an
author reaches them, and a failure there is a fault of the block, to report (`trustbelt docs
failures fault`).

### refuses: The value `refuses` writes keeps the invariant it should break.

- **You wrote**: a state's `invariant` and its `refuses`.
- **Verus points at**: the word `refuses`.
- **Verus says**: `` the value `refuses` writes for `Open` keeps the invariant of `Open`: write a
  value of `Open` that the invariant refuses; an invariant no value breaks says nothing, and is
  deleted with its `refuses` ``
- **It means**: the value you say the invariant refuses is one it accepts: the invariant says less
  than you meant, or the value is not the one it is about.
- **Do**: write a value of the state that the invariant refuses; if none exists, delete the
  invariant and its `refuses`.

### initial: The value `initial` writes breaks the invariant of its state.

- **You wrote**: `initial`.
- **Verus points at**: the state `initial` names.
- **Verus says**: `` the value `initial` writes breaks the invariant of `Till`: the aggregate
  before its first event is a value of its state like any other, and keeps that state's invariant;
  write a value of `Till` that keeps it ``
- **It means**: the aggregate starts in a value its own rules refuse (a till that holds more than
  the limit before it took anything).
- **Do**: write an initial value that keeps the invariant of its state.

### transitive: `may become` is not transitive from a state.

- **You wrote**: `may become`.
- **Verus points at**: the first row of the state.
- **Verus says**: `` `may become` is not transitive from `Open` `` … `` a way from `Open` followed
  by a way on from the state it leads to must itself be a way from `Open` ``
- **It means**: two moves allowed one after the other end where one move may not go, so the rule of
  `may become` can be stepped around.
- **Do**: name that state in a row of the first state, with a condition that holds of the two ways
  together; where a way on is not named at all, the message names it (`` `Open` leads to `Paid`,
  and `Paid` on to `Closed`, which no row of `Open` names ``), and where neither way has a
  condition the block refuses it before Verus, at the same row, in the same words.

### stay: `may become` does not let a state stay as it is.

- **You wrote**: `may become`.
- **Verus points at**: the way from the state to itself, or its first row where none is.
- **Verus says**: `` `may become` does not let `Open` stay as it is: a command that decides nothing
  leaves the aggregate as it was, so every state may become itself; write the way from `Open` to
  itself with a condition that holds of a value and the same value ``
- **It means**: a command that changes nothing would break `may become`: the condition of the way
  from the state to itself is false of a value and itself (`fewer than` where `at most` is meant).
- **Do**: write the condition so that it holds of a value and the same value, or `Open => itself`.

### handles: An event of a command takes the aggregate along no way of `may become`.

- **You wrote**: `may become`, and the arrows of a command it `handles`.
- **Verus points at**: the command in `handles`.
- **Verus says**: `` an event of `PlaceOrder` takes `Order` along no way of `may become`: each
  arrow of the events of `PlaceOrder`, from every value of the state it starts from and not only
  from one that keeps the state's invariant, is a way of `may become` whose condition holds, and an
  event leaves a state it has no arrow from as it was ``
- **It means**: an event of the command moves the aggregate where `may become` says it may not go:
  an arrow to a state no way leads to, a condition the arrow does not meet for some value of its
  state, or (as with `PlaceOrder` above) a state the event leaves as it was that may not stay as it
  is.
- **Do**: widen the condition of the way, add the way, or write the arrow so that it meets it;
  where `trustbelt docs failures aggregate stay` says a state may not stay as it is, fix
  that row first. `check` and `verify`
  refuse an arrow to a state no way names at the arrow (the rule `known`), before Verus. Where
  every arrow meets the way and Verus does not see it (a product of two numbers: the message ends
  `` Verus needs an argument it does not find alone ``), write a lemma by hand and name it after
  the command: `handles: Rent, Narrow, proved by lemma_a_narrower_bay_covers_less, Vacate,`
  (`trustbelt docs proofs argument`).

### terminal: The steps left in a state that is not terminal can be 0.

- **You wrote**: `steps left` and `terminal`.
- **Verus points at**: the state's row of `steps left`.
- **Verus says**: `` the steps left in `Accepted` here can be 0, and `Accepted` is not `terminal`:
  a process is in a terminal state exactly where no step is left, so a state it goes on from has
  more than 0, for every value that keeps the state's invariant; write a number above 0 for
  `Accepted` here, or name it in `terminal` ``
- **It means**: the steps left, the most events still to come, say the process ended where
  `terminal` says it goes on.
- **Do**: give every state that is not terminal a number above 0; the block writes 0 for a terminal
  state, and refuses a row of `steps left` that names one.

### lower: An event of a command does not lower `steps left`.

- **You wrote**: `steps left`, and the arrows of a command it `handles`.
- **Verus points at**: the row of `steps left` of the state the arrow starts from, not the arrow;
  an arrow out of a terminal state the rule `known` names at the arrow, before Verus.
- **Verus says**: `` an event of `PlaceOrder` from `NotPlaced` does not lower `steps left` `` … ``
  each event leaves `Order` with fewer steps left, so that the process ends ``
- **It means**: an event of the command can leave the aggregate as far from its end as before, so
  the process could go on for ever.
- **Do**: lower the steps left of the state the event leads to, or raise those of the state it
  starts from at this row; the arrow that does not lower them is one of the command's from this
  state. Where every event lowers them and Verus does not see it (steps left that are a product),
  write a lemma by hand and name it after the row: `Rented(bay) => bay.width.area(bay.depth) + 1,
  proved by lemma_a_narrower_bay_covers_less,`.

## command: Where Verus refuses a `command!`: what an arrow builds, and the examples.

The frame's `Decider` (`src/decider.rs` of the crate `trustbelt-domain`).

`command!` also asserts at each arrow that its event leads where the arrow says. It writes the
event from the arrow, so that fails only by a fault of the block, and its message says to report
it (`trustbelt docs failures fault`). The rest of `Decider` (`decide` equals `decided`, `occurred`
equals `aggregate_event`, and `errors: none` rejects nothing) is written from your text alone, and
no text of an author reaches it.

### arrow: What an arrow builds breaks the invariant of the state it leads to.

- **You wrote**: an arrow in `events`.
- **Verus points at**: the state the arrow leads to.
- **Verus says**: `` the arrow of `Placed` from `NotPlaced` builds a value of `Open` that breaks
  the invariant of `Open` `` … `` write the arrow so that what it builds keeps that invariant, or
  ``
- **It means**: some command `decide` lets through gives this event, and what the event builds
  breaks the rules of its state (an order with no lines, a quantity of none).
- **Do**: write the arrow so that what it builds keeps the invariant, or reject in `decide` the
  commands that would break it. Where every command `decide` lets through keeps it and Verus does
  not see it (`` Where every command `decide` lets through keeps it, Verus needs an argument it
  does not find alone ``: an invariant with a product of two numbers), write a lemma by hand and
  name it after the arrow, `, proved by lemma_a_narrower_bay_covers_less,` (`trustbelt docs proofs
  argument`).

### example-start: The example of an arrow starts from a value that breaks its state's invariant.

- **You wrote**: an example of an arrow, in `examples`.
- **Verus points at**: the example.
- **Verus says**: `` the example of `Paid` starts from a value of `Open` that breaks the invariant
  of `Open`: write an aggregate that keeps it ``
- **It means**: the example starts from an aggregate that cannot exist.
- **Do**: write an aggregate that keeps the invariant of its state.

### walk: The example of an arrow does not walk its arrow.

- **You wrote**: an example of an arrow.
- **Verus points at**: the example.
- **Verus says**: `` the example of `Paid` does not walk its arrow: `decide`, given the aggregate
  and the command the example writes, does not give `Paid` from `Open` to `Paid` ``
- **It means**: the case you give as the arrow's example is decided otherwise, so either the
  example or `decide` is wrong; an arrow that no input walks does not verify.
- **Do**: write an example that walks the arrow, or change `decide`.

### error-start: The example of an error starts from a value that breaks its state's invariant.

- **You wrote**: an example of an error.
- **Verus points at**: the example.
- **Verus says**: `` the example of `reject NotAccepted` starts from a value of `Quoted` that
  breaks the invariant of `Quoted` ``
- **It means**: the example starts from an aggregate that cannot exist.
- **Do**: write an aggregate that keeps the invariant of its state.

### not-rejected: The example of an error is not rejected with that error.

- **You wrote**: an example of an error.
- **Verus points at**: the example.
- **Verus says**: `` the example of `reject NothingOrdered` is not rejected with `NothingOrdered`:
  `decide`, `` … `` writes, decides otherwise ``
- **It means**: `decide` does not refuse the case you give, or refuses it for another reason; an
  error no input gives does not verify, and is deleted.
- **Do**: write an example `decide` rejects with that error (and what it carries), or change
  `decide`.

## bounded_context: Where Verus refuses a `bounded_context!`: its invariants, its policies, the proof of a command.

The frame's `BoundedContext`, `Chained`, `Sound`, `Meets`, `Commands`, `table::Happens` and
`work::Working` (`src/context.rs`, `src/table.rs` and `src/work.rs` of the crate
`trustbelt-domain`). What the block writes from your text alone: `trustbelt docs failures
bounded_context rest`.

### refused-state: An aggregate of the context an invariant refuses breaks the invariant of its state.

- **You wrote**: an invariant of the context and the context it `refuses`.
- **Verus points at**: the aggregate's state in that context.
- **Verus says**: `` the `Loan::Outstanding` written here in the context `every_loan_was_accepted`
  refuses breaks the invariant of its state: the context written after `refuses` is steady ``
- **It means**: the context you say the invariant refuses holds an aggregate no command can make,
  so it shows nothing of the invariant.
- **Do**: write each aggregate as the invariant of its state allows.

### refused-key: Two keys of a table in the context an invariant refuses are one key.

- **You wrote**: an invariant of the context and the context it `refuses`.
- **Verus points at**: the later of the two keys.
- **Verus says**: `` this key of `tills` in the context `bookings_belong_to_members_and_are_paid`
  refuses is the same value as `TillId(1)` written before it, so `tills` would hold one entry where
  the text shows two: write each key once ``
- **It means**: two keys written differently (`TillId(1)`, `TillId::COUNTER`) are one key, so the
  table holds one entry where you wrote two.
- **Do**: write each key once; two keys written alike are refused before Verus, by the block.

### refused-list: A list of keys in the context an invariant refuses does not match its table.

- **You wrote**: an invariant of the context and the context it `refuses`, holding something in a
  table listed in a list.
- **Verus points at**: the list in that context, or its table where the list is not written.
- **Verus says**: `` `opened` does not hold the key of each aggregate of `loans` once and no other
  key, in the context `one_open_loan_per_person` refuses `` … `` write `opened: [LoanId {
  application: ApplicationId(1) }, LoanId { application: ApplicationId(2) }]` ``
- **It means**: the context keeps the keys of a listed table in its list, each once, so a context
  whose list does not match its table is not steady.
- **Do**: write the list beside its table with the key of each aggregate written there, as the
  message shows.

### refused-kept: The context written after `refuses` keeps the invariant.

- **You wrote**: an invariant of the context and the context it `refuses`.
- **Verus points at**: the word `refuses`.
- **Verus says**: `` the context written after `refuses` keeps `paid_orders_are_packed`: write a
  steady context that `paid_orders_are_packed` refuses; if none can be written,
  `paid_orders_are_packed` follows from the invariants of the states ``
- **It means**: the context you say the invariant refuses keeps it; if no steady context breaks it,
  the invariant says nothing the states do not; or the invariant reads a helper that calls itself
  over a list, which Verus does not unfold here.
- **Do**: write a steady context the invariant refuses, or delete the invariant; for a helper over
  a list, give Verus the list as written (`trustbelt docs proofs list`).

### initial: The initial context breaks an invariant of the context.

- **You wrote**: an invariant of the context.
- **Verus points at**: the invariant's name.
- **Verus says**: `` the context before anything happened, each table empty and each aggregate
  alone as its `initial` writes it, breaks `paid_orders_are_packed`: an invariant holds from the
  start, before any command is sent; write it so that the initial context keeps it ``
- **It means**: the business would be wrong before anything happened (here: it asks that an order
  exist).
- **Do**: write the invariant so that it holds of the initial context.

### waiting: A row of `policies` does not send what `waiting` asks.

- **You wrote**: a row of `policies`, and `waiting`.
- **Verus points at**: the row's event.
- **Verus says**: `` the row `RecordPayment::FailedWithAttemptsLeft` of `policies` does not send
  what `waiting` asks: its event leaves `Order` in a state that waits (`Open` is asked by
  `AskPayment(id)`), and the row sends each request that state is asked by, under the aggregate's
  key `` … `` A request need not be sent again only where it is still open: `Order` waited for it
  before the step, with the same arguments, and `RecordPayment` does not answer it (`RecordPayment`
  answers `AskPayment`, after `answered by` in `requests`, so its event closes it) ``
- **It means**: the event leaves the aggregate waiting for an answer no open request brings: either
  the aggregate did not wait for that request before the step (it was just created, it waited for
  another request, or for the same one with other arguments), or the command of the step answers
  it, which closes it; so it would wait for ever.
- **Do**: add the request to the row, as in `RecordPayment::FailedWithAttemptsLeft => outside
  AskPayment(id);`; where the command does not answer the request and the aggregate waited for it
  before, check that the request carries the same arguments after the step as before (the same due
  day), or send it again.

### waiting-each: A row with `each` sends what `waiting` asks only for each element.

- **You wrote**: a row of `policies` with `each` whose event leaves a state that waits, and that
  sends the request only for each element.
- **Verus points at**: the row's event.
- **Verus says**: `` the row `Settle::Settled` of `policies` does not send what `waiting` asks `` …
  `` does not count, since the list may be empty: send it beside the `each` ``
- **It means**: a list may be empty, and then nothing is sent, so the aggregate could wait for
  ever.
- **Do**: send the request beside the `each`, as a fixed thing of the row: `Settle::Settled {
  members } => each members, |member: MemberId| now Certify(member), outside Count(id);`.

### not-kept: An invariant of the context is not kept by a command without a proof.

- **You wrote**: an external command whose row names no lemma (`proved by`), which the block proves
  in one step.
- **Verus points at**: the command's name in its row of `commands`.
- **Verus says**: `` the invariant `paid_orders_are_packed` is not kept by `Cancel` without a proof
  ``
- **It means**: the context the command's step leaves may break the invariant (the arrow
  `Cancelled: Open => Paid` leaves a paid order with no parcel), or the command lacks a fact, or
  keeps it by an argument Verus does not find alone; `--explain` opens the invariant there.
- **Do**: where the step breaks it, change the arrow or the decision (the command's scenario fails
  too, at the table it leaves otherwise); where it keeps it, write the argument in a proof by hand
  and name it in the row, `, proved by lemma_..` before `shown by` (`trustbelt docs proofs when`).

### no-lemma: A command whose events issue a command at once names no lemma.

- **You wrote**: an external command a row of whose events issues a command at once, and whose row
  names no lemma.
- **Verus points at**: before Verus: the block's refusal, which the rule `unparsed` prints at the
  command's name in its row.
- **Verus says**: `` `RecordPayment` names no lemma that proves it keeps the invariants, and the
  block proves only a command whose events issue nothing at once (`outside`, `later` or `nothing`):
  in `policies`, `RecordPayment::Paid` issues `now Pack(..)` at once ``
- **It means**: the command's chain goes on after its step, and the block writes the proof of a
  step alone.
- **Do**: write the proof by hand, walking the chain, and name it in the row: `, proved by
  lemma_..` (`trustbelt docs proofs`).

### unproved: A lemma named after `proved by` does not show what it ensures.

- **You wrote**: a lemma a row names after `proved by`, which proves less than it `ensures`.
- **Verus points at**: the lemma's `ensures`.
- **Verus says**: `` postcondition not satisfied ``
- **It means**: the proof by hand does not show what it says; see `trustbelt docs failures
  by-hand`.
- **Do**: finish the proof (`trustbelt docs proofs`); a command whose events issue nothing at once
  needs none: delete `, proved by ..`.

### weak: A lemma's `ensures` says less than the frame asks: `steady()` for `sound()`.

- **You wrote**: a lemma a row names after `proved by`, whose `ensures` says less than the frame
  asks.
- **Verus points at**: the frame: `src/context.rs` of the crate `trustbelt-domain` (Verus prints
  its whole path, in cargo's copy of the crate), `carried(self, Routed::External(routed)) matches
  Ok(done) ==> done.context.sound()`, "at the end of the function body" of `bounded_context!`.
- **Verus says**: `` postcondition not satisfied ``
- **It means**: the lemma proves something weaker than "the command leaves the context sound"
  (`steady()` for `sound()`), so the frame's `command_keeps_sound` is not shown.
- **Do**: write the lemma's `ensures` as the shop's are: `carried(..) matches Ok(done) ==>
  done.context.sound()` (`trustbelt docs proofs statement`).

### clause: A lemma's `ensures` leaves out that nothing after the step rejects the command.

- **You wrote**: a lemma a row names after `proved by`, whose `ensures` leaves out that nothing
  after the command's step rejects it.
- **Verus points at**: the lemma's name after `proved by` in the command's row.
- **Verus says**: `` `lemma_recording_a_payment_keeps_the_invariants`, which `RecordPayment` names
  after `proved by`, does not say that nothing after the command's own step rejects it `` … `` and
  prove it. Where a command issued `now` can be rejected there, the first link checks what it needs
  in its `decide`, or an invariant of the context or an aggregate of its own holds it ``
- **It means**: a command is one unit of work: where its own step is carried out, nothing its
  policies issue `now` may reject it, so that every rejection is one its own block writes.
- **Do**: add the clause to the lemma's `ensures` (`trustbelt docs proofs statement`) and prove it;
  where Verus then says the clause is not satisfied, a command issued `now` can be rejected in a
  sound context: let the first link check what it needs, as a fact and an error of its own (the
  lender's `BookRoom` and `BookFull`), or state an invariant that holds it; where the business
  means to try it, write `attempt`.

### shown-by: The scenario named after `shown by` does not carry its command out.

- **You wrote**: a scenario a row names after `shown by`, which does not carry its command out.
- **Verus points at**: the scenario's name after `shown by`, "failed this postcondition", in the
  lemma the block writes for the command (`lemma_record_payment_example_is_carried`, the frame's
  `example_is_carried` for one kind of command), "at the end of the function body" from the
  command's line in `commands`.
- **Verus says**: `` postcondition not satisfied ``
- **It means**: the scenario that should show the command carried out shows another command, or
  shows it rejected, turned away, or deciding nothing.
- **Do**: name a scenario in which a permitted actor sends the command, its facts true, and an
  event happens; before Verus, in `check` and in `verify`, the rule `named` refuses first a
  scenario that sends another command, ends in no `then`, ends in `events: []` or starts
  `supposing`, at its name after `shown by` (`` `shown by` names `a_reviewer_quotes_a_price` for
  `Expire`, and `a_reviewer_quotes_a_price` sends `Review` … ``).

### fact-free: A fact leaves a field `from facts` free on a way through it.

- **You wrote**: a fact that leaves a field `from facts` free on a way through it: `true` as an
  arm, an arm that says nothing of a field another says, a field said twice, or `(command.f ==
  Case) == <condition>` on a choice of three variants.
- **Verus points at**: before Verus: the rule `known`, at the arm, the field or the case; the block
  refuses the first three too, and the compiler the last for a type of another crate, at the case
  (`ChoiceOfTwo`).
- **Verus says**: `` `true` here says nothing of `command.open_loans` and `command.room`, which the
  unit of work reads from the context `` … `` `PanUse` has 3 variants, `Free`, `Taken` and
  `Reserved`: where the condition is false the field may be any of the others ``
- **It means**: the working set reads each field `from facts` for the application before the
  command is sent, and there no value, or more than one, is what the fact says.
- **Do**: say what each field equals in every arm, with the `match` on the side of the value where
  it depends on a state: `(command.room == BookRoom::HasRoom) == match applications.get(id) {
  Some(Offered(application)) => .., Some(NotApplied) | .. | None => true }`; on a choice of three,
  a value in each arm.

### later-fact: `later` puts off a command that carries a fact.

- **You wrote**: `later` of a command that carries a fact.
- **Verus points at**: before Verus: the block's refusal, which the rule `unparsed` prints at the
  command the row puts off.
- **Verus says**: `` … carries a fact, and a command put off carries none: a fact enters only with
  a command an actor or the outside sends, and is checked when it is sent; put off a command of
  `facts: none`, or ask the outside with a request that whoever answers sends … ``
- **It means**: a command put off is sent again later as an actor sends it, and its fact would not
  be checked when it is carried out.
- **Do**: put off a command of `facts: none`, or ask the outside with a request (`outside ..`), so
  that whoever answers sends this command, and its fact is checked then.

### now-each: `now each` is not a form: `each` comes first, then what it issues.

- **You wrote**: a row of `policies` that issues something for each element of a list written `now
  each ..` (or `attempt`, `outside`, `later` before `each`).
- **Verus points at**: before Verus: the block's refusal, which the rule `unparsed` prints at the
  word `each`.
- **Verus says**: `` `now each` is not a form `` … `` a row issues something for each element of a
  list with `each` first, the list and a closure, and what it issues for an element after the
  closure, with its word `` ….
- **It means**: `each` comes first and says the list; what it issues for an element is written
  after the closure, with its own word.
- **Do**: write `each attendees, |attendee: MemberId| now Certify(attendee)`.

### too-many: More than 150 commands in one bounded context.

- **You wrote**: more than 150 commands in one `bounded_context!`.
- **Verus points at**: before Verus: the block's refusal, which the rule `unparsed` prints at the
  context's name, and the compiler there too.
- **Verus says**: `` `Shop` holds 151 commands, and a bounded context holds at most 150 ``
- **It means**: Verus proves a context in one process, whose memory grows with each command and
  each thread: 150 commands need some 5.4 GB and 9 minutes with one thread, or 8.9 GB and 4 min
  37 s with the four `trustbelt verify` gives them under 10 GB.
- **Do**: split it in bounded contexts, each a crate with its own commands. Where a command of
  one needs what another holds in the same unit of work, tie them and join them into one context
  (`trustbelt docs blocks several`); where they only ask each other, let them share their values
  through a crate of `value_objects!` and send each other requests answered by external commands.

### fan-rejected: A command of an `each` can be rejected, so the lemma's second clause fails.

- **You wrote**: a lemma a row names after `proved by`, for a command whose row has an `each` that
  issues a command, where one of them can be rejected.
- **Verus points at**: the second clause of the lemma's `ensures`, that where the command's step is
  carried out so is its chain.
- **Verus says**: `` postcondition not satisfied ``
- **It means**: a command of the fan meets an aggregate that may not be stored, or one that refuses
  it, and nothing in the context makes it certain.
- **Do**: where the elements come from the command, let its fact say what each needs,
  `command.members.all(|member: MemberId| match members.get(member) { .. })`, reject in `decide`
  where it is false, and read it in the proof one element at a time (`lemma_all_is_every`), as the
  tool hire's `Accredit` does; mind that the fact speaks of the context before the command, so the
  steps of the elements before one must keep what it says (two lines to one account each with room
  alone do not both fit); otherwise let the first link reject what an element would not take, or
  state an invariant that holds the aggregates the elements name, as the tool hire's
  `everyone_on_the_course_is_a_member` holds that each member on the course joined.

### cycle: The reactions form a cycle: a command at once leads back to itself.

- **You wrote**: a row of `policies` that issues `now` a command that leads back to itself.
- **Verus points at**: before Verus: the block's refusal, which the rule `unparsed` prints at the
  row.
- **Verus says**: `` the reactions form a cycle: RecordPayment -> Pack -> Pack; a command carried
  out at once may not lead back to itself, so put one of them off (`later .. because ..`) ``
- **It means**: a unit of work that never ends.
- **Do**: put one of the commands off, with its reason.

### rest: What the block writes from your text alone, and two obligations only a fault breaks.

`bounded_context!` writes the rest from your text alone, and no text of an author reaches it: a
context is sound exactly where it is steady and keeps each invariant, a step keeps it steady, a
command issued at once weighs less than the command that led to it, the code of `Working` and of
`Happens` equals its formula, the reading of each fact (`ReadsFacts`) gives a command the fact
holds true, `Commands` names the context of the external commands (a bound the compiler checks),
and two obligations the frame's tests break by hand in a copy of the shop's expansion:

- **Broken by hand**: `meets` gives no aggregate where `step` decides on a stored one (`Meets`).
- **Verus points at**: the frame, `context.rs`: `match self.meets(key) { .. }`, at the end of the
  shop's `step_decides_on_what_it_meets`.
- **Verus says**: `` postcondition not satisfied ``

- **Broken by hand**: a step changes what no event says (`step_is_what_happened`).
- **Verus points at**: the lemma the block writes for the command: `.. matches Ok(done) ==> done.0
  == match done.1 { Some(happened) => <Shop as ..BoundedContext>::applied(self, happened), None =>
  self }`, at the end of the shop's `lemma_place_order_is_what_happened`.
- **Verus says**: `` postcondition not satisfied ``

Either means a fault of the block, to report (`trustbelt docs failures fault`).

## tie: Where Verus refuses a tie: an invariant across, an entry admitted, a fact, `refuses`.

A tie's block proves each command of the left, each command and entry of the contexts after it,
and each crossing whose chain is a line, against the invariants across (`trustbelt docs blocks
several`); each obligation stands at the tie's text with its message. From the tie of the
bookings to the members (`tie of Bookings to Members;`).

### left: An invariant across is not kept by a command of the left.

- **You wrote**: an invariant across the left and a context after it, and a command of the left
  whose events issue nothing into it.
- **Verus points at**: the invariant's name in the tie.
- **Verus says**: `` the invariant across `asked_by_members` is not kept by `Ask` of `Bookings`,
  with the contexts after it as they stand ``
- **It means**: the command's one step may change the left so that the rule across no longer
  holds, with the other context as it is: a booking asked by someone who never joined.
- **Do**: give the command the fact that keeps it (`facts: tied` in its row, and the fact in the
  tie's `facts`), or fix its decision; where it keeps it by an argument Verus does not find, write
  a lemma by hand and name it in `proofs`, `Ask proved by lemma_..;` (`trustbelt docs proofs
  crossing`).

### crossing: An invariant across is not kept by a crossing.

- **You wrote**: a command of the left whose chain issues an entry into a context after it.
- **Verus points at**: the invariant's name in the tie.
- **Verus says**: `` the invariant across `asked_by_members` is not kept by `Collect` of `Bookings`
  with what it issues into the contexts after it ``
- **It means**: the left after the chain and the other context after its entry break the rule.
- **Do**: issue the entry that keeps it, or admit the entry only where it does; where it keeps it
  by an argument, write the crossing by hand (`trustbelt docs proofs crossing`).

### admitted: An entry is not shown admitted where the tie issues it.

- **You wrote**: a row of the tie's `policies` that issues an entry the other context opens with a
  condition after `where`.
- **Verus points at**: the entry the row issues: `Reward` in `now Reward(member)`.
- **Verus says**: `` the entry `Reward` is not shown admitted where `Collect::Collected` issues it
  ``
- **It means**: nothing shows the condition holds there, so the entry could be issued where the
  other context does not take it.
- **Do**: state in an invariant across what makes it hold (every booking asked is of a member who
  joined), or give the command the fact that says so.

### other: An invariant across is not kept by a command or an entry of the other context.

- **You wrote**: an invariant across, and a context after the left whose command or entry changes
  what it reads.
- **Verus points at**: the invariant's name in the tie.
- **Verus says**: `` the invariant across `collected_are_rewarded` is not kept by
  `Members::Certify`, an entry of `Members`, with `Bookings` as it stands ``
- **It means**: the other context, alone, can break the rule across: a member rewarded taken back.
- **Do**: state the rule in the context that owns the table it changes (a way of `may become`
  that never leaves the state), or admit the entry only where it keeps it; where it keeps it by an
  argument, name a lemma, `Members::Certify proved by lemma_..;` (`trustbelt docs proofs other`).

### refused: The contexts after `refuses` keep the invariant across, or break a state.

- **You wrote**: an invariant across with `refuses`, the left and the other context it breaks.
- **Verus points at**: the word `refuses` where the contexts written keep the invariant; the value
  of the state where it breaks the invariant of its state.
- **Verus says**: `` the contexts written after `refuses` keep `asked_by_members` ``, or `` the
  `Booking::Asked` written here in the context `asked_by_members` refuses breaks the invariant of
  its state ``
- **It means**: the example does not break the rule, or is no context that can stand.
- **Do**: write a steady left and a steady other context that break it together; an invariant
  nothing breaks says nothing, and is deleted.

### start: An invariant across does not hold before anything happened, or a fact of an example.

- **You wrote**: an invariant across, or a fact of a command of the left that an example sends.
- **Verus points at**: the invariant's name, or the command's name in the tie's `facts`.
- **Verus says**: `` `Bookings` and `Members` before anything happened, each table empty, break
  `asked_by_members` ``, or `` the fact of `Ask` is not true of a command `Ask` of the examples of
  `Bookings` wherever `Members` stand as their `stands` says ``
- **It means**: the rule across must hold of the empty contexts; an example of the left runs after
  the other context's `stage`, so its fact must be true there.
- **Do**: write the invariant so that empty tables keep it; make `stands` say what the fact reads,
  or change the example's command.

## open: Where Verus refuses what a context opens: an entry, `stands`.

A context's `open` lets the contexts tied to it issue its entries at once, wherever the condition
after `where` admits them, and says what holds at its `stage` and every entry keeps (`trustbelt
docs blocks tie open`). From the members of the tool hire as several contexts.

### rejected: An entry is rejected where its condition admits it.

- **You wrote**: an entry with a condition after `where`.
- **Verus points at**: the entry's name in `open`.
- **Verus says**: `` the entry `Reward` is rejected in a context where its condition after `where`
  admits it ``
- **It means**: a tie issues it at once wherever it is admitted, and there its decision rejects it.
- **Do**: admit it only in the states its arrows leave from, or name a lemma written by hand that
  proves it, `, proved by lemma_..`.

### stands: What `stands` says does not hold at the stage, or an entry does not keep it.

- **You wrote**: `stage` and `stands` in `open`.
- **Verus points at**: `stands`.
- **Verus says**: `` what `stands` says of `Members` does not hold where `a_member_joins` ends ``,
  or `` the entry `Reward` does not keep what `stands` says of `Members` ``
- **It means**: the examples of the contexts tied to it start after that scenario and suppose what
  `stands` says there, and after every entry they issued.
- **Do**: write in `stands` what the scenario's `then` holds and every entry keeps, or name in
  `stage` the scenario after which it holds, or admit the entry only where it keeps it.

## scenario: Where Verus refuses a `scenario!`: the context it starts from, `when:`, its ending, its walk.

What a scenario's lemmas assert (`src/scenario.rs` of the crate `trustbelt-dsl`).

What else a scenario's lemmas hold, no text of an author reaches: that the context `after
<scenario>` names is reached by the history of the earlier scenarios follows from their own
lemmas, and what Verus is told to read a context written out holds by construction. A scenario
`after` one that starts `supposing` is refused by the rule `named` in `check`.

### supposed-state: An aggregate of the context `supposing` writes breaks the invariant of its state.

- **You wrote**: `given: supposing ..`.
- **Verus points at**: the aggregate's state.
- **Verus says**: `` the `Order::Open` written here in the context `supposing` writes breaks the
  invariant of its state: a scenario starts from a steady context ``
- **It means**: the scenario starts from an aggregate no command can make.
- **Do**: write each aggregate as the invariant of its state allows.

### supposed-list: A list of keys in the context `supposing` writes does not match its table.

- **You wrote**: `given: supposing ..`, holding something in a table listed in a list.
- **Verus points at**: the first list written, or `given` where none is.
- **Verus says**: `` a list of keys in the context `supposing` writes does not hold the key of each
  aggregate of its table once and no other key ``
- **It means**: the context keeps the keys of a listed table in its list, each once, and a scenario
  starts from a steady context.
- **Do**: write the list beside its table, with the key of each aggregate written there (`opened:
  [LoanId { application: ApplicationId(1) }]`).

### key-twice: Two keys of a table in a context written out are one key.

- **You wrote**: a context written out (`supposing`, `then:`).
- **Verus points at**: the later of the two keys.
- **Verus says**: `` this key of `tills` in the context `then:` writes is the same value as
  `TillId(1)` written before it ``
- **It means**: two keys written differently are one key.
- **Do**: write each key once.

### facts-false: The facts of the command are false of the context it meets.

- **You wrote**: `when:`, with facts.
- **Verus points at**: `when:`.
- **Verus says**: `` the facts `AcceptOffer` carries are false of the context it meets ``
- **It means**: the command says something of the context (no open loan) that is not so there.
- **Do**: write a `given` the facts are true of, or end the scenario `untrue`, which states that
  the command is refused for them.

### actor: The actor `when:` names may not send the command.

- **You wrote**: `when:`, its actor.
- **Verus points at**: the scenario's name.
- **Verus says**: `` `Buyer` may not send `RecordPayment`: its `sent by` leaves `Buyer` out ``
- **It means**: the actor you name has no permit for the command.
- **Do**: name an actor `sent by` permits, or end the scenario `unauthorized`.

### unauthorized: The scenario says `unauthorized`, and the actor has the permit.

- **You wrote**: `unauthorized`.
- **Verus points at**: the scenario's name.
- **Verus says**: `` `PaymentProvider` may send `RecordPayment`, and the scenario says
  `unauthorized` ``
- **It means**: the actor you show turned away has the permit.
- **Do**: name an actor `sent by` leaves out.

### untrue: The scenario says `untrue`, and the facts are true.

- **You wrote**: `untrue`.
- **Verus points at**: the scenario's name.
- **Verus says**: `` the facts `AcceptOffer` carries are true of the context it meets, and the
  scenario says `untrue` ``
- **It means**: the facts you show refused are true.
- **Do**: write a `given` they are false of.

### rejected-error: `rejected:` names another error than `decide` gives.

- **You wrote**: `rejected: <error>`.
- **Verus points at**: the error.
- **Verus says**: `` `decide` of `AcceptOffer` does not reject the command with `HasOpenLoan` in
  the aggregate it meets `` … `` `decide` of `Repay` does not reject the command with
  `MoreThanOwed` and what it carries ``
- **It means**: `decide` gives another error, or the same with another value, or none.
- **Do**: name the error `decide` gives, with what it carries.

### rejected-own: `rejected: NotFound` or the like, where the command's own decision rejects it.

- **You wrote**: `rejected: NotFound`, `AlreadyExists` or `ChainRejected`, where the command's own
  decision rejects it.
- **Verus points at**: the refusal.
- **Verus says**: `` `decide` of `AcceptOffer` rejects the command itself, in the aggregate it
  meets: name the error it gives ``
- **It means**: the decision of the command sent rejects it, which the scenario can say exactly.
- **Do**: name the error, `rejected: AcceptOffer::<error>`, with what it carries.

### rejected-carried: `rejected:`, and the command is carried out or rejected otherwise.

- **You wrote**: `rejected:`.
- **Verus points at**: the scenario's name.
- **Verus says**: `` `AcceptOffer` is not rejected with `ChainRejected`: it is carried out, with
  every command that follows it at once, or rejected for another reason ``
- **It means**: every command of the chain is carried out; or it is rejected for another reason
  (`NotFound` where `AlreadyExists` is named, say); or the rejection stands deeper than a rejected
  scenario walks, below the commands the first event issues (a rejected scenario is not walked
  depth first).
- **Do**: name the rejection the command meets, write the context in which a command of the chain
  rejects, or end the scenario in `then:`; for a rejection deeper in, write the command carried out
  at once first in its row.

### ending: A part of the ending (`events:`, `outside:`, `later:`, `reply:`) is not what the chain does.

- **You wrote**: a part of the ending: `events:`, `outside:`, `later:`, `reply:`.
- **Verus points at**: the part.
- **Verus says**: `` `PlaceOrder` is rejected, or carried out otherwise than `events:` says `` … ``
  `RecordPayment` is rejected, or carried out otherwise than `outside:` says `` … `` `Open` is
  rejected, or carried out otherwise than `later:` says `` … `` `RecordPayment` is rejected, or
  carried out otherwise than `reply:` says ``
- **It means**: what the chain does is not what the part says, in a chain of one command or of
  many, an attempt among them; or a decision of the chain rejects the command (the order is not
  placed, a key is taken), and then every part fails so, after the tables of `then:`; or `events:`
  is not the chain's, so that the block reads another walk from it than the chain takes; or, with
  `proved by`, the lemma named proves another ending.
- **Do**: write the events, the requests, the commands put off and the reply the chain gives, in
  order; for a command that is rejected, write a `given` in which it is carried out, or end the
  scenario in `rejected:`; a lemma named after `proved by` ensures `carried(<scenario>::given(),
  Routed::External(<scenario>::command())) == Ok(<scenario>::ended())`.

### walk-links: The chain walked depth first has something left to carry out after its links.

- **You wrote**: the chain walked depth first, past its links.
- **Verus points at**: the scenario's name.
- **Verus says**: `` the chain of `RecordPayment` is too long for the walk of its shape: it is
  neither a line nor the things its first event issues ``, walked depth first, and something is
  still to carry out after its links.
- **It means**: the chain is neither of the two shapes the other walks take, and the walk depth
  first, which takes two links for each event `events:` lists, one for each request and each
  command put off, and three more, has not reached its end: `events:` leaves out events, or the
  chain has more links that leave no trace (a command that decides nothing, an attempt rejected).
- **Do**: check `events:` against the policies of its events; write fewer such links in the
  scenario's data; where the chain is as `events:` says, prove the ending by hand, `proved by
  lemma_..,` (`trustbelt docs proofs scenario`).

### walk-long: The chain is too long for the walk of its shape.

- **You wrote**: a chain too long for the walk of its shape.
- **Verus points at**: the scenario's name.
- **Verus says**: `` the chain of `RecordPayment` is too long for the walk of its shape `` … `` is
  walked depth first as far as 7 events, and `events:` lists 8 ``
- **It means**: the chain is neither a line nor the things one event issues, and longer than the
  walk depth first reaches (7 events, measured).
- **Do**: write fewer elements in a list of the scenario's data where a policy issues a command for
  each, or the command that leads on first and alone in its row, which makes the chain a line; or
  prove the ending by hand and name the lemma, `proved by lemma_..,`.

### no-later: The chain puts a command off, and the scenario writes no `later`.

- **You wrote**: no `later:`.
- **Verus points at**: the scenario's name.
- **Verus says**: `` `Collect` is rejected, or its chain puts a command off, and the scenario
  writes no `later` ``
- **It means**: the chain puts a command off, which a scenario states.
- **Do**: write `later: [..]` after `outside:`, each command put off with its reason.

### table: A table of `then:` is not what the command leaves in it.

- **You wrote**: a table of `then:`.
- **Verus points at**: the table.
- **Verus says**: `` `orders` is not what the command leaves in it ``
- **It means**: the chain leaves the table otherwise: an aggregate it changes or creates is not
  written, or not as the chain leaves it.
- **Do**: write each aggregate the chain changes or creates in the table, under its key, as the
  chain leaves it.

### then-missing: The chain changes a table or an aggregate alone `then:` does not name.

- **You wrote**: `then:`, a table or an aggregate alone it does not name.
- **Verus points at**: `then:`.
- **Verus says**: `` the context the command ends in is not the one `then:` writes: the chain
  changes a table or a list `then` does not name ``
- **It means**: the chain changes something `then` leaves out, or leaves an aggregate alone
  otherwise than `then` writes it; or `then: nothing`, and the chain changes something.
- **Do**: name in `then:` each thing the chain changes, as it leaves it.

### row-unchanged: A row of `then:` is what the table held in `given`.

- **You wrote**: a row of `then:`.
- **Verus points at**: the state.
- **Verus says**: `` this is what `orders` held under `OrderId(7)` in `given`, and `then` lists
  only the aggregates the command changed or created: delete the row ``
- **It means**: the aggregate is as it was.
- **Do**: delete the row: `then` lists what changed.

### field-unchanged: A field beside `..before` is what the aggregate held in `given`.

- **You wrote**: a field beside `..before`.
- **Verus points at**: the field.
- **Verus says**: `` this is what `attempts` held in `given`: beside `..before`, write only the
  fields that changed ``
- **It means**: the field is as it was.
- **Do**: delete the field.

### before: `..before` where the aggregate stood in another state in `given`, or none.

- **You wrote**: `..before`.
- **Verus points at**: `before`.
- **Verus says**: `` `..before` keeps what the aggregate held in `given`, and it was no
  `Order::Open` there ``
- **It means**: the aggregate stood in another state in `given`, or none stood under the key.
- **Do**: write the aggregate whole.

## value_objects: Where Verus refuses a `value_objects!`: an operation that leaves its integer.

Each operation's code is proved to equal its formula (`ensures out == self.spec_..(..)`), and each
key's `same_key` to be equality; `value_objects!` writes both from your text, and no text of an
author reaches them but through an operation of its pages.

### overflow: An operation can leave the integer its number holds.

- **You wrote**: an operation that can leave its integer (`self - ONE`).
- **Verus points at**: the operator.
- **Verus says**: `` `one_fewer` of `Attempts` can leave the `u8` it holds here: for some value it
  is given, `self - ONE` is a number a `u8` does not hold, and an operation's code counts in that
  integer; write the case at the edge, as the shop's `Attempts` does: `if self > NONE { self - ONE
  } else { self }` ``
- **It means**: for some value the operation gives a number its integer does not hold (one fewer
  than none).
- **Do**: write the case at the edge, as the shop does: `if self > NONE { self - ONE } else { self
  }`. The block says so where one `+`, `-` or `*` between two numbers is the whole body or the
  result of a branch; where the arithmetic stands in a condition or inside another expression,
  Verus says it in its own words, "possible arithmetic underflow/overflow", at the operator. Where
  the condition already keeps the result inside and Verus does not see it (a product checked by a
  quotient: `` Where the condition before it already keeps the result inside, Verus needs an
  argument it does not find alone ``), write a lemma by hand that takes `self` and each parameter
  as the `int` it holds, and name it after what the operation gives: `fn times(self, length:
  Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within { .. }`.

### proved-by: `proved by` is written out of its place, or names no lemma.

- **You wrote**: `proved by` after an arrow, a command of `handles`, a row of `steps left` or an
  operation.
- **Verus points at**: before the compiler: the block's refusal, which the rule `unparsed` prints
  at `proved` or at the name.
- **Verus says**: `` `proved by` is a clause after a comma, as in a row of `commands` `` … `` an
  operation stands in no list, so no comma comes before `proved by` `` … `` gives a measure, a
  formula only, which has no code and so nothing to prove ``
- **It means**: the clause is written out of its place, or names no lemma (a name that does not
  begin with `lemma_`).
- **Do**: write `, proved by lemma_..` after an arrow, a command of `handles` or a row of `steps
  left`, and `proved by lemma_..` with no comma after what an operation gives; the rule `named`
  refuses a lemma that no `proof fn` of the crate is.

### precondition: The lemma a block names after `proved by` requires what does not hold there.

- **You wrote**: the lemma a block names after `proved by`.
- **Verus points at**: the lemma's name in the block: Verus proves the call where the block makes
  it.
- **Verus says**: `` precondition not satisfied ``
- **It means**: the lemma requires what does not hold where the block calls it: a lemma of
  `handles`, of `steps left` or of an operation is called for every event or every value it is
  about.
- **Do**: require nothing, and state what the lemma gives as implications in its `ensures`
  (`trustbelt docs proofs argument`).

### list-bound: A list in example data is longer than its bound.

- **You wrote**: a list in example data longer than its bound.
- **Verus points at**: nothing: Verus reads the first elements and proves the rest of the crate on
  them.
- **Verus says**: nothing.
- **It means**: | the example states a list the domain cannot hold.
- **Do**: the rule `literals` refuses it before Verus, in `check` and in `verify`: `` writes 11
  elements, and `Lines` holds at most 10 ``

## by-hand: Where Verus refuses a proof by hand, in its own words, at its own lines.

A proof by hand speaks Verus's own words, at its own lines. The shapes an author meets are the
pages below; how to write a proof, the names it reads and the frame's lemmas it calls are in
`trustbelt docs proofs`.

### ensures: The lemma does not show its `ensures`.

- **You wrote**: the lemma does not show its `ensures`.
- **Verus points at**: its `ensures`, "at the end of the function body".
- **Verus says**: `` postcondition not satisfied ``
- **It means**: a case of the command the proof does not carry to the end; with "not all errors may
  have been reported" for the lemma, fix what else it reports first.
- **Do**: find the case (`trustbelt verify --explain`, or an `assert` of each step) and call the
  frame's lemma for it.

### quiet: `lemma_quiet_command` where a command follows at once.

- **You wrote**: `lemma_quiet_command` where a command follows at once.
- **Verus points at**: the call, and in the frame its `requires` `context.step(routed) matches
  Ok((_, Some(event))) ==> nothing_now::<B>(B::reaction(event))`.
- **Verus says**: `` precondition not satisfied ``
- **It means**: the lemma is for a command whose event issues nothing at once; here it does (the
  paid order's `Pack`).
- **Do**: call `lemma_one_command_follows` for that case, and `lemma_quiet_command` for the command
  that follows.

### one-follows: `lemma_one_command_follows` where no command follows, or not first in its row.

- **You wrote**: `lemma_one_command_follows` where no command follows, or not first in its row.
- **Verus points at**: the call, and in the frame its `requires` (`context.step(routed) matches
  Ok(done) ==> { &&& done.1 is Some &&& leads_with::<B>(..) ..`).
- **Verus says**: `` precondition not satisfied ``
- **It means**: in this case the event issues no command by `now` first in its row, alone at once.
- **Do**: call `lemma_quiet_command` there; where the row issues the command by `attempt`, after
  something else, or beside another command at once, walk the row with `lemma_carried_reacts` and
  `lemma_link` (`trustbelt docs proofs attempt`).

### trigger: A `forall` or `exists` Verus finds no trigger for.

- **You wrote**: a `forall` or `exists` Verus finds no trigger for.
- **Verus points at**: the quantifier, before anything is proved.
- **Verus says**: `` could not automatically infer triggers for this quantifier; use `#[trigger]`
  annotations to manually mark trigger terms instead ``
- **It means**: Verus cannot tell when to use the formula: no term of it holds every variable
  bound.
- **Do**: mark a term that holds every bound variable `#[trigger]`; in an invariant of the context,
  name it at the binder instead, `#![trigger parcels.has(id)]`, as the shop's does; where Verus
  chose one with low confidence it verifies and prints `note: automatically chose triggers`: mark
  the term it chose.

### sum: A lemma of a sum along a listed table is given the table after the step.

- **You wrote**: a lemma of a sum along a listed table given the table after the step.
- **Verus points at**: the call, and in the frame its `requires` (`aggregates.contains_key(id)` for
  `lemma_sum_along_changed`, `!aggregates.contains_key(id)` for `lemma_sum_along_created`).
- **Verus says**: `` precondition not satisfied ``
- **It means**: the lemma takes the table and its list as they were before the step, and the
  aggregate the step leaves.
- **Do**: pass the context before the step, as the lender does:
  `lemma_sum_along_created(lender.loans, lender.opened, loan, new_loan, |loan: Loan| owed(loan))`.

### equality: An equality of two sequences or maps the proof needs and does not state.

- **You wrote**: an equality of two sequences or maps the proof needs and does not state.
- **Verus points at**: the assertion or the condition that needs it.
- **Verus says**: assertion failed (no example needs one since the frame's lemmas of a sum along a
  listed table, so no test reads it).
- **It means**: Verus does not find alone that two collections are equal element by element.
- **Do**: state it with `=~=` (`=~~=` for a structure that holds sequences) before the assertion
  that needs it.

### rlimit: A proof too large for the solver: the resource limit is exceeded.

- **You wrote**: a proof too large for the solver.
- **Verus points at**: the function.
- **Verus says**: function body check: resource limit (rlimit) exceeded (no example makes it, so no
  test reads it).
- **It means**: the solver gave up within its limit; a false statement inside is likely, a true one
  too large is possible; at a part of a scenario, a chain longer than its walk takes (`trustbelt docs failures
  scenario walk-long`); at a
  proof by hand of a large context, which reads every arm of `step` at each step it names.
- **Do**: split the proof into lemmas, each with its `requires` and `ensures`, and assert the
  steps; walk a chain one link at a time with `lemma_carried_reacts` and `lemma_link` rather than
  unfolding it; in a proof by hand of a large context, write first `hide(<Lender as
  BoundedContext>::step); broadcast use group_context;`, so that it reads the arms of the commands
  of its chain alone, as the proofs the block writes do.

## fault: A fault of a block, which no text of yours makes, and where to report it.

Where a message says that the fault is the block's and not your text's, or Verus fails at an
obligation these pages say no text of an author reaches, the frame or its macros are wrong, not
the domain. Report it at the issues of TrustBelt's repository,
<https://github.com/trustbelt/trustbelt/issues>, with the tool's version (`trustbelt --version`),
the block as you wrote it, what `trustbelt expand -p <crate> <block>` prints of it, and Verus's
message whole. Change no statement to get past it. Write the same rule in another form the block
has (`trustbelt docs blocks`), and where none passes, tell your person which command it stops.
