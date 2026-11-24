# Where Verus refuses a domain

`trustbelt verify` (and the last gate of `trustbelt check`) proves each domain crate. When a
proof fails, Verus prints `error:` and a message, and `-->` the line it points at. Most failures
an author meets point at a line of a block, with a message the block wrote in its own words; the
rest are Verus's own words, at a line of a proof written by hand or, for a few obligations of the
frame, in the frame. This page has a row for each obligation that can fail in a domain crate:
what you wrote that it comes from, where Verus points, what it says (from a run on a copy of the
shop, the tool hire or the lender; `…` marks a cut), what that means for the business, and what
to do.

From the tool hire, `Accepted => 0,` in `steps left` where `Accepted` is not `terminal`:

```text
error: the steps left in `Accepted` here can be 0, and `Accepted` is not `terminal`: a process is in a terminal state exactly where no step is left, so a state it goes on from has more than 0, for every value that keeps the state's invariant; write a number above 0 for `Accepted` here, or name it in `terminal`
   --> example/grammar/domain/src/lib.rs:129:9
    |
129 |         Accepted => 0,
    |         ^^^^^^^^ assertion failed
```

Two things to know when reading them:

- Verus takes an assertion that failed as true after it, so in one lemma a failure can hide the
  next: a table of `then:` that is false hides the part `then:`, and an
  aggregate of the context an invariant `refuses` that breaks its state hides whether the context
  breaks the invariant. Fix
  the first and verify again. One mistake can also be met twice: a way of `may become` from a
  state to itself that does not hold fails at its row and again at each command whose events leave
  that state as it was.
- `trustbelt verify --explain` opens a failed condition into its parts and marks the part that
  broke. Verus does not open a condition that carries a message, so under `--explain` the blocks
  write their conditions without one (the tool sets `TRUSTBELT_EXPLAIN` for that build): read the
  meaning in a run without `--explain`, and the parts in one with it.

## `aggregate!`

The frame's `Aggregate`, `Process` and `Step` (`crates/trustbelt-domain/src/aggregate.rs`,
`process.rs`).

| You wrote | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| a state's `invariant` and its `refuses` | the word `refuses` | `` the value `refuses` writes for `Open` keeps the invariant of `Open`: write a value of `Open` that the invariant refuses; an invariant no value breaks says nothing, and is deleted with its `refuses` `` | the value you say the invariant refuses is one it accepts: the invariant says less than you meant, or the value is not the one it is about | write a value of the state that the invariant refuses; if none exists, delete the invariant and its `refuses` |
| `initial` | the state `initial` names | `` the value `initial` writes breaks the invariant of `Till`: the aggregate before its first event is a value of its state like any other, and keeps that state's invariant; write a value of `Till` that keeps it `` | the aggregate starts in a value its own rules refuse (a till that holds more than the limit before it took anything) | write an initial value that keeps the invariant of its state |
| `may become` | the first row of the state | `` `may become` is not transitive from `Open` `` … `` a way from `Open` followed by a way on from the state it leads to must itself be a way from `Open` `` | two moves allowed one after the other end where one move may not go, so the rule of `may become` can be stepped around | name that state in a row of the first state, with a condition that holds of the two ways together; where a way on is not named at all, the message names it (`` `Open` leads to `Paid`, and `Paid` on to `Closed`, which no row of `Open` names ``), and where neither way has a condition the block refuses it before Verus, at the same row, in the same words |
| `may become` | the way from the state to itself, or its first row where none is | `` `may become` does not let `Open` stay as it is: a command that decides nothing leaves the aggregate as it was, so every state may become itself; write the way from `Open` to itself with a condition that holds of a value and the same value `` | a command that changes nothing would break `may become`: the condition of the way from the state to itself is false of a value and itself (`fewer than` where `at most` is meant) | write the condition so that it holds of a value and the same value, or `Open => itself` |
| `may become`, and the arrows of a command it `handles` | the command in `handles` | `` an event of `PlaceOrder` takes `Order` along no way of `may become`: each arrow of the events of `PlaceOrder`, from every value of the state it starts from and not only from one that keeps the state's invariant, is a way of `may become` whose condition holds, and an event leaves a state it has no arrow from as it was `` | an event of the command moves the aggregate where `may become` says it may not go: an arrow to a state no way leads to, a condition the arrow does not meet for some value of its state, or (as with `PlaceOrder` above) a state the event leaves as it was that may not stay as it is | widen the condition of the way, add the way, or write the arrow so that it meets it; where the row above says a state may not stay as it is, fix that row first. `check` and `verify` refuse an arrow to a state no way names at the arrow (the rule `known`), before Verus |
| `steps left` and `terminal` | the state's row of `steps left` | `` the steps left in `Accepted` here can be 0, and `Accepted` is not `terminal`: a process is in a terminal state exactly where no step is left, so a state it goes on from has more than 0, for every value that keeps the state's invariant; write a number above 0 for `Accepted` here, or name it in `terminal` `` | the steps left, the most events still to come, say the process ended where `terminal` says it goes on | give every state that is not terminal a number above 0; the block writes 0 for a terminal state, and refuses a row of `steps left` that names one |
| `steps left`, and the arrows of a command it `handles` | the row of `steps left` of the state the arrow starts from, not the arrow; an arrow out of a terminal state the rule `known` names at the arrow, before Verus | `` an event of `PlaceOrder` from `NotPlaced` does not lower `steps left` `` … `` each event leaves `Order` with fewer steps left, so that the process ends `` | an event of the command can leave the aggregate as far from its end as before, so the process could go on for ever | lower the steps left of the state the event leads to, or raise those of the state it starts from at this row; the arrow that does not lower them is one of the command's from this state |

`aggregate!` writes the rest of these traits from your text alone (`evolve` equals `evolved`, a
value is consistent exactly where it keeps each invariant, `new` is `initial`): no text of an author reaches them, and a failure there is a fault of the block, to
report.

## `command!`

The frame's `Decider` (`crates/trustbelt-domain/src/decider.rs`).

| You wrote | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| an arrow in `events` | the state the arrow leads to | `` the arrow of `Placed` from `NotPlaced` builds a value of `Open` that breaks the invariant of `Open` `` … `` write the arrow so that what it builds keeps that invariant, or `` | some command `decide` lets through gives this event, and what the event builds breaks the rules of its state (an order with no lines, a quantity of none) | write the arrow so that what it builds keeps the invariant, or reject in `decide` the commands that would break it |
| an example of an arrow, in `examples` | the example | `` the example of `Paid` starts from a value of `Open` that breaks the invariant of `Open`: write an aggregate that keeps it `` | the example starts from an aggregate that cannot exist | write an aggregate that keeps the invariant of its state |
| an example of an arrow | the example | `` the example of `Paid` does not walk its arrow: `decide`, given the aggregate and the command the example writes, does not give `Paid` from `Open` to `Paid` `` | the case you give as the arrow's example is decided otherwise, so either the example or `decide` is wrong; an arrow that no input walks does not verify | write an example that walks the arrow, or change `decide` |
| an example of an error | the example | `` the example of `reject NotAccepted` starts from a value of `Quoted` that breaks the invariant of `Quoted` `` | the example starts from an aggregate that cannot exist | write an aggregate that keeps the invariant of its state |
| an example of an error | the example | `` the example of `reject NothingOrdered` is not rejected with `NothingOrdered`: `decide`, `` … `` writes, decides otherwise `` | `decide` does not refuse the case you give, or refuses it for another reason; an error no input gives does not verify, and is deleted | write an example `decide` rejects with that error (and what it carries), or change `decide` |

`command!` also asserts at each arrow that its event leads where the arrow says. It writes the
event from the arrow, so that fails only by a fault of the block, and its message says to report
it. The rest of `Decider` (`decide` equals `decided`, `occurred` equals `aggregate_event`, and
`errors: none` rejects nothing) is written from your text alone, and no text of an author reaches it.

## `bounded_context!`

The frame's `BoundedContext`, `Chained`, `Sound`, `Meets`, `Commands`, `table::Happens` and
`work::Working` (`crates/trustbelt-domain/src/context.rs`, `table.rs`, `work.rs`).

| You wrote | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| an invariant of the context and the context it `refuses` | the aggregate's state in that context | `` the `Loan::Outstanding` written here in the context `every_loan_was_accepted` refuses breaks the invariant of its state: the context written after `refuses` is steady `` | the context you say the invariant refuses holds an aggregate no command can make, so it shows nothing of the invariant | write each aggregate as the invariant of its state allows |
| an invariant of the context and the context it `refuses` | the later of the two keys | `` this key of `tills` in the context `bookings_belong_to_members_and_are_paid` refuses is the same value as `TillId(1)` written before it, so `tills` would hold one entry where the text shows two: write each key once `` | two keys written differently (`TillId(1)`, `TillId::COUNTER`) are one key, so the table holds one entry where you wrote two | write each key once; two keys written alike are refused before Verus, by the block |
| an invariant of the context and the context it `refuses`, holding something in a table listed in a list | the list in that context, or its table where the list is not written | `` `opened` does not hold the key of each aggregate of `loans` once and no other key, in the context `one_open_loan_per_person` refuses `` … `` write `opened: [LoanId { application: ApplicationId(1) }, LoanId { application: ApplicationId(2) }]` `` | the context keeps the keys of a listed table in its list, each once, so a context whose list does not match its table is not steady | write the list beside its table with the key of each aggregate written there, as the message shows |
| an invariant of the context and the context it `refuses` | the word `refuses` | `` the context written after `refuses` keeps `paid_orders_are_packed`: write a steady context that `paid_orders_are_packed` refuses; if none can be written, `paid_orders_are_packed` follows from the invariants of the states `` | the context you say the invariant refuses keeps it; if no steady context breaks it, the invariant says nothing the states do not; or the invariant reads a helper that calls itself over a list, which Verus does not unfold here | write a steady context the invariant refuses, or delete the invariant; for a helper over a list, give Verus the list as written ([Writing a proof](proofs.md), "A helper over a list") |
| an invariant of the context | the invariant's name | `` the context before anything happened, each table empty and each aggregate alone as its `initial` writes it, breaks `paid_orders_are_packed`: an invariant holds from the start, before any command is sent; write it so that the initial context keeps it `` | the business would be wrong before anything happened (here: it asks that an order exist) | write the invariant so that it holds of the initial context |
| a row of `policies`, and `waiting` | the row's event | `` the row `RecordPayment::FailedWithAttemptsLeft` of `policies` does not send what `waiting` asks: its event leaves `Order` in a state that waits (`Open` is asked by `AskPayment(id)`), and the row sends each request that state is asked by, under the aggregate's key `` | the event leaves the aggregate waiting for an answer nobody was asked for, so it would wait for ever | add the request to the row, as in `RecordPayment::FailedWithAttemptsLeft => outside AskPayment(id);` |
| an external command whose row names no lemma (`proved by`), which the block proves in one step | the command's name in its row of `commands` | `` the invariant `paid_orders_are_packed` is not kept by `Cancel` without a proof `` | the context the command's step leaves may break the invariant (the arrow `Cancelled: Open => Paid` leaves a paid order with no parcel), or the command lacks a fact, or keeps it by an argument Verus does not find alone; `--explain` opens the invariant there | where the step breaks it, change the arrow or the decision (the command's scenario fails too, at the table it leaves otherwise); where it keeps it, write the argument in a proof by hand and name it in the row, `, proved by lemma_..` before `shown by` ([Writing a proof](proofs.md)) |
| an external command a row of whose events issues a command at once, and whose row names no lemma | before Verus: the block's refusal, which the rule `unparsed` prints at the command's name in its row | `` `RecordPayment` names no lemma that proves it keeps the invariants, and the block proves only a command whose events issue nothing at once (`outside`, `later` or `nothing`): in `policies`, `RecordPayment::Paid` issues `now Pack(..)` at once `` | the command's chain goes on after its step, and the block writes the proof of a step alone | write the proof by hand, walking the chain, and name it in the row: `, proved by lemma_..` ([Writing a proof](proofs.md)) |
| a lemma a row names after `proved by`, which proves less than it `ensures` | the lemma's `ensures` | `` postcondition not satisfied `` | the proof by hand does not show what it says; see [A proof by hand](#a-proof-by-hand) | finish the proof ([Writing a proof](proofs.md)); a command whose events issue nothing at once needs none: delete `, proved by ..` (`BACKLOG.md`: no message yet) |
| a lemma a row names after `proved by`, whose `ensures` says less than the frame asks | the frame: `crates/trustbelt-domain/src/context.rs`, `carried(self, Routed::External(routed)) matches Ok(done) ==> done.context.sound()`, "at the end of the function body" of `bounded_context!` | `` postcondition not satisfied `` | the lemma proves something weaker than "the command leaves the context sound" (`steady()` for `sound()`), so the frame's `command_keeps_sound` is not shown | write the lemma's `ensures` as the shop's are: `carried(..) matches Ok(done) ==> done.context.sound()` ([the statement](proofs.md)) (`BACKLOG.md`: no message yet) |
| a lemma a row names after `proved by`, whose `ensures` leaves out that nothing after the command's step rejects it | the lemma's name after `proved by` in the command's row | `` `lemma_recording_a_payment_keeps_the_invariants`, which `RecordPayment` names after `proved by`, does not say that nothing after the command's own step rejects it `` … `` and prove it. Where a command issued `now` can be rejected there, the first link checks what it needs in its `decide`, or an invariant of the context or an aggregate of its own holds it `` | a command is one unit of work: where its own step is carried out, nothing its policies issue `now` may reject it, so that every rejection is one its own block writes | add the clause to the lemma's `ensures` ([the statement](proofs.md)) and prove it; where Verus then says the clause is not satisfied, a command issued `now` can be rejected in a sound context: let the first link check what it needs, as a fact and an error of its own (the lender's `BookRoom` and `BookFull`), or state an invariant that holds it; where the business means to try it, write `attempt` |
| a scenario a row names after `shown by`, which does not carry its command out | the scenario's name after `shown by`, "failed this postcondition", in the lemma the block writes for the command (`lemma_record_payment_example_is_carried`, the frame's `example_is_carried` for one kind of command), "at the end of the function body" from the command's line in `commands` | `` postcondition not satisfied `` | the scenario that should show the command carried out shows another command, or shows it rejected, turned away, or deciding nothing | name a scenario in which a permitted actor sends the command, its facts true, and an event happens; before Verus, in `check` and in `verify`, the rule `named` refuses first a scenario that sends another command, ends in no `then`, ends in `events: []` or starts `supposing`, at its name after `shown by` (`` `shown by` names `a_reviewer_quotes_a_price` for `Expire`, and `a_reviewer_quotes_a_price` sends `Review` … ``) |
| `later` of a command that carries a fact | before Verus: the block's refusal, which the rule `unparsed` prints at the command the row puts off | `` … carries a fact, and a command put off carries none: a fact enters only with a command an actor or the outside sends, and is checked when it is sent; put off a command of `facts: none`, or ask the outside with a request that whoever answers sends … `` | a command put off is sent again later as an actor sends it, and its fact would not be checked when it is carried out | put off a command of `facts: none`, or ask the outside with a request (`outside ..`), so that whoever answers sends this command, and its fact is checked then |
| a row of `policies` that issues `now` a command that leads back to itself | before Verus: the block's refusal, which the rule `unparsed` prints at the row | `` the reactions form a cycle: RecordPayment -> Pack -> Pack; a command carried out at once may not lead back to itself, so put one of them off (`later .. because ..`) `` | a unit of work that never ends | put one of the commands off, with its reason |

`bounded_context!` writes the rest from your text alone, and no text of an author reaches it: a
context is sound exactly where it is steady and keeps each invariant, a step keeps it steady, a
command issued at once weighs less than the command that led to it, the code of `Working` and of
`Happens` equals its formula, `Commands` names the context of the external commands (a bound the
compiler checks), and two obligations the frame's tests break by hand in a copy of the shop's
expansion:

| What was broken by hand | Verus points at | Verus says |
|---|---|---|
| `meets` gives no aggregate where `step` decides on a stored one (`Meets`) | the frame, `context.rs`: `match self.meets(key) { .. }`, at the end of the shop's `step_decides_on_what_it_meets` | `` postcondition not satisfied `` |
| a step changes what no event says (`step_is_what_happened`) | the lemma the block writes for the command: `.. matches Ok(done) ==> done.0 == match done.1 { Some(happened) => <Shop as ..BoundedContext>::applied(self, happened), None => self }`, at the end of the shop's `lemma_place_order_is_what_happened` | `` postcondition not satisfied `` |

Either means a fault of the block, to report.

## `scenario!`

What a scenario's lemmas assert (`crates/trustbelt-dsl/src/scenario.rs`).

| You wrote | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| `given: supposing ..` | the aggregate's state | `` the `Order::Open` written here in the context `supposing` writes breaks the invariant of its state: a scenario starts from a steady context `` | the scenario starts from an aggregate no command can make | write each aggregate as the invariant of its state allows |
| `given: supposing ..`, holding something in a table listed in a list | the first list written, or `given` where none is | `` a list of keys in the context `supposing` writes does not hold the key of each aggregate of its table once and no other key `` | the context keeps the keys of a listed table in its list, each once, and a scenario starts from a steady context | write the list beside its table, with the key of each aggregate written there (`opened: [LoanId { application: ApplicationId(1) }]`) |
| a context written out (`supposing`, `then:`) | the later of the two keys | `` this key of `tills` in the context `then:` writes is the same value as `TillId(1)` written before it `` | two keys written differently are one key | write each key once |
| `when:`, with facts | `when:` | `` the facts `AcceptOffer` carries are false of the context it meets `` | the command says something of the context (no open loan) that is not so there | write a `given` the facts are true of, or end the scenario `untrue`, which states that the command is refused for them |
| `when:`, its actor | the scenario's name | `` `Buyer` may not send `RecordPayment`: its `sent by` leaves `Buyer` out `` | the actor you name has no permit for the command | name an actor `sent by` permits, or end the scenario `unauthorized` |
| `unauthorized` | the scenario's name | `` `PaymentProvider` may send `RecordPayment`, and the scenario says `unauthorized` `` | the actor you show turned away has the permit | name an actor `sent by` leaves out |
| `untrue` | the scenario's name | `` the facts `AcceptOffer` carries are true of the context it meets, and the scenario says `untrue` `` | the facts you show refused are true | write a `given` they are false of |
| `rejected: <error>` | the error | `` `decide` of `AcceptOffer` does not reject the command with `HasOpenLoan` in the aggregate it meets `` … `` `decide` of `Repay` does not reject the command with `MoreThanOwed` and what it carries `` | `decide` gives another error, or the same with another value, or none | name the error `decide` gives, with what it carries |
| `rejected: NotCarriedOut`, where the command's own decision rejects it | `NotCarriedOut` | `` `decide` of `AcceptOffer` rejects the command itself, in the aggregate it meets: name the error it gives `` | the decision of the command sent rejects it, which the scenario can say exactly | name the error, `rejected: AcceptOffer::<error>`, with what it carries |
| `rejected: NotCarriedOut` | the scenario's name | `` `RecordPayment` is not rejected with `NotCarriedOut`: it is carried out `` | every command of the chain is carried out; or the rejection stands deeper than a rejected scenario walks, below the commands the first event issues (a chain of another shape, [A scenario](../../docs/domain.md#a-scenario)) | write the context in which a command of the chain rejects, or end the scenario in `then:`; for a chain of another shape, write the command carried out at once first in its row |
| a part of the ending: `events:`, `outside:`, `later:`, `reply:` | the part | `` `PlaceOrder` is rejected, or carried out otherwise than `events:` says `` … `` `RecordPayment` is rejected, or carried out otherwise than `outside:` says `` … `` `Open` is rejected, or carried out otherwise than `later:` says `` … `` `RecordPayment` is rejected, or carried out otherwise than `reply:` says `` | what the chain does is not what the part says, in a chain of one command or of many, an attempt among them; or a decision of the chain rejects the command (the order is not placed, a key is taken), and then every part fails so, after the tables of `then:`; or the chain has a shape `scenario!` does not walk, a command carried out at once written after a request in a row below the first command or beside another that leads on, and the part is true, `then:` sometimes failing as a resource limit (`BACKLOG.md`) | write the events, the requests, the commands put off and the reply the chain gives, in order; for a command that is rejected, write a `given` in which it is carried out, or end the scenario in `rejected:`; for a chain of another shape, write the command carried out at once first in its row |
| no `later:` | the scenario's name | `` `Collect` is rejected, or its chain puts a command off, and the scenario writes no `later` `` | the chain puts a command off, which a scenario states | write `later: [..]` after `outside:`, each command put off with its reason |
| a table of `then:` | the table | `` `orders` is not what the command leaves in it `` | the chain leaves the table otherwise: an aggregate it changes or creates is not written, or not as the chain leaves it | write each aggregate the chain changes or creates in the table, under its key, as the chain leaves it |
| `then:`, a table or an aggregate alone it does not name | `then:` | `` the context the command ends in is not the one `then:` writes: the chain changes a table or a list `then` does not name `` | the chain changes something `then` leaves out, or leaves an aggregate alone otherwise than `then` writes it; or `then: nothing`, and the chain changes something | name in `then:` each thing the chain changes, as it leaves it |
| a row of `then:` | the state | `` this is what `orders` held under `OrderId(7)` in `given`, and `then` lists only the aggregates the command changed or created: delete the row `` | the aggregate is as it was | delete the row: `then` lists what changed |
| a field beside `..before` | the field | `` this is what `attempts` held in `given`: beside `..before`, write only the fields that changed `` | the field is as it was | delete the field |
| `..before` | `before` | `` `..before` keeps what the aggregate held in `given`, and it was no `Order::Open` there `` | the aggregate stood in another state in `given`, or none stood under the key | write the aggregate whole |

What else a scenario's lemmas hold, no text of an author reaches: that the context `after
<scenario>` names is reached by the history of the earlier scenarios follows from their own
lemmas, and what Verus is told to read a context written out holds by construction. A scenario
`after` one that starts `supposing` is refused by the rule `named` in `check`.

## `value_objects!`

| You wrote | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| an operation that can leave its integer (`self - ONE`) | the operation | `` possible arithmetic underflow/overflow `` | for some value the operation gives a number its integer does not hold (one fewer than none) | write the case at the edge, as the shop does: `if self > NONE { self - ONE } else { self }` (`BACKLOG.md`: no message of the block yet) |
| a list in example data longer than its bound | nothing: Verus reads the first elements and proves the rest of the crate on them | | the example states a list the domain cannot hold | the rule `literals` refuses it before Verus, in `check` and in `verify`: `` writes 11 elements, and `Lines` holds at most 10 `` |

Each operation's code is proved to equal its formula (`ensures out == self.spec_..(..)`), and each
key's `same_key` to be equality; `value_objects!` writes both from your text, and no text of an
author reaches them but through an operation above.

## A proof by hand

A proof by hand speaks Verus's own words, at its own lines. The shapes an author meets:

| What happened | Verus points at | Verus says | It means | Do |
|---|---|---|---|---|
| the lemma does not show its `ensures` | its `ensures`, "at the end of the function body" | `` postcondition not satisfied `` | a case of the command the proof does not carry to the end; with "not all errors may have been reported" for the lemma, fix what else it reports first | find the case (`trustbelt verify --explain`, or an `assert` of each step) and call the frame's lemma for it |
| `lemma_quiet_command` where a command follows at once | the call, and in the frame its `requires` `context.step(routed) matches Ok((_, Some(event))) ==> nothing_now::<B>(B::reaction(event))` | `` precondition not satisfied `` | the lemma is for a command whose event issues nothing at once; here it does (the paid order's `Pack`) | call `lemma_one_command_follows` for that case, and `lemma_quiet_command` for the command that follows |
| `lemma_one_command_follows` where no command follows, or not first in its row | the call, and in the frame its `requires` (`context.step(routed) matches Ok(done) ==> { &&& done.1 is Some &&& leads_with::<B>(..) ..`) | `` precondition not satisfied `` | in this case the event issues no command by `now` first in its row, alone at once | call `lemma_quiet_command` there; where the row issues the command by `attempt`, after something else, or beside another command at once, walk the row with `lemma_carried_reacts` and `lemma_link` ([A chain with an attempt](proofs.md)) |
| a `forall` or `exists` Verus finds no trigger for | the quantifier, before anything is proved | `` could not automatically infer triggers for this quantifier; use `#[trigger]` annotations to manually mark trigger terms instead `` | Verus cannot tell when to use the formula: no term of it holds every variable bound | mark a term that holds every bound variable `#[trigger]`; in an invariant of the context, name it at the binder instead, `#![trigger parcels.has(id)]`, as the shop's does; where Verus chose one with low confidence it verifies and prints `note: automatically chose triggers`: mark the term it chose |
| a lemma of a sum along a listed table given the table after the step | the call, and in the frame its `requires` (`aggregates.contains_key(id)` for `lemma_sum_along_changed`, `!aggregates.contains_key(id)` for `lemma_sum_along_created`) | `` precondition not satisfied `` | the lemma takes the table and its list as they were before the step, and the aggregate the step leaves | pass the context before the step, as the lender does: `lemma_sum_along_created(lender.loans, lender.opened, loan, new_loan, \|loan: Loan\| owed(loan))` |
| an equality of two sequences or maps the proof needs and does not state | the assertion or the condition that needs it | assertion failed (no example needs one since the frame's lemmas of a sum along a listed table, so no test reads it) | Verus does not find alone that two collections are equal element by element | state it with `=~=` (`=~~=` for a structure that holds sequences) before the assertion that needs it |
| a proof too large for the solver | the function | function body check: resource limit (rlimit) exceeded (no example makes it, so no test reads it) | the solver gave up within its limit; a false statement inside is likely, a true one too large is possible; at the `then:` of a scenario, a chain of a shape `scenario!` does not walk (above); at a proof by hand of a large context, which reads every arm of `step` at each step it names; at an obligation of a context of some hundreds of commands, the size of the context ([How large a context can be](../../docs/domain.md#how-large-a-context-can-be)) | split the proof into lemmas, each with its `requires` and `ensures`, and assert the steps; walk a chain one link at a time with `lemma_carried_reacts` and `lemma_link` rather than unfolding it; in a proof by hand of a large context, write first `hide(<Lender as BoundedContext>::step); broadcast use group_context;`, so that it reads the arms of the commands of its chain alone, as the proofs the block writes do; split a context of some hundreds of commands into two that share values |

How to write a proof, the names it reads and the frame's lemmas it calls are in [Writing a proof](proofs.md).
