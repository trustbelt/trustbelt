<!-- The tool carries this page and prints it a heading at a time: `trustbelt docs proofs`. -->

# proofs: When a domain needs a proof by hand, the names and lemmas it reads, and the templates.

A domain needs a proof by hand only where the blocks cannot write it. Name no lemma in a
command's row first: the block writes the proof of a command none of whose events issues anything
at once. A lemma by hand, named in the row after `proved by`, is needed where a row of its events
issues `now` or `attempt`, alone or in `each`, or where Verus names an invariant at the command's
row (`trustbelt docs proofs when`). Then read the statement every such lemma has, the names it
reads and the frame's lemmas, and copy the template of your shape; keep it small, and begin it
`hide(<Shop as BoundedContext>::step); broadcast use group_context;`. Where the frame's lemmas do
not carry an invariant across the chain in a few lines, write the step as a `proof fn` of your
own beside the proof. Where an arrow, a way of `may become`, `steps left` or an operation fails
and the block is right (a product Verus does not find), its message says what to name after
`proved by` (`trustbelt docs proofs argument`).

The blocks a proof speaks of are in `trustbelt docs blocks`; what Verus says where a proof by
hand fails (a lemma of the frame called where its `requires` does not hold, a quantifier without
a trigger, an equality of two collections left unstated, a resource limit) is in `trustbelt docs
failures by-hand`.

## when: When a command needs a proof by hand, and the message where its one step needs one.

Each external command needs one proof: if the bounded context is sound, carrying the command out
leaves it sound. Its row in `commands` says who writes it:

- `external PlaceOrder(id) creates orders, sent by .., facts: .., shown by ..;`, no `proved by`:
  for a command none of whose events issues anything at once (its rows of `policies` hold
  `outside`, `later` and `nothing` alone). The block writes the proof, in one step: the frame's
  lemma of the command's step, then each named invariant asserted of the context the step leaves,
  then `lemma_quiet_command`.
- `external RecordPayment(id) on orders, sent by .., facts: .., proved by
  lemma_recording_a_payment_keeps_the_invariants, shown by ..;`: for a command that issues a
  command at once (`now` or `attempt`), and one whose one step fails because an invariant needs
  an argument Verus does not find. The proof is a `proof fn` you write in `verus!`, which the rule
  `named` holds to exist.

Write no `proved by` first. A command that issues a command at once is refused at its name in its
row, before Verus (`` `RecordPayment` names no lemma that proves it keeps the invariants, and the
block proves only a command whose events issue nothing at once ``). Where the lemma of its one
step does not verify, Verus names the invariant at the command's name in its row:

```text
error: the invariant `paid_orders_are_packed` is not kept by `Cancel` without a proof: the block proves the command's one step with what Verus finds alone, and Verus does not find that the context the step leaves keeps `paid_orders_are_packed`. Where the step can break it, the command's arrows or its decision are wrong (a scenario of the command then fails too), or it lacks a fact; where it cannot, Verus needs an argument: write a lemma by hand that gives it, and name it in the row of `Cancel`, before `shown by`: `, proved by lemma_cancel_keeps_the_invariants`
```

Where the step can break the invariant, fix the block, not the proof. Where it cannot, write the
lemma. In the examples every command that issues nothing at once names no lemma (Verus
found every argument alone); each lemma written by hand walks a chain.

## statement: The statement every lemma of a command has, and why it has two parts.

Every such lemma states the same of its own command: its parameters are the context, the key and
the command, in that order (the context and the command for an aggregate alone,
`lemma_..(lender: Lender, command: Adjust)`); it `requires` the context sound, and, for a command
that carries a fact, the fact true (`lender.truthful(&External::AcceptOffer(id, command))`); it
`ensures` two things: the whole chain leaves the context sound, and where the command's own step
is carried out, so is its whole chain, since nothing it issues `now` may reject it. From the shop:

```rust
proof fn lemma_recording_a_payment_keeps_the_invariants(
    shop: Shop,
    id: OrderId,
    command: RecordPayment,
)
    requires
        shop.sound(),
    ensures
        carried(shop, Routed::External(External::RecordPayment(id, command))) matches Ok(done)
            ==> done.context.sound(),
        shop.step(Routed::External(External::RecordPayment(id, command))) is Ok ==> carried(
            shop,
            Routed::External(External::RecordPayment(id, command)),
        ) is Ok,
```

The second is what the frame's `command_keeps_sound` asks: the one rejection a command meets is
one its own block writes, where a reader sees it. The block asserts it at the lemma's name in the
row, so a lemma that leaves it out is told there. Where a command issued `now` can be rejected, the
proof cannot give it, and no proof should: the first link checks what the later one needs (the
lender's `AcceptOffer` and `Repay` carry the fact `BookRoom`, that the book has room for the entry
their chain posts, and reject `BookFull` themselves), or an invariant of the context or an
aggregate of its own holds it (the shop's: no parcel of an order not yet paid). The proof then
asserts that the later link's step is carried out, where the lemma of the step before it gives
the context it meets:

```rust
            // The acceptance was not rejected as `BookFull`, so the fact says the book, which
            // neither step touched, has room for the loan's entry: the posting is carried out.
            assert(command.room == BookRoom::HasRoom);
            assert(opened.0.step(Routed::Internal(post)) is Ok);
```

## names: The names a proof reads, as the blocks write them.

`trustbelt expand -p shop-domain` prints them all.

- `shop.orders`, `lender.opened`, `lender.book`: the context's fields: each table a `Map` from its
  key to its aggregate, a list (`listed in`) a `Seq` of keys, an aggregate alone its value.
- `shop.orders[id] is Open`, `shop.orders[id]->Open_0.attempts`: a state, and what it holds
  (`Order::Open(OpenOrder)`).
- `Routed::External(External::RecordPayment(id, command))`, `Routed::Internal(Internal::Pack(id,
  Pack))`: a command, routed: the frame's `Routed`, the context's `External` or `Internal`, the
  key and the command.
- `shop.step(routed)`: the command's one step: `Ok((context, event))` or `Err(rejection)`, the
  context's `Rejection` with the reason (`Rejection::RecordPayment(error)`, `NotFound`,
  `AlreadyExists`, or `ChainRejected` for a command issued at once); `shop.step(routed)->Ok_0.0`
  is the context it leaves, and `shop.step(routed)->Ok_0.1` its one event, `Some(..)`, or `None`
  where nothing happened.
- `DomainEvent::Order(id, OrderEvent::RecordPayment(RecordPaymentEvent::Paid { address, items
  }))`: an event, by its table's aggregate and its key.
- `Shop::reaction(event)`: what the row of `policies` issues for the event, in order:
  `Then::Now(..)`, `Then::Attempt(..)`, `Then::Outside(..)`, `Then::Later(..)`.
- `shop.sound()`, `shop.steady()`: sound: steady, and every named invariant; steady: every
  aggregate keeps the invariant of its state.
- `paid_orders_are_packed(context)`: a named invariant: a `spec fn` of the context, of the
  invariant's name.
- `carried(shop, routed)`: the whole chain: `Ok(done)`, whose `done.context` is the context it
  ends in, or the rejection; `done.happened` is empty exactly where the command's own step decided
  nothing (`lemma_nothing_happened`).
- `Total::NOTHING.spec_count()`: an operation of a value as a formula, `spec_` and its name, which
  a proof and a helper formula call; the name alone (`count`) is its code.

`step`, `sound` and `reaction` are methods of the frame's `BoundedContext`. What a proof names of
the frame (`BoundedContext`, `Routed`, `carried`, `Then`, the lemmas of `trustbelt docs proofs
lemmas`) is imported by hand under `#[cfg(verus_only)]`; `trustbelt fmt` writes the imports of the
crate's own names.

## tables: A table in a block's text and in a proof.

A block's text reads a table in words of its own, and writes them as the `Map`'s:

| In a block's text | In a proof |
|---|---|
| `parcels.has(id)` | `shop.parcels.contains_key(id)` |
| `orders.at(id)` | `shop.orders[id]` |
| `orders.at(id) is Paid` | `shop.orders[id] is Paid` |
| `outstanding_of(loans, opened)`, a table given to a helper | `outstanding_of(lender.loans, lender.opened)`, the same `Map` |

## trigger: A trigger: the term that tells Verus to use an invariant that says `forall`.

An invariant that says `forall` names a trigger at its binder: a term that holds every variable it
binds, whose appearance tells Verus to use the formula. From the shop:

```rust
        paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]
            (parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid))
            && (parcels.has(id) ==> parcels.at(id) is Packed)
```

Verus uses it wherever `parcels.contains_key(id)` stands for some `id`. It is the one form in an
invariant: `#[trigger]` inside the formula is refused, and the document leaves the trigger out.
Two variables take a trigger of the two together, `#![trigger loans.has(a), loans.has(b)]` (the
lender's `one_open_loan_per_person`), and a proof that shows such an invariant with `assert
forall` writes it again in its own words: `#![trigger after.loans.contains_key(a),
after.loans.contains_key(b)]`.

## lemmas: The frame's lemmas, one for each shape of a command's chain.

A proof splits the cases the business has and, in each, calls the lemma of the shape of the
command, from the last command of the chain back to the first. None needs a guard: each says what
holds where the step is carried out, and asks nothing where the step rejects the command, so
`shop.step(routed)->Ok_0` may name the context the step leaves before anything says it is carried
out.

Leave the invariants to the lemma's own `ensures`, as the examples do: where a step breaks one,
Verus says so there, and `trustbelt verify --explain` names it (`paid_orders_are_packed(done.context)
✘`).

### step: `lemma_handled_in`, `lemma_created_in`, `lemma_handled_alone`: the step of each command.

- **Call it for**: the step of each command of the chain: `lemma_handled_in` for a command `on` a
  table, `lemma_created_in` for one that `creates`, `lemma_handled_alone` for an aggregate alone.
- **It gives**: what the step leaves in its table: the other aggregates as they were, every
  aggregate consistent where every one was, and a list of its keys (`listed in`) that held each
  key once holding each once again, the new key at its end for `creates`; for `creates`, an
  aggregate stored exactly when the decision gives an event.
- **It asks where the step is carried out**: nothing.

### quiet: `lemma_quiet_command`: a command whose event issues nothing at once.

- **Call it for**: a command whose event issues nothing at once: the last of a chain.
- **It gives**: the command is its one step.
- **It asks where the step is carried out**: its event issues nothing at once.

### one-follows: `lemma_one_command_follows`: an event that issues one command at once, first in its row.

- **Call it for**: a command whose event issues exactly one command at once, by `now`, written
  first in its row.
- **It gives**: the whole command is its step, then the chain of the one it issues, with what the
  rest of the row sends out and puts off: the context it ends in is the context after the one it
  issues, and a rejection of that one rejects the command.
- **It asks where the step is carried out**: that command first in the row of its event, and
  nothing after it issued at once (`leads_with`).

### link: `lemma_carried_reacts`, then `lemma_link`: several things issued at once, or an attempt.

- **Call it for**: a command whose event issues several things at once, an attempt, or one
  command at once not written first in its row.
- **It gives**: the chain is the step, then the links the event's row issues; `lemma_link` takes
  one link: a command at once joined with all it leads to, an attempt that is rejected leaving no
  trace, a request sent, a command put off; `linked_at` is the chain after it.
- **It asks where the step is carried out**: nothing; `lemma_link` the place among the things
  issued.

### joined: `lemma_carried_joined`: a row that has an `each`, in stretches.

- **Call it for**: a command whose row has an `each`: fixed things and things for each element of
  a list, in stretches; then `reveal_with_fuel(linked, ..)` or `lemma_link` for a fixed stretch.
- **It gives**: the whole command is its step, then the links of the first stretch, then those of
  the second on the chain the first leaves; cut a row of more stretches again with
  `lemma_linked_joined`.
- **It asks where the step is carried out**: the reaction is the stretches joined (`first +
  second`), which Verus sees from the block's formula with `=~=`.

### each: `lemma_linked_each`, then `lemma_linked_each_keeps`: a stretch for each element of a list.

- **Call it for**: a stretch for each element of a list: `elements.map_values(item)`, the
  elements (`lines.spec_elements()`) and what is issued for each, a closure.
- **It gives**: the stretch is `linked_each`, the fold of the links over the elements, a command
  at once with its whole chain, whatever it leads to; `lemma_linked_each_keeps` carries what holds
  of the chain after the first `at` elements to all of them, with none rejected
  (`lemma_linked_each_keeps_where_carried` where one may be).
- **It asks where the step is carried out**: nothing; the keeps lemma, what holds before the first
  element, and that the link of the element at `at` keeps it.

### fanned: `lemma_each_command_follows`, then `lemma_fanned_keeps`: a command at once for each element.

- **Call it for**: a row that issues a command at once for each element of a list and nothing
  else, whose commands lead to nothing at once.
- **It gives**: the whole command is its step, then `fanned`, the fold of the steps of those
  commands; `lemma_fanned_keeps` over the context alone.
- **It asks where the step is carried out**: the reaction is `each_now(elements, each)`, each
  command of weight 0.

### walk: `lemma_walk_through`, with `group_walk`: a chain of concrete values, walked depth first.

- **Call it for**: a chain of a scenario's concrete values, of any shape, walked depth first for a
  number of links (`walked_for`): what `scenario!` does for a chain neither a line nor the things
  one event issues, and a proof of a scenario's ending by hand does for each part of a chain too
  long for that walk.
- **It gives**: the chain carried out is what the walk gives, and where nothing is left after the
  links, the chain the walk reached; `reveal_with_fuel(walked_for, links + 1)` lets Verus read each
  link for the values it has.
- **It asks where the step is carried out**: nothing.

## one-command: Template: a command whose event issues one command at once.

The body of the shop's proof: the step of the payment, then, where the order is paid, the
packing, which issues nothing, joined to the payment, whose event issues it first in its row. From
the shop:

```rust
{
    // The arms of `step` of the commands of this chain alone are read.
    hide(<Shop as BoundedContext>::step);
    broadcast use group_context;

    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));
    lemma_handled_in::<OrderId, RecordPayment, DomainEvent>(shop.orders, id, command);
    if shop.orders.contains_key(id) && shop.orders[id] is Open && command.payment is Succeeded {
        ..
        let paid = shop.step(routed)->Ok_0.0;
        let pack = Internal::Pack(id, Pack);
        lemma_created_in::<OrderId, Pack, DomainEvent>(paid.parcels, id, Pack);
        lemma_quiet_command::<Shop>(paid, Routed::Internal(pack));
        lemma_one_command_follows::<Shop>(shop, routed, pack);
    } else {
        lemma_quiet_command::<Shop>(shop, routed);
    }
}
```

A chain of more than two commands, each issuing one, is walked so link by link: the lender's
acceptance calls `lemma_one_command_follows` twice, for the loan it opens and the entry that loan
posts.

## attempt: Template: a chain with an attempt, or several things issued from one event.

The tool hire's collection issues four things from its one event: the payment at once, the reward
attempted, the settlement put off and the hand-over sent. The proof takes them one link at a
time; a guard stands only around the part that reads the context a link leaves with lemmas of its
own (`if let Ok(taken) = ..`), and the end names the context the chain ends in, of which the
proof's last lines show the invariant. From the tool hire:

```rust
    let routed = Routed::<External, Internal>::External(External::Collect(id, command));
    lemma_handled_in::<BookingId, Collect, DomainEvent>(hire.bookings, id, command);
    lemma_carried_reacts::<Hire>(hire, routed);
    if let Ok(first) = hire.step(routed) {
        if hire.bookings[id] is Accepted {
    ..
            let collected = first.0;
            let thens = Hire::reaction(first.1->Some_0);
    ..
            lemma_quiet_command::<Hire>(collected, take);
            // No payment stands under a booking that is not collected: the payment is taken.
            assert(!hire.payments.contains_key(id));
            lemma_link::<Hire>(begun(first), thens, 0);
            if let Ok(taken) = collected.step(take) {
    ..
                let after_take = linked_at(begun(first), thens, 0);
                lemma_link::<Hire>(after_take, thens, 1);
                let after_reward = linked_at(after_take, thens, 1);
                // The settlement put off, and the hand-over sent: the context stays.
                lemma_link::<Hire>(after_reward, thens, 2);
                lemma_link::<Hire>(linked_at(after_reward, thens, 2), thens, 3);
                let last = match paid.step(reward) {
                    Ok(rewarded) => rewarded.0,
                    Err(_) => paid,
                };
                assert(carried(hire, routed) matches Ok(done) && done.context == last);
    ..
```

## each: Template: a row with `each`, a command for each element of a list.

The tool hire's course held certifies each member on it and has their certificates printed
(`Hold::Given { attendees } => each attendees, |attendee: MemberId| now Certify(attendee), outside
PrintCertificates(attendees);`). The proof names the elements and what is issued for each, a
closure, and asserts that the reaction is its two stretches joined, which Verus sees from the
block's `spec_each` with `=~=`. `lemma_carried_joined` cuts the chain there, `lemma_linked_each`
makes the first stretch the fold over the elements, and `reveal_with_fuel(linked, 2)` reads the
request, the second stretch. What holds after the first `at` elements is a closure of the chain
and `at`, here the condition between the steps (`certified_so_far`, a helper formula) and each
member before `at` rewarded; for the element at `at`, a lemma of one more element gives its step
(`lemma_one_more_certified`, from `lemma_handled_in`) and `lemma_quiet_command` its whole chain,
its event leading to nothing at once; `lemma_linked_each_keeps` carries it to the last. The
elements of a list are read from what `all` says of it, and given back to `all`, by
`lemma_all_is_every`; a sum over them is their fold by `lemma_sum_is_fold`, each a lemma of the
list's value.

### template: The proof of the tool hire's course held, a member at a time.

From the tool hire:

```rust
    let routed = Routed::<External, Internal>::External(External::Hold(command));
    lemma_handled_alone::<Hold, DomainEvent>(hire.course, command);
    lemma_carried_is_steady::<Hire>(hire, routed);
    if let Course::Open(open) = hire.course {
        let attendees = open.attendees;
        let elements = attendees.spec_elements();
        let certify = |attendee: MemberId| Then::Now(Internal::Certify(attendee, Certify));
        let first = hire.step(routed)->Ok_0;
        let certified = elements.map_values(certify);
        let printed = seq![Then::Outside(Request::PrintCertificates(attendees))];
        assert(Hire::reaction(first.1->Some_0) =~= certified + printed);
        lemma_carried_joined::<Hire>(hire, routed, certified, printed);
        lemma_linked_each::<Hire, MemberId>(begun(first), elements, certify);
        // Everyone on the course is a member: so is each element, and each is certified.
        attendees.lemma_all_is_every(|attendee: MemberId| is_member(hire.members, attendee));
        let holds = |chain: Carried<Hire>, at: int|
            certified_so_far(hire, first.0.course, chain.context) && forall|i: int|
                0 <= i < at ==> #[trigger] is_rewarded(chain.context.members, elements[i]);
        assert forall|chain: Carried<Hire>, at: int|
            0 <= at < elements.len() && #[trigger] holds(chain, at) implies (link(
            chain,
            certify(elements[at]),
        ) matches Ok(next) && holds(next, at + 1)) by {
            let one = Routed::<External, Internal>::Internal(
                Internal::Certify(elements[at], Certify),
            );
            lemma_one_more_certified(hire, first.0.course, elements, chain.context, at);
            lemma_quiet_command::<Hire>(chain.context, one);
        }
        lemma_linked_each_keeps::<Hire, MemberId>(begun(first), elements, certify, holds);
        reveal_with_fuel(linked, 2);
        let last = carried(hire, routed)->Ok_0.context;
        // Each member on the course is rewarded, and the bookings still belong to members.
        attendees.lemma_all_is_every(|attendee: MemberId| is_rewarded(last.members, attendee));
    ..
```

### onward: A command of the fan that leads on, or that may be rejected.

Where a command issued for each element leads on at once, its link is its whole chain, and the
lemma of one more element walks it as any chain is walked (`lemma_one_command_follows`, or
`lemma_carried_reacts` and `lemma_link`): `holds` speaks of the chain, so it follows the context,
what happened and what is sent out alike. A row of more stretches is cut again with
`lemma_linked_joined`, on the chain the stretch before leaves.

`lemma_linked_each_keeps` asks each link to be carried out, which gives the second part of the
statement: nothing after the first step rejects the command. Where nothing in the context makes a
command of the fan certain (an element names an aggregate that may not be stored), a fact of the
command says so of each element of the list it carries, and the decision rejects the command where
it is false: the tool hire's `Accredit` says each member of the group joined (`command.members.all(
|member: MemberId| match members.get(member) { .. })`). The proof reads the fact one element at a
time with `lemma_all_is_every`, from the closure the block writes in `truthful`, and gives each
step from it (`lemma_accrediting_keeps_the_invariants`). What a fact says of each element holds of
the context before the command, so the steps of the elements before one must keep it (an account
open stays open; two lines with room each alone in one account do not both fit). Without such a
fact, the first part, the context the chain leaves if it is carried out, is proved with
`lemma_linked_each_keeps_where_carried`, and the second does not verify.

## scenario: Template: a scenario whose chain no walk of `scenario!` takes, proved by hand.

A scenario whose chain no walk of `scenario!` takes names a lemma after its ending (`proved by`),
and the lemma ensures one statement: carrying the command out in `given` gives the ending, as the
block writes it in `ended()`. The tool hire's voucher of five postings and a fee is a chain of
nine events, past the seven the walk depth first takes: its proof splits the chain at the
voucher's event, whose row issues the writing and the fee, and walks each part depth first on its
own, the writing with each posting in twelve links and the fee in four, then joins them. Nothing
in it is about the business.

A part of seven events or fewer is walked so; a chain split where a row issues several things
takes `lemma_link` for each, and one split where a command issues one command first and alone
takes `lemma_one_command_follows`. The lists of the ending are compared with `=~=`, and the
context table by table, as the block does.

### template: The proof of the tool hire's voucher of five postings and a fee, in two walks.

From the tool hire:

```rust
pub proof fn lemma_a_voucher_of_five_postings_and_a_fee()
    ensures
        carried(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given(),
            Routed::External(a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command()),
        ) == Ok::<Carried<Hire>, Rejection>(
            a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended(),
        ),
{
    hide(<Hire as BoundedContext>::step);
    broadcast use group_context, group_walk;

    let given = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::given();
    let routed = Routed::<External, Internal>::External(
        a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::command(),
    );
    let ended = a_voucher_of_five_postings_and_a_fee_is_walked_by_hand::ended();
    lemma_carried_reacts::<Hire>(given, routed);
    let first = given.step(routed)->Ok_0;
    let thens = Hire::reaction(first.1->Some_0);
    // The writing, with each posting.
    let write = Routed::<External, Internal>::Internal(Internal::Write(VoucherId(3), Write));
    lemma_walk_through::<Hire>(first.0, write, 12);
    reveal_with_fuel(walked_for, 13);
    assert(carried(first.0, write) is Ok);
    lemma_link::<Hire>(begun(first), thens, 0);
    let written = linked_at(begun(first), thens, 0);
    // The fee, charged and posted.
    let charge = Routed::<External, Internal>::Internal(
        Internal::Charge(Charge { amount: Money(1) }),
    );
    lemma_walk_through::<Hire>(written.context, charge, 4);
    reveal_with_fuel(walked_for, 5);
    assert(carried(written.context, charge) is Ok);
    lemma_link::<Hire>(written, thens, 1);
    let done = carried(given, routed)->Ok_0;
    assert(done.happened =~= ended.happened);
    assert(done.outbox =~= ended.outbox);
    assert(done.later =~= ended.later);
    // The context, table by table: the voucher written, and the day book.
    assert(done.context.vouchers =~= ended.context.vouchers);
    assert(done.context.same_fields(ended.context));
    assert(done.context == ended.context);
}
```

## hidden: Hide `step` and use `group_context`, so a proof reads the arms of its own chain alone.

`lender.step(routed)` is read with every arm of `step`, one for each command of the context, so a
proof by hand that reads it grows with the context: measured on 26 November in a generated
context of 100 commands, such a proof took 1.6 s (4.2 s at worst), and in the tool hire two passed
the solver's limit. Write first, in every proof by hand of a command,

```rust
    hide(<Lender as BoundedContext>::step);
    broadcast use group_context;
```

so that it reads the arms of the commands of its chain alone, as every proof the block writes
does: `step` hidden, and the context's `group_context` used, whose lemmas give the arm of each
command where its command is the one (`lemma_step_accept_offer` gives `lender.step(routed)` for
`routed` an `AcceptOffer`); `trustbelt fmt` writes the import of `group_context`. A proof so
written costs about the same in a context of any size: 0.07 s in one of 20 commands, 0.22 s in one
of 120 and of 140.

## where: Where a proof stands in the crate: beside the block whose row names it.

In `verus!`, beside the block whose row names it after `proved by`: in a context in parts, in the
file of that part (the lender's `application/context.rs` and `loan/context.rs`), declared `pub`,
since the declaring block that calls it stands in another file. A helper lemma only that proof
uses stands beside it; what several share stands in a file of its own (the lender's
`invariants.rs`).

## argument: An argument by hand for a proof a block writes, where Verus does not find it.

Every other proof is written by a block, from what Verus finds alone: that what an arrow builds
keeps the invariant of its state (`command!`), that every event goes along a way of `may become`
and lowers `steps left` (`aggregate!`), and that the code of an operation stays inside its integer
(`value_objects!`). Where Verus does not find the argument (a product of two numbers, a quotient, a
helper that calls itself), a lemma by hand may give it, named after `proved by` beside what it
helps. The block still states the obligation and asserts it at the author's line, after it calls
the lemma, so a lemma can never prove less than the frame asks: it only gives Verus a fact.
Without `proved by`, nothing is called.

Each message of these obligations says first what the failure means where the block is wrong (an
arrow that can break the invariant, a way it does not go along), and then how the lemma is
written and named. Where the obligation is false, no lemma helps: Verus fails at the lemma or at
the assertion after it. Fix the block. A value of example data, an `initial` and a `refuses` take
no lemma, nor does transitivity of `may become`: `proved by` is not built there.

### places: Where `proved by` stands, the lemma's parameters, and where the block calls it.

- After an arrow of `command!`: `Narrowed { width: Metres }: Rented(bay) => Rented { .. }, proved
  by lemma_a_narrower_bay_covers_less,`. The lemma takes `(before: Bay, after: Bay)`, the
  aggregate before the event and after it; the block calls it in the proof that the event lands,
  where the decision gave the event from the arrow's state, before the assertion of the invariant.
- After a command of `handles`: `handles: Rent, Narrow, proved by lemma_a_narrower_bay_covers_less,
  Vacate,`. The lemma takes `(before: Bay, after: Bay)`; the block calls it in the proof that each
  event of that command goes along a way of `may become`, for every value of the state, before the
  assertion.
- After a row of `steps left`: `Rented(bay) => bay.width.area(bay.depth) + 1, proved by
  lemma_a_narrower_bay_covers_less,`. The lemma takes `(before: Bay, after: Bay)`; the block calls
  it in the proof that each event lowers the steps left, for the event of every command from the
  row's states, before the assertion.
- After what an operation gives, no comma: `fn times(self, length: Metres) -> Money proved by
  lemma_a_rate_times_a_length_stays_within { .. }`. The lemma takes `self` and each parameter as
  the operation reads them, a number as the `int` it holds: `(rate: int, length: int)`; the block
  calls it first in the operation's code, before the assertions at its operators.

The lemma's `ensures` is what Verus needs, in the words of the domain: an operation of a value as
a formula (`bay.width.spec_area(bay.depth)`), a state by its aggregate's path (`Bay::Rented(bay)`),
the number a value holds as `.0`, which a proof may read. A lemma after an arrow may require what
the decision makes true where it gives the event (Verus proves the call there); a lemma of
`handles` or `steps left` is called for every event it is about, so it requires nothing and states
what it gives as implications. One lemma may serve several places.

### arrow: A lemma of an arrow and of the steps left, from the tool hire.

From the tool hire:

```rust
/// A bay made no wider, as deep as before, covers no more; made narrower, at least a metre deep,
/// it covers less: the argument of the arrow of `Narrow`, of the way it goes along, and of the
/// steps left of a rented bay.
pub proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)
    ensures
        before matches Bay::Rented(was) ==> (after matches Bay::Rented(now) ==> (now.depth
            == was.depth && now.width <= was.width ==> now.width.spec_area(now.depth)
            <= was.width.spec_area(was.depth)) && (now.depth == was.depth && now.width < was.width
            && was.depth.spec_at_least_one() ==> now.width.spec_area(now.depth)
            < was.width.spec_area(was.depth))),
{
    if let (Bay::Rented(was), Bay::Rented(now)) = (before, after) {
        let (narrower, wide, deep) = (now.width.0 as int, was.width.0 as int, was.depth.0 as int);
        if narrower <= wide {
            lemma_product_within(narrower, deep, wide, deep);
        }
        if narrower < wide && deep >= 1 {
            assert(narrower * deep < wide * deep) by (nonlinear_arith)
                requires
                    narrower < wide,
                    deep >= 1,
            ;
        }
    }
}
```

### operation: A lemma of an operation, which counts in its integer.

From the tool hire:

```rust
proof fn lemma_a_rate_times_a_length_stays_within(rate: int, length: int)
    ensures
        0 <= rate && 1 <= length && rate <= Money::LIMIT.0 as int / length ==> rate * length
            <= Money::LIMIT.0 as int,
{
    let most = Money::LIMIT.0 as int;
    if 0 <= rate && 1 <= length && rate <= most / length {
        assert(rate * length <= most) by (nonlinear_arith)
            requires
                0 <= rate,
                1 <= length,
                rate <= most / length,
                0 <= most,
        ;
    }
}
```

## verus: What may stand in `verus!` by hand: a proof, a helper formula, the code of a formula.

The rule `blocks` lets three things stand there: a `proof fn`, a `spec fn` (a helper formula), and
an executable `fn` that is the code of a formula (its one `ensures` is `out == spec_f(a, ..)`). A
number written by hand outside a proof is refused there too (the rule `literals`), so a helper
that calls itself over a list ends at the empty list, which is no number: `ids =~=
Seq::<LoanId>::empty()`, not `ids.len() == 0`; a sum along a listed table calls the frame's
`sum_along` instead (`trustbelt docs proofs sum`). The rule `named` holds that each proof a block
names after `proved by` exists, and that each `proof fn` is named by a block or used by a proof a
block names (a `broadcast use` outside any function counts as used by everything in its file). It
holds a `spec fn` to one of two roles: a formula a block calls, directly, through another `spec
fn` or through the code of a formula, is a statement, which the document prints and which needs a
doc comment (the tool hire's invariant calls `belongs_and_is_paid`, which calls `is_member`); any
other is a tool of a proof or of the code of a formula, which the document does not print. A
`spec fn` neither calls nor uses is refused. The blocks write executable code of their own too,
each operation of `value_objects!` and the check of each fact, each tied to its formula by one
`ensures` that Verus proves; the closed set of blocks is about what is written by hand.

## sum: A sum along a listed table: a count that matches what its aggregates hold.

A count that matches what the aggregates of a listed table hold (`trustbelt docs blocks where`, a
limit many commands share) is a helper over the frame's `sum_along`, with the domain's measure of
one aggregate written as a closure. From the lender:

```rust
/// What the loans listed in `ids` owe, added up: the sum, along `ids`, of what each loan owes.
pub open spec fn outstanding_of(loans: Map<LoanId, Loan>, ids: Seq<LoanId>) -> int {
    sum_along(loans, ids, |loan: Loan| owed(loan))
}
```

A proof by hand carries it across a step with one lemma of the frame, given the table and the list
before the step, read from a steady context, and the same measure:

- A step that changes the aggregate under a stored key (`on`): `lemma_sum_along_changed(loans,
  opened, id, after, measure)` gives the sum less the measure before, plus the measure after.
- A step that creates an aggregate under a free key (`creates`), added at the end of the list:
  `lemma_sum_along_created(loans, opened, id, created, measure)` gives the sum along the list with
  the key, plus the measure of the new aggregate.
- A step that stores under a key the list does not hold: `lemma_sum_along_other(loans, keys, id,
  aggregate, measure)` gives the sum as it was.

The lender's repayment calls `lemma_sum_along_changed(lender.loans, lender.opened, id,
repaid.0.loans[id], |loan: Loan| owed(loan))`, and its acceptance `lemma_sum_along_created` for the
loan it opens; `trustbelt_domain::context` gives the four by name. A command that changes such a
table and issues nothing at once is proved by hand too (`proved by`), its step and one of these
lemmas: the block's proof of its one step does not know the measure.

## list: A helper over a list, in a context written out: give Verus the list as written.

Verus does not unfold a helper that calls itself over a list in a context a block writes out, so
the context after `refuses` that breaks such an invariant is told it keeps it. For a sum along a
listed table the frame gives the list as written: `broadcast use lemma_sum_along_one;` in `verus!`
beside the `bounded_context!` (the lender's `context.rs`), which says that a list of one key adds
up to the measure of its one aggregate. A helper of the domain's own that calls itself takes a
`broadcast proof fn` of its own that a list of one adds up to its one element
(`reveal_with_fuel(helper, 2)`), in a file apart: where the `broadcast use` shares a file with the
lemma or with the `value_objects!` it reads, Verus refuses it as `found a cyclic self-reference in
a definition`.

## crossing: Template: a crossing of a tie whose chain the block does not walk.

A tie's block proves a crossing whose chain in the left is a line of at most 8 commands; any other
is a lemma by hand named in the tie's `proofs`, `Finish proved by lemma_finishing_certifies;`. It
takes the pair, the key and the command, requires `both.sound()` and the command's facts true, and
ensures the frame's `faithful(both, ..)`: carried out in the pair, the command does to the left
what it does alone, changes the contexts after it by entries alone, and keeps every invariant
across. `T` is what follows the left in the whole, `F1: Finds<Members, T>` where the members stand
in it, and `courses_across_members(left)` the invariants across the block writes:

```rust
/// `Finish` in the pair: <what its chain does, and why each entry is admitted>.
pub proof fn lemma_finishing_certifies<T: Open, F1: Finds<Members, T>>(
    both: Both<Courses, T, CoursesTie<F1>>, id: SeatId, command: Finish,
)
    requires both.sound(), both.truthful(&Either::Left(External::Finish(id, command))),
    ensures faithful(both, External::Finish(id, command)),
{
    hide(<Courses as BoundedContext>::step);
    broadcast use group_context;
    let routed = Routed::<External, Internal>::External(External::Finish(id, command));
    assert(both.step(routed_left::<Courses, T>(routed)) == step_left(both, routed));
    lemma_handled_in::<SeatId, Finish, DomainEvent>(both.left.seats, id, command);
    // Each command issued at once in the left, `next`, from the context `before` it follows:
    lemma_one_command_follows::<Courses>(before, routed, next);
    lemma_left_command_follows::<Courses, T, CoursesTie<F1>>(put_left(both, before), routed, next);
    // The command whose event crosses, with `entry` into the members:
    lemma_left_crosses::<Courses, T, CoursesTie<F1>>(put_left(both, before), routed, F1::internal(entry));
    F1::part_sound(both.right); F1::entry_lifts(both.right, entry); F1::enters(both.right, entry);
    F1::part(both.right).entered(entry);
    lemma_issued_one::<T>(both.right, F1::internal(entry));
    lemma_members_keeps_courses_across(after);
    F1::kept_by_entry(both.right, F1::internal(entry), courses_across_members(after));
}
```

| Lemma of the frame | What it gives |
|---|---|
| `lemma_left_command_follows` | a command of the left issued at once, carried in the pair as alone |
| `lemma_left_crosses`, `lemma_left_crosses_all` | an event of the left with what it issues into the contexts after it |
| `lemma_issued_one`, `lemma_issued_then` | an entry, and entries one after another, issued into `T` |
| `F1::kept_by_entry` | what every entry of the context found keeps, an entry keeps in `T` |
| `lemma_left_runs_calm_kept`, `lemma_chain_keeps` | a chain that stays in its context, step by step |

## other: Template: a command of a context after the left, proved by hand for an invariant across.

The block proves each command and entry of a context after the left with what Verus finds alone.
Where one needs an argument, name its lemma in the tie's `proofs`, `Members::Join proved by
lemma_joining_keeps_the_bookings;`: it takes the left as it stands, the other context, the key and
the command, and ensures that the command, carried out whole, keeps the invariants across:

```rust
/// `Join` keeps what holds across with the bookings: <why>.
pub proof fn lemma_joining_keeps_the_bookings(left: Bookings, right: Members, id: MemberId, command: Join)
    requires
        right.sound(),
        bookings_across_members(left)(right),
        right.truthful(&members::External::Join(id, command)),
    ensures
        carried(right, Routed::External(members::External::Join(id, command))) matches Ok(done)
            ==> bookings_across_members(left)(done.context),
{
    hide(<Members as BoundedContext>::step);
    broadcast use members::group_context;
    let routed = Routed::<members::External, members::Internal>::External(members::External::Join(id, command));
    lemma_created_in::<MemberId, Join, members::DomainEvent>(right.members, id, command);
    lemma_quiet_command::<Members>(right, routed);
}
```

An entry is the same, with `Routed::Internal(..)` and `right.admits(..)` in place of the fact.

## theorem: Template: a theorem of the whole, written by hand and named in `theorems`.

A theorem says what the ties give together, in the crate of the `joins`, named in `theorems {
lemma_.., }`. The whole is pairs: `whole.left` is the first context, `whole.right.left` the second,
and the last is `whole.right.right..` to its end. A whole that is sound holds every invariant of
each context and every invariant across, so a theorem over one often needs no body; one over every
history calls the lemma the `joins` writes, `<name>_every_history_reaches_a_sound_context`:

```rust
/// What the two ties say together of the whole.
pub proof fn lemma_a_member_collecting_on_a_seat_is_rewarded(whole: Hire, booking: BookingId, seat: SeatId)
    requires
        whole.sound(),
        whole.left.bookings.contains_key(booking),
        whole.left.bookings[booking] is Collected,
    ensures
        whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
{
}

/// Every history that leaves a booking collected leaves its member rewarded.
pub proof fn lemma_every_history_rewards(history: Seq<<Hire as BoundedContext>::External>, booking: BookingId)
    requires
        reached::<Hire>(history) matches Some(whole) && whole.left.bookings.contains_key(booking)
            && whole.left.bookings[booking] is Collected,
    ensures
        reached::<Hire>(history) matches Some(whole)
            && whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,
{
    hire_every_history_reaches_a_sound_context(history);
}
```

The document of the joined crate prints each theorem with its `requires` and `ensures`, and each
helper formula it calls with its body.
