<!-- The tool carries this page and prints it a heading at a time, with a page for each block, each
field and each form, which it writes from the blocks' own reference: `trustbelt docs blocks`. -->

# blocks: The five blocks a domain is written in: each block, its fields and every form.

A domain crate is written in five blocks, and by hand only in a few proofs and helper formulas
inside `verus!` (`trustbelt docs proofs verus`). Each block writes the implementations of the
frame's traits, and Verus proves them. A block's pages show it whole, its head and each field in
order with what it decides, and every other form, each one the block's own macro expands. Read
them before you write a block, and do not guess a form from Rust: a block reads like Rust and is
not Rust.

## where: Where each rule of the business is written: a state, the context, a fact, a count, a list.

- **Of what one state holds** (an open order has a line): the `invariant` of that state, with a
  value it refuses (`refuses`).
- **Across aggregates** (a paid order has its parcel, one open loan per person): an invariant of
  the context (`invariants`), with a context it refuses. A command whose chain could break it is
  rejected by its own decision, with an error of its own: nothing after the first step rejects a
  command, so the first link carries the fact the later one needs and rejects on it (the lender's
  `AcceptOffer` and `BookRoom`, `BookFull`), or an invariant holds what the later link needs.
- **What a command must know of other aggregates before it decides** (the applicant has no open
  loan): a field of the command declared `from facts` (`card_use: CardUse from facts`), and a fact
  that holds it true (`facts:` and an equality that says what it equals, `(command.card_use ==
  CardUse::Taken) == members.any(..)`; `facts: none` on a command that needs none, which a field
  `from facts` refuses). The application reads it from the context, the unit of work checks it
  against the tables and turns the command away when it is false; the rule itself is still an
  invariant, since nothing finds a fact left `none` where no field says so. Of each element of a
  list the command carries, against a table: `command.members.all(|member: MemberId| match
  members.get(member) { .. })` (the tool hire's `Accredit`); where no form says it, a question
  written by hand, `spec_joined(members, command)`, a `spec fn` with a doc comment and its code
  over `&Table` (`Enrol`).
- **A limit many commands share** (a capacity, a balance, a quota): a count held by one aggregate,
  which a command issued `now` adds to. The first link of its chain carries the fact that the
  count has room and rejects past the limit with an error of its own (the lender's book,
  `BookRoom`, `BookFull`); that the count matches what the other aggregates hold is an invariant
  of the context, through a helper over a listed table, the frame's `sum_along` of the domain's
  measure (the lender's `outstanding_of`), carried across a step by the frame's
  `lemma_sum_along_changed` and `lemma_sum_along_created`, and read in a context written out
  through `broadcast use lemma_sum_along_one;` (`trustbelt docs proofs sum`).
- **An element taken off a list, or another put in its place** (the line of this item off the
  order): a condition, not a place, since a list has none: `without` and `replacing` in a
  decision's event (`rack.tools.without(|held: Tool| held.id == command.tool)`); what `all` says of
  every element holds across them by the frame's lemmas, and of a replacement where the decision
  holds it of what replaces (`trustbelt docs blocks command without`).

## defaults: Nothing is by default: every field is written, in its order, and nothing twice.

A field left out is refused with its name, what it decides and an example. A field whose page
names `none` writes `<field>: none,` where it holds nothing, and one whose page says it is written
only in some case is written in that case alone. What follows from another line is not written,
and is refused with what to do where it is.

A part of a bounded context writes only the fields it holds something in, in the order of the
declaring block, and never `<field>: none`: where no block of the context holds anything in a
field, the block that declares it writes `<field>: none,` once (`trustbelt docs blocks part`).
