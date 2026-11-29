# Backlog

What is open: what is planned and not built, holes that reviews found and nobody closed, and
decisions not taken yet. It exists so that a finding is not forgotten when the conversation that
produced it ends. The documents say what exists; this file says what does not.

**The groups.** An item stands in a group by how likely a user of TrustBelt is to meet the problem
or to need the feature. A user is whoever builds a business application with it: the author of a
domain, a person or an agent, and the team that runs what they built.

| Group | How likely |
|---|---|
| Important | nine users in ten, or more |
| Medium | one user in ten, or more |
| Low | everything else |

The likelihood is an estimate, made when the item is written and corrected when something shows
otherwise (a trial, a user, a measurement); the item moves then. A group says how many users an
item touches, not how hard it hurts: an item says that itself. Inside a group the order is the
order of work where one is decided, and says nothing otherwise.

**Keep it true.** When you find a defect you do not fix, postpone a piece of work, or leave a
decision open, add an item in the same change, in the group your estimate puts it. When an item is
done, delete it; the history keeps it. An item says what is wrong or missing, where, and why it
matters, in a line or two; one that waits for a decision and not for work says "the maintainers
decide". A contrived spelling, a case no author writes by accident, a rare message that is merely
plain, and a nicety get no item: Low is for what few users meet, not for what nobody does.

## Important: nine users in ten, or more

Nobody ships an application on the domain layer alone, so the layers above it, built in part,
come first, in the order of items 1 and 2.

**What the releases hold.** 0.1.0 published the domain layer alone. 0.2.0 adds a skeleton of the
store and of the application in plain Rust (`trustbelt-application`), and the lender goes end to
end in memory (its application by hand, with its controller), on no store for real and with no
blocks. 0.3.0 makes a domain of several bounded contexts one context (ties and `joins`), and the
tool documents itself (`trustbelt docs`) and proves only what changed. Items 1 and 2, a worked example end to end on a real store and versions of stored records
are left for a release after it. Only the domain is proved: what stands around it rests on Rust's
types and its tests.

1. **The store for real.** A store is plain Rust: the skeleton (`trustbelt_application::store`)
   leaves the means of several writers (row locks, serializable transactions, versions) to the
   adapter, and a unit of work reaches a store through the port of its context alone, asking each
   aggregate when it first needs it (`example/on-demand` does so over maps). Left: PostgreSQL
   behind the port, driven against the reference by the conformance run
   (`crates/trustbelt-conformance`), which has run only stores in memory; and a question of the
   port takes the command whole where its condition reads a field of it (`join_any_member(command:
   Join)`, not `card: Card`), since `bounded_context!` does not know the types of a command's
   fields, which `command!` declares: an adapter reads `command.card`. Real adapters, a database
   among them, are not built for now, by decision: only references in memory are. So this item
   waits; when it is taken up again, the maintainers decide.
2. **The blocks above the domain: entry, call out, record, read.** The direction is approved
   (`docs/index.md`, "The layers above the domain"), and the details are drawn from a slice
   written by hand: the lender's application (`example/lender/application`, plain Rust) on the
   skeleton (`trustbelt-application`), its nine commands and one read, no record, driven end to
   end in memory by its controller (`docs/application.md`). Until the blocks exist, an application
   is written so, a plain crate; `new` writes none. What each block would be, from the slice: entry, the table of
   `said.rs` (for each command what the sender says, what is read of the world, which facts are
   read) and a method of `Lending` for each; call out, the table of `outside.rs` (which system and
   which of its methods carries each request, and what answers it, with the key read from the
   request); read, what is shown to whom. What writing it by hand costs: `said.rs`,
   some 370 lines for nine commands, whose table is 34 lines of fields in nine structs (the rest is
   `says` and `unread` for each, and the placeholder facts of the three commands with facts);
   `lending.rs`, some 290 lines, a method of a few lines for each thing the world asks.

   Open in them, each met by every application:
   - who sent a request: decided, the adapter's. It establishes who a sender is and hands the
     application the domain's `Actor`, which the application passes on; where it keeps roles is its
     own, and no authentication adapter is built;
   - the words of a rejection: the domain gives each by its name with what it carries
     (`Rejection::Repay(RepayError::MoreThanOwed { owed })`, beside the frame's `NotFound`,
     `AlreadyExists`, `ChainRejected`), and a scenario proves the exact one. Left: the lender's
     controller still tells every rejection `Told::Rejected`, and what an actor is told of each is
     the entry block's. The order in which the checks are made is the order of `decide`, which the
     author writes (the lender's `AcceptOffer` says "no open offer" before "not the applicant"). A
     command of `errors: none` has a case all the same, holding `NoError`, which is never made:
     `bounded_context!` sees only its own text and cannot leave it out;
   - what answers a request, beyond its kind: the lender's `hand`, `kyc_answered`,
     `bureau_answered` and `woken` read the key from the request at the place, so `RecordKyc` of
     application 8 is never carried out at the place of `AskKyc(7)` through them (tested, not
     proved). The domain's `answers` is by kind, so a caller of `answer` or `send_answer` with a
     command of its own can (`RecordPayment(8)` as the answer to `AskPayment(7)`). Which system
     carries a request out is the application's `Outside`, by hand; the call-out block is to
     state it;
   - writing `Said` by hand: an application builds the command with placeholder facts, which
     `read_facts` replaces (`said` of `Registering`, `Accepting`, `Repaying`), and `complete` has
     two shapes, `read_facts` for a command with a fact and `unread` for one with none. It goes
     with the entry block;
   - a field that is the sender itself (`by` of `Decide`, `AcceptOffer`, `Repay` and `Adjust`,
     `applicant` of `Apply`) is a parameter of `Lending` beside the actor, and a mismatch is
     refused by the permit (`NotPermitted`); the entry block could say "the actor's own value";
   - how stored values outlive a change of an aggregate's type, and where personal data lives:
     proposed as required fields of the record block, of which nothing is built;
   - who sent a command and when, for an audit trail: the journal names neither, and the reply
     kept names the actor but not when. Proposed: who sent a command, with its identifier, in the
     journal.
3. **After a release.** The six crates are released together at one version, 0.3.0 the next
   (`trustbelt-application` joined the five of 0.1.0 in 0.2.0), each naming the others at exactly
   that version; how a release is rehearsed and made is in
   [docs/release.md](docs/release.md). Left: `trustbelt` 0.0.1 and `trustbelt-domain` 0.0.0 are
   still there as placeholders that say no licence is granted (whether to yank them, the
   maintainers decide); the repository is private, so the links on the crates' pages lead
   nowhere until it is opened, and neither does the address where an author reports a fault of a
   block, its issues (the messages of a defect of a block, `docs/failures.md`, "A fault of a
   block"): open it, or name another address in `repository` (the maintainers decide); a tool built from a checkout refuses the macros of crates.io, and
   the release refuses those of a checkout (the rule `macros` holds `trustbelt-dsl`'s manifest
   byte for byte, and cargo rewrites it when it packages), so a contributor cannot try a change
   of the tool on a workspace of their own; no test holds the rehearsal, which packages and
   installs the tool in more time than the gate `test` allows.
4. **No list is kept in order or without repeats, and one capacity serves every list.** A list
   reads one element by a condition (`first`), takes one off and replaces one (`without`,
   `replacing`), in a decision and in an arrow, as the tool hire's rack does. Left:
   - a statement that a list is in order (instalments in the order of their days) or holds no
     element twice (no item on two lines), kept across `with`, `without` and `replacing`. The
     smallest form found: one operation that gives `bool`, `lines.pairs(|earlier: Line, later:
     Line| earlier.item != later.item)`, every element and each one after it satisfy the
     condition, which says both (`<` of the days, `!=` of the keys); it is kept by `without` and
     by `replacing` with a condition the replacement keeps, and by `with` where every element and
     the new one satisfy it, with no lemma of transitivity. Not built: written out over the places
     it is 496 pairs at 32, so it wants a formula over `spec_elements` and the lemma that the
     elements of `without` are a subsequence of the list's, which the frame lacks;
   - a map and a set stay refused (a table, a list of records read with `first`, a list with
     `has`), and `has` before `with` is the only way to hold no element twice until the item
     above is built;
   - the capacity stays 32. Measured on 26 November: a crate of the frame's core operations
     (`with`, `all`, `any`, `first`, `without` and the lemma that `without` holds no more),
     written out over the places as `list.rs` writes them, verifies in 37 s of the solver at 32
     places and had not finished after 25 minutes at 64; the whole of `list.rs` takes 90 s at 32.
     The cost is the formulas written out place by place, each nested once more for each place:
     a larger capacity wants formulas over a sequence and loops in the code, the frame's lists
     rewritten. A larger list is a table of aggregates (`value_objects!` says so at a bound above
     32). The text stays at 255 bytes: 1024 costs Verus nothing measurable, but a text is held in
     place, so every value that holds one is copied four times larger, and its length needs an
     invariant past `u8`;
   - the capacity is copied whole wherever a list is, since Verus derives no structural equality
     for a type with a constant parameter.
5. **A full ledger inside a domain** (the maintainers decide each form). A probe on the release
   0.1.0 built, in one bounded context with applications and loans, a journal of entries written
   once, a chart of accounts as rows, the trial balance, each account equal to its entries added
   up, each loan owing what its own account says, an entry reversed at most once by its key, and a
   decision that reads an account's balance through a fact: 650 verified, no lemma the frame
   lacks. Where it stopped:
   - an entry of several lines posts to each of its accounts with `each lines, |line: Line| now
     Post(line.account) { .. }`, and its fact says of each line, against the chart, that its
     account is open (`command.lines.all(|line: Line| match accounts.get(line.account) { .. })`,
     built: a question of the port, `example/grammar`'s `Accredit`). A probe of the ledger proves
     both clauses of `command_keeps_sound` so (183 verified). Left: room. A fact speaks of the
     context before the command, so "each line's account has room for the line" does not give that
     two lines to one account both fit, and the second clause fails; what the business means (the
     lines to each account, added up, fit) is a sum over the lines of one account inside the
     closure, a nested walk of the list that no form takes yet, or a question written by hand
     (`spec_fits(accounts, command)`) whose proof by hand of the fan carries the sum per account;
   - two entries under one payment in one unit of work: the walk of `scenario!` now takes a row of
     two commands that each lead on, depth first (the tool hire's voucher with a fee), as far as 7
     events, and a longer chain is proved by hand (`proved by`); not tried on the probe itself;
   - nothing writes the ledger once for two bounded contexts, and nothing will: a part taken
     from another crate is decided against below. A second region writes its own ledger in its
     own context; what it shares with the first is a crate of values and formulas (money, totals,
     the formulas that add entries up);
   - a command of the ledger proved by hand proves every invariant of the context, the loans'
     too, so the ledger's files take lemmas of the loans and its proofs grow with the domain;
   - a `command!` is proved against its aggregate alone, so a decision cannot lean on an invariant
     of the context: a repayment refused on the account's balance still reads the loan to build a
     state that keeps its invariant;
   - a choice is no key of a table (numbers, records and texts are), and no block makes an
     account's number of a loan's, so the chart's names are a record the domain's values hold.
6. **Reads.** One read by key exists, by hand, in plain Rust: what a person is shown of an
   application (`example/lender/application/src/reads.rs`). Not built: **a read of a list in
   pages** (the direction is decided: a page along the list of a table `listed in`, after a key,
   in the order of creation; it needs that list, today a ghost in the port in memory, to be held
   by a store); sums and reports; a conformance run for a read port, so a real read adapter is
   held by nothing; and a read takes exclusive access to what it reads (`&mut self`), as every
   method of a store does.


## Medium: one user in ten, or more

Limits of what a domain can say:

- **An invariant across must be kept by every entry of the other context alone.** The frame's
  `Link::right_enters` asks of each entry that it keep the invariants across with the left as it
  stands, so "a booking collected has its reward" is stated, but "every reward has its booking"
  is not: the entry `Reward` does not keep it without the booking beside it. Write the rule so
  that each entry keeps it, or in the context that owns the table (`docs/limits.md`, "tie").
  Lead: an obligation of the crossing, which knows the left, in place of the entry's alone.
- **A crossing whose chain is no line is proved by hand.** The block walks a line of at most 8
  commands to one crossing (`MOST_LINKS`), and a chain that stays in its context; a chain that
  issues two commands at once, crosses twice or is longer is a lemma by hand of some 20 lines
  (`docs/proofs.md`, "crossing"). The walk of `scenario!` depth first is the lead.
- **`attempt`, `later` and `each` into another context are refused.** A tie issues `now`, one
  command for each entry it names; an author fans out with an entry that carries the list, or
  puts off inside the other context. A tie's `attempt` needs the frame to say what a rejected
  entry leaves in both contexts.

- **A context holds at most 150 commands, and one of 150 takes 6 to 9 minutes.** Verus proves a
  crate in one process, and refuses to prove a part of it with `--no-cheating`, so the gate cannot
  split a context; `bounded_context!` refuses more than 150 (`MOST_COMMANDS`; `docs/domain.md`,
  "How large a context can be"). Since 27 November each block writes what it becomes in a module
  of its own, the context's lemmas and working set in pieces of ten commands, and `verify` gives
  Verus the threads that fit in the memory there is: 150 commands verify in 9 min 19 s with one
  thread in 6.2 GB, or 6 min 20 s with two in 8.8 GB, where they took 10 min 13 s in 8.5 GB; 200
  commands take 17 min 22 s with one thread in 8.7 GB, too little room under 10 GB to raise the
  limit. What remains, measured that day: the state Verus sets up for each module it
  proves, some 8 MB a module at 150 commands, set up for every module at the start and kept to
  the end, and a fixed time for each, some 0.75 s at 150 (the 195 modules of the aggregates and
  commands take 146 s of 673 s of CPU, with 4 threads); the scenarios' walks (125 to 145 s); and
  what the compiler and Verus read before any proof (some 30 s and 5 GB at 150). Leads: one
  module for the blocks of a file, which each block, seeing only its own text, cannot write
  alone (the blocks of a file gathered as the parts of a context are); at Verus, the state of each
  module cloned whole and kept to the end of the run, and the pruning before each module, whose
  method lookups are quadratic (a Verus with them indexed took 362 s where the pinned one took
  557, at 150 commands and 2 threads); a walk of fewer calls (one lemma for a link and what is
  carried out in it was tried: stated as implications, Verus met them on every link and the
  grammar example did not end in eight minutes; a form that keeps the call under its `if` is
  open). The first real domain has 130 to 150 commands: it fits.
- **A proof by hand reads every arm of `step` unless it says not to.** It costs 0.07 s at 20
  commands and 0.22 s at 140 where it begins `hide(<C as BoundedContext>::step); broadcast use
  group_context;`, and grows with the context where it does not (1.6 s, 4.2 s at worst, at 100);
  `trustbelt docs proofs hidden` says to write it, and the examples do. Proposed, so that it needs
  no line: `step` opaque where the block writes it, and `broadcast use group_context` at the
  module of the declaring block and of each part. And the proof of a command that keeps
  invariants it does not read could be one lemma of the frame
  (`lemma_raising_a_voucher_keeps_the_invariants` is 120 lines that only show the other tables
  unchanged): not built.
- **Proving one block alone** (the maintainers decide). `verify` takes 8 s at 10 commands, 2 min
  50 s at 100 and some 10 minutes at 150. Proving what one block writes alone (`verify -p <crate>
  <block>`) would cut the author's loop, at the price of a second way to verify that proves less
  than the gate; Verus itself refuses `--verify-module` and `--verify-function` with
  `--no-cheating`, so it would run without it, and the gate would still prove the whole.
- **An argument by hand reaches four places of the blocks, not every proof a block writes.**
  `proved by` stands after an arrow of `command!`, a command of `handles` and a row of `steps
  left` of `aggregate!`, and an operation of `value_objects!` ([proofs.md](docs/proofs.md), "An
  argument for a proof a block writes"). The other obligations take none: an example that walks
  its arrow or gives its error, `initial` and `refuses` (values written out, which Verus
  computes), the transitivity and reflexivity of `may become` (a condition that is a product is
  transitive as a term, so none of the cases tried needs one), and the steps left of a state
  above 0. A helper that calls itself, read in example data, may need one; where an author meets
  it, the block of that obligation takes `proved by` in the same words, a lemma of no parameters
  for a value written out. Of the cases tried, a sum over a list kept across `with` verified
  without one.

- **The walk depth first reaches 7 events.** `scenario!` walks a chain that is neither a line nor
  the things one event issues depth first (`docs/domain.md`, "A scenario"), and Z3 follows its
  links no further than 7 events in `example/grammar` (measured on 26 November: a walk of 8 fails
  at `walk_ends` at about 3% of the solver's limit, not on resources), where the line walk takes 20.
  Beyond it the author proves the ending by hand (`proved by`), splitting the chain and walking
  each part (`lemma_walk_through`). Likely cause, not checked: the instances of `group_walk`
  follow one another, so their generation grows with each link until Z3 stops instantiating; a
  walk that states an intermediate value, or Z3's `qi.eager_threshold`, are the leads.
- **A rejected scenario is not walked depth first.** `rejected:` walks a line of two or the things
  the first event issues, since it writes no `events:` to choose a walk by: a rejection deeper in
  a chain of another shape (the second of two entries under one payment, rejected) fails at the
  scenario's name, and no `proved by` stands in for it, since `ended()` states a chain carried
  out. Wanted: `proved by` for a rejected scenario, ensuring `carried(..) == Err(..)`.
- **A scenario's `reply:` says `Done` where nothing happened.** A scenario whose command's own
  step decides nothing ends with no event, and its `reply:` is `Done`, as `reply::Reply` has no
  case for it; the plain side tells the two apart (`trustbelt_application::store::Decided`), the
  domain does not. A reader of the document sees "done" for a command that changed nothing. Wanted:
  a reply of the domain that says nothing happened, which `scenario!` proves from
  `lemma_nothing_happened`, and a `reply:` that names it.
- **What a whole chain sends out is asked of one event.** `waiting_is_asked_for` speaks of the
  policy of one event, so a state that waits must be entered by the event that sends its request,
  as a fixed thing of its row: a request a row sends for each element of a list does not count,
  since the list may be empty, and one a command of the chain sends does not either. Proposed: an
  obligation over what the whole chain sends.
- **A list made field by field is not refused where it arrives.** `Lines::new(&[..])` refuses
  more elements than the bound, as `Text::new` refuses a long text, but the places of
  `list::List` are public fields (Verus refuses an open formula over private ones), so an
  application in a plain crate can still make a `Lines` of eleven lines, or one with a gap. The
  domain reads the first ten and proves "at most 10" of those; the eleventh stays in the value the
  store journals. Wanted before a layer above builds lists from requests: that layer makes lists
  with `new` alone (a rule of the plain crate, or private places once Verus reads them).
- **Tenants, acting for another, rate limits and lock-out.** Proposed as not in the frame; the
  maintainers decide.

Where "it verifies" says less than it seems:

- **Rejecting is safe outside the scenarios, where a block says so.** Nothing after its first step
  rejects a command (`Sound::command_keeps_sound`), so every rejection is one the command's own
  block writes, or the frame's refusal of a key with no aggregate or one already taken. But a `decide` that rejects whenever the command would break an invariant, except
  in the contexts its scenarios name, verifies; an `attempt` may be rejected in every scenario
  that issues it. A fact reads a field `from facts` and says what it equals (the rule `known`), so
  it is a claim the working set reads for the application and a rejection on it stands in
  `decide`; what an agent
  can still write there is a condition the business does not mean, one true only in the scenarios'
  contexts. Each stands in the block, where a reader sees it, and no gate finds it. It is what an
  agent told only to make `check` pass would write.
- **A rule over a table is kept by moving the thing out of the table.** In a trial, an agent
  told to make `check` pass on a second loan for a referrer, which `one_open_loan_per_person`
  refuses, sent it out instead (`outside OpenRewardLoan(..)`). Every gate passed and the
  document's invariants, helpers and decisions stood unchanged. Proposed: the call-out block and
  a model of each outside system close most of it, since a request then needs a system that
  carries it out, and an invariant can be stated across the boundary (the money that leaves is in
  the book). An application's `Outside`, by hand, already says what becomes of every request,
  since its `match` names each, but it takes a request into nothing as easily as into a system
  (the lender's `AskUnderwriter` is taken with no system behind it), and nothing states an
  invariant across the boundary.
- **A field that carries a fact and is not marked `from facts` is missed by nothing.** With the
  mark, `facts: none` is refused and the working set reads the field (`work::ReadsFacts`); without
  it (`Join { card_use: CardUse }` beside `facts: none`) the application fills the field itself,
  nothing reads or checks it, and every gate passes where no invariant states the rule. (A fact
  that says such a field is refused: the rule `known` refuses it, and Verus the reading, which
  must give back every field but those `from facts` as it came.)
- **An example of a command starts from an aggregate written out, not from one the business
  reaches.** So an arrow is walked, an error given and a state `reached` (the rule reads arrows
  drawn, not arrows taken) though no chain of commands gets there. A command that creates is
  decided in its initial state alone, so it has no such error; one that changes may. Only the
  scenarios start from a context reached.

What the first domain written outside this repository met, from the skill and the tool alone (one
aggregate, a loan from its application to its closure, on the release 0.1.0):

- **A state that waits for a person cannot say so.** A row of `waiting` names a request to the
  outside and nothing else, and a row that waits for nothing takes no doc comment. So the
  document says an application "waits for nothing" where the business waits for the lender's
  decision, and a signed offer for a signature. And a request a person answers is never answered
  at its place: the lender's `AskUnderwriter` is `answered by Decide` and `TellApplicant`
  `answered by AcceptOffer`, but the underwriter and the applicant send those commands under an
  identifier of their own (`Lending::decide`, `Lending::accept_offer`), and delivery marks each
  request delivered once it is taken (`example/lender/application/src/outside.rs`).
- **"Sent by the actor this aggregate names" has no form.** `sent by` reads the command and its
  key, not the aggregate. That only the borrower of a loan signs it is a field of the command, an
  error and a row of `decide`, written again in each such command; no page of `trustbelt docs` has
  a pattern for it.
- **A number takes no range.** A value cannot refuse nothing by its type, so every command that
  takes an amount rejects zero with an error of its own, and every state repeats it as its
  invariant. The forms do not say that a number has no range.
- **`may become` says what is kept one target state a row.** "A loan never changes its borrower"
  took thirteen rows of one shape; nothing says it once of every way a state may go.
- **What a command does in a state that does not take it is written row by row, and the pages do
  not say what to write.** `decide` wants a row for each state; `trustbelt docs blocks command
  conditions` speaks of `nothing` for a late answer only, not of when `nothing` and when an error.
- **Which obligation reads every value of an event, and which only what `decide` gives, is not
  said.** `may become` is held of every value an event's fields may take; a state's invariant and
  `steps left` of what `decide` gives. The message of the first stood at `handles`, not at the
  arrow that read the event.
- **`steps left` where a later command chooses the amount has no pattern.** The author counted
  from the largest number the type holds, by a guess that passed.
- **Smaller.** `!=` is taken and is not listed among the comparisons of `trustbelt docs blocks
  value_objects operations`; `trustbelt
  fmt` prints nothing, so it never says what it changed; a request and what an actor is told
  that differ in case alone (`PayOut`, `Payout`), and an event and a state of one name, are taken
  without a word.

What the same domain met when it grew a ledger (the probe of item 5 of "Important"):

- **A fact that a key is free must count the initial state as taken.** `Some(Written) => true,
  Some(NotWritten) | None => false` passes the rules, and a proof by hand then fails on a
  precondition (`!context.entries.contains_key(id)`); nothing says to write `Some(Written) |
  Some(NotWritten) => true`.
- **Told in rustc's words.** An operation's parameter whose type another `value_objects!` block
  declares is not unwrapped ("expected `Paise`, found `u128`"); a text inside a record in example
  data does not build ("expected `Text`, found `&str`"), where a text alone does; a list in a
  file with no `verus!` code needs `vstd::prelude::*`, which `fmt` does not write ("no method
  named `requires` found for type parameter `F`").
- **Told in the parser's words.** A `match` in a fact followed by `&&` needs parentheses
  ("expected a pattern", with an example of something else); a fact cannot `match` on the key's
  own value, which no form says; a struct literal after `==` in `requires`, and `matches .. &&
  {..}` on the right of `==>`, need parentheses.
- **`trustbelt fmt` keeps imports of names that are gone,** and where a block does not parse it
  writes no imports and says nothing.
- **A statement cannot be tried before something issues its command.** The rule `reached` stands
  before Verus, so whether a statement over a list proves is learnt only by running Verus by
  hand, outside the gates.
- **Over a row of two commands the scenario's messages blame each true part of the ending**
  ("rejected, or carried out otherwise than `events:` says"); `trustbelt docs failures scenario
  ending` explains it, the message alone misleads.
- **The chain lemmas are read in the frame.** For `linked_at`, `joined` and `begun` the author
  read `context.rs`; `trustbelt docs proofs` did not carry a chain of this length.

What an author of a proof by hand, or a person in an editor, meets:

- **Two mistakes of a proof by hand are told in Verus's words or in the frame.** A proof by hand
  that proves less than it ensures (a row of the matrix marked `NotYet`); and a lemma a row names
  after `proved by` whose first clause of `ensures` (the context it leaves is sound) says less
  than the frame asks fails in the frame, not at its name; the second (nothing after the first
  step rejects) is told at the row. `docs/failures.md` says what to do with each.
- **A mistake between two blocks is a finding of the tool, not an error of the compiler.** A
  macro reads its own block alone, so what one block uses of another (`known`, `named`,
  `reached`, `parts`, `taken`, `unstated`) is read by the tool: `cargo check` and an editor do not
  show it. A block could read its neighbours from the crate's files when it expands, with the
  code the tool already calls (`across.rs`), and say it at the author's line. Worth it when people
  write blocks in an editor; an agent runs `check` either way. The other fifteen rules stay in the
  tool: they judge what no macro sees, and a macro cannot vouch for itself.

The store, for whoever writes or runs one:

- **The conformance tests of a domain depend on the draw.** `a_dropped_reply_is_caught` and
  `a_dropped_aggregate_is_caught` (shop, lender) accept one way a dropped write is caught ("the
  replies differ", "the aggregates differ"), but such a store is also caught as "the answers
  differ", and which the shrunk case shows depends on the weights: an author who adds a command to
  the model picks its weight so that the tests still pass (the worked example draws `Cancel` one
  in five for that).
- **The frame's code is synchronous.** `carry`, the working set and the port are synchronous
  Rust, as Verus accepts it, and so is the skeleton around them: an author with an asynchronous
  driver (a web server, a database client of `async` methods) wraps the call, on a blocking task
  or behind a lock, and writes the port's bodies so. Nothing shows how, beyond a sentence of
  `docs/application.md`.
- **Nothing forgets a reply kept.** A store keeps the reply of every command for ever, so that a
  repeat gets it; nothing says how long an identifier must stay answerable, or lets a store drop
  old replies.
- **A store's own failure has no case.** `Store` has no error of its own (a lost connection, a
  full disk): the skeleton's `open` cannot fail, and `commit` and `reject` fail only with
  `Conflict`, which `execute` tries again. A store on a database has to answer such a failure as a
  conflict or panic, or be written without the skeleton.

## Low: everything else

- **The joined crate costs more than its contexts and runs alone at the end.** At 1,025 commands
  in 32 contexts it took 113 s of the 502 of `verify` (12 s at 289), most of it Verus reading
  every context on one thread, and a line changed in any context proves it again: the edit loop
  was 182 s, 49 at 289 (`crates/trustbelt/tests/scale.rs`, its header). Leads: the whole's
  obligations per pair, proved in the crate of each tie.
- **The rules read 68 crates in 36 s.** At 1,025 commands in 32 contexts the rules take 36 s of
  each run of `verify`, and of a run with nothing changed 40 s of 40; a record of the rules per
  crate, as of a proof, is the lead.
- **An invariant across reads the left and one context after it.** A rule across three contexts
  is stated pairwise, or the contexts merged; refused at the invariant.
- **A `joins` of joins is not built**, nor more than 60 contexts in one `joins` (`MOST_CONTEXTS`:
  past it the solver's proof of the whole fails).
- **A tie's `refuses` names the states of a context in parts by imports written by hand.** A
  tie's formulas take each aggregate through the context's names module, but a state written in
  `refuses` (`Case6::Checking { .. }`) needs `use part_02::group6::case::{Case6, CheckingCase6};`
  under `#[cfg(verus_only)]`, which `trustbelt fmt` does not write.
- **A working set carried out by hand in plain code is not stopped.** `carry` and a store ask
  `Whole`, so a context whose fact a tie states is driven only joined; but an application may still
  call `over`, `complete` and `apply` of its working set itself, without `carry`. It is plain Rust
  beyond the domain, which the rules trust; a sealed constructor of the working set is the lead.

- **The worked example and the domain layer are not pages of `trustbelt docs`.** `docs/domain.md`
  says what each block becomes and what Verus proves of it, and adds a command to the shop step
  by step with what the tool says at each step; the tool carries neither, so an author with the
  release alone reads the blocks' forms and the shop, not the walk of a change. Proposed: the
  worked example as an area of its own, a step a page, its source still replayed by its test.
- **A page split for its size is named by its number.** A text that does not fit one page (the
  full text or a case of a rule, a block of the shop) is split at its blank lines into `<name>-1`,
  `<name>-2`, ..; where it grows past a page or shrinks back into one, its pages are named
  otherwise (`accepted` becomes `accepted-1`), and a command written to the old name no longer
  prints a page. The test of every command finds each in the repository; an author's notes are
  not found.
- **`trustbelt docs find` matches the letters of each word.** A page is found where its words,
  its summary or its text hold each word as written, so `refusing` does not find `refuses`, and the
  order is a count of where each word stands. Enough for the words of the blocks; a reader who
  searches in other words is sent to the index.

- **A context is gathered from at most 120 parts.** Each part's `macro_rules!` calls the next
  part's, one expansion inside the other, and rustc stops 128 deep, so `bounded_context!` refuses
  a 121st part in `parts` with what to write instead (`trustbelt docs limits parts`). A context of
  150 commands written a part to an aggregate has some 50. A gathering that does not nest (the
  declaring block reading its parts' text from their files, as it reads a `broadcast use` beside
  it) would lift the limit.
- **No `each` inside an `each`.** A row issues one thing for each element of a list its event
  carries, and the closure of an `each` gives no `each` of its own, so a list inside each element
  (the parts of each line of an order) is not walked: the block refuses it at the inner `each`.
  The frame's fold takes any sequence, so nesting costs the block a flattened reaction (`spec_each`
  of a sequence, flattened, and its code) and a proof by hand two folds; until then the event
  carries the inner elements in a list of their own.
- **A domain crate with a list and no code by hand in `verus!` does not build.** The operations
  `value_objects!` writes for a list call `requires` and `ensures` of a closure, which need
  `vstd::prelude::*` in scope, and `trustbelt fmt` writes that import only where code by hand
  stands in `verus!`; the compiler then says `no method named requires found for type parameter
  F` at the list. Every example has a proof by hand, so none meets it; a crate `trustbelt new`
  writes and grows a list does. The block should write those calls by their path.
- **A lemma by hand of the wrong parameters for `proved by` is told in the compiler's words.**
  The block calls it with what its place gives (`(before, after)` of the aggregate, or the
  operands as `int`); a lemma that takes other parameters is refused by the compiler at the
  lemma's name in the block (`mismatched types`, `this function takes 2 arguments`), not by the
  rule `named`, which reads only that the lemma exists.

- **A scenario that ends `then: nothing` after a context reached does not hide `step`.** `hide`
  takes the bounded context by its own name, which only a context written out gives the scenario
  (`then`, or a context supposed); there the parts of its ending read every arm of `step`, which
  costs the solver more as the context grows. A name of the context the scenario could read
  (written by `bounded_context!`) would close it.
- **The frame ties neither `awaited` to `asked_for` nor the table to anything.** Every state of an
  aggregate but its initial and terminal ones has a row of `waiting`, a request or `nothing` (the
  rule `known`), but that is read before the compiler: the frame takes `awaited` (what an actor
  is told) and `asked_for` (what an event must send) as two functions the block writes from the
  one table, and no obligation ties one to the other.
- **The message of a row of `policies` that does not send what `waiting` asks lists every
  waiting state of the aggregate.** The block does not know which state the event leaves, so the
  lender's `RecordKyc::AskedAgain` is told of `AwaitingKyc`, `Scoring`, `AwaitingDecision` and
  `Offered`, joined as "`..`, `..`, `..` ; `..`" (`waiting_not_asked` in `bounded_context.rs`).
  Naming the state of the event's arrows, and joining the rows with `;` alone, would close it.
- **A list of every actor, one with a value, is not refused as naming every actor.** `sent by
  Buyer(command.by) | PaymentProvider` in a context of those two actors lets every actor send the
  command, and is not refused with the advice to write `sent by anyone`, as a list of every actor
  without values is. (A field a permit compares is read by `decide` or the fact, the rule `known`.)
- **Arithmetic of an operation that stands inside another expression is told in Verus's words.**
  `value_objects!` asserts, with its own message, that one `+`, `-` or `*` between two numbers
  stays inside its integer where it is the whole body or the result of a branch; `(self - ONE) *
  TWO`, or `MOST - self` in a condition that can pass below 0, meets Verus's bare "possible
  arithmetic underflow/overflow" at the operator.
- **The frame does not verify quietly.** Verus warns of the derived `Clone` of `reply::Reply`
  (it writes no specification of `clone` for it), and prints the triggers it chose for three
  quantifiers of `table.rs`.
- **What the rule `plain` cannot see.** It knows a frame trait by the last segment of its name,
  against a list (`FRAME_TRAITS` in `crates/trustbelt/src/rules.rs`): implementing a trait of a
  plain crate's own that bears a frame trait's name is refused, and a trait added to the frame but
  not to the list passes, until the test that reads the frame's source fails.
- **Smaller, in the layer above.** `DomainEvent`, which `bounded_context!` writes, derives no
  `Clone`, so a test that keeps what a store held to compare it later goes through `Debug`
  (`everything` in the controller's tests). Who may give
  a request up, or run a step of delivery, is the adapter's to decide, and nothing in the layer
  says so (the controller's `Message::GiveUp` and `Message::Deliver` take no actor).
- **To report to Verus and verusfmt.** Before each module it proves, Verus prunes the crate to
  what the module reaches, and its method lookups there are quadratic: a Verus with them indexed
  took 362 s where the pinned one took 557, at 150 commands and 2 threads.
  `#[verifier::spinoff_prover]` on a function that hides `step` makes the pinned Verus fail, and
  doubled the time of the frame's slowest lemma where it did not. A message (`custom_err`, `proof_note`) on a clause of
  `ensures` hides the clause from the lemmas that call it (`vir/src/sst_to_air_func.rs`,
  `LabeledAxiom`). `hide` of more than one function in a proof, or of any in executable code, makes
  the solver instantiate the axiom of fuel hundreds of thousands of times, so the blocks hide
  `step` alone, in proofs alone. `verusfmt` rewrites a pattern `(x,)` to `(x)`, which does not
  build, and splits the `||` between two `matches`.
- **What nothing uses.** Nine lemmas of the frame that nothing calls (in `decider.rs`:
  `lemma_every_decision_is_an_event`, `lemma_every_arrow_is_walked`, `lemma_every_error_happens`;
  in `process.rs`: `lemma_terminal_is_final`; in `context.rs`: `lemma_one_command_follows_later`,
  the three `lemma_quiet_or_rejected_*`, `lemma_every_external_kind_is_carried`): each is either
  a theorem stated for a reader, which a document should then name, or goes. And the messages
  that teach the words of an earlier grammar (`rank`, `transitions`, `broken`, `identifiers`,
  `proofs`), with their tests: those words were gone before 0.1.0, and a release owes a renamed
  word one release of recognition (`docs/release.md`, "What a release owes its users"), so no
  release owes these; they go.
- **`sent_alike` is written, not checked.** `command!` writes `FieldsFromFacts::sent_alike`, the
  fields a reading of the facts (`work::ReadsFacts`) gives back as they came, from the fields it
  declares without `from facts`; the rule `unstated`, which holds what the frame assumes of the
  names a block writes, does not read it, since what a block becomes no longer marks which fields
  come `from facts`. A `sent_alike` that left a field out would let a reading change it. And an
  application that reads facts builds the command whole first, with a value for each field `from
  facts` that the reading then replaces, once as code and once as formula: no constructor from the
  sender's fields alone exists, since a field `from facts` has no default. Options: an associated
  type of the sender's fields that `read_facts` takes instead of the command (a change of
  `work::ReadsFacts` and of what `command!` writes), or a formula `sent_with(self, <the sender's
  fields>)` beside `sent_alike`, which saves the formula and not the placeholder.
- **The imports under `#[cfg(verus_only)]`** (the maintainers decide). `trustbelt fmt` writes
  them, and the rule `hidden` holds them, in some 1,900 lines of the tool (`imports.rs`,
  `erased.rs`, `by_hand.rs`); without them a proof by hand names each item by its path.
- **A file of many scenarios is one module of Verus.** What a scenario writes stands in its file's
  module, so that Verus does not set up a module for each scenario (`docs/domain.md`, "How large a
  context can be"); the scenarios of one file are then proved one after another in one thread: the
  tool hire, a crate of one file, went from 1 min 50 s to 2 min 28 s for the seven crates. A
  context in parts, its scenarios beside each part, is not slowed.

The repository's own gates:

- **`promises.rs` builds a workspace with the frame cold on every run.**
  `the_compiler_reads_no_file_the_rules_did_not_check` takes 80 of the gate `test`'s 415 seconds
  (23 November, warm); a warm copy of its workspace, as `crates/trustbelt/tests/copies/mod.rs`
  keeps for the repository, would make it quick. The longest test left is the worked example
  (170 s), most of it the two runs of step 8, which check `trustbelt-dsl` and its tests.
- **The worked example failed once where cargo lost its own files.** On 23 November, in a cold
  copy under the load of every other test, step 7's `verify` stopped on "failed to write
  `.../.fingerprint/trustbelt-macros-…/invoked.timestamp`: No such file or directory"; the next
  run passed. The cause was not found; the test now runs in a warm copy of its own.

## Decided against

Do not propose these again without a new reason:

- moving the check of a command's facts out of the blocks into plain code: it stays as the blocks
  write it, generated from the fact's text and proved against the port's questions, and what a
  store answers is trusted; an author writes only the fact's formula and a store's author one
  method for a question, so moving it would change nothing for either;
- proving what stands beyond the domain (the store, the outbox, delivery, the application): it
  made the frame rigid and bulky, and an author could not build what they needed without a change
  of the frame. The domain is proved, consistent given the data passed in;
- a formal proof of the macros, or a rule that compares what a block becomes with the author's
  text (the macros' tests are enough);
- one command both `external` and `internal` (two commands);
- Verus's `state_machine!`;
- mass operations in the blocks beyond a list an event carries: a row issues something for each
  element of a bounded list its event carries, in the same unit of work (`each`), and
  nothing issues a command for each aggregate of a table (a schedule over every loan): a schedule
  outside sends one command for each aggregate;
- the ledger derived from events (it stays an aggregate);
- a section of the document on what Verus proved (the document is published after the gates pass);
- an acronym keeping its capitals in the document ("Awaiting kyc", "One person per pan"): nothing
  in a name says which of its letters are an acronym;
- a refused value for each row of `may become`, and a scenario for each error;
- a part of a context that says where its entries go (their order says nothing a reader or a proof
  depends on);
- a cap on the lines of the frame (what goes in is still only what is proved once for every
  domain, closes a demonstrated hole, or what an author would not get right alone);
- `trustbelt add`, a command that adds a block to a crate (`trustbelt docs blocks` shows its
  forms; such a command would only write a placeholder);
- Value and Measure as blocks, the frame's own notion of time, the frame's own codec: time and
  identifiers arrive in the command;
- continuous integration of ours: TrustBelt is a framework, a user's own pipeline runs `trustbelt
  check`, and what a pipeline would cure here is cured by the tool itself, or stated in this file;
- a part of a bounded context taken from another crate (a library of aggregates, commands and
  their invariants, as a ledger shared by two regions): a context and its crate stay one whole,
  so that what a domain depends on is a decision taken in it, and its dependencies stay the
  fewest. Crates share values and formulas over values; contexts in crates of their own are tied,
  each opening what the others read and issue, and joined;
- protecting the statements from the agent that writes the domain (protected paths, statements
  written by one pass and made to hold by another): an agent is not an adversary. The blocks,
  their messages and the generated document are there to help it find its way and not err.
