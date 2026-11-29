//! The reference of the forms of each block, which `trustbelt docs blocks` prints a page at a
//! time, and the domain crate `trustbelt new` writes.
//!
//! One source: the fields of each block, in order and with what each decides, are the tables its
//! parser reads them with (`FIELDS`); the complete example of each block is that block of the
//! domain `trustbelt new` writes (`TEMPLATE`), which a test of the tool generates into a copy of
//! the repository and holds to every gate, Verus included; and every other form the reference
//! prints is expanded by the block's own macro in a test of this crate, alone or in the block of
//! an example domain it is quoted from, so that no form it prints is one the block refuses.

use crate::fields::Field;

/// The blocks the reference describes, as `trustbelt docs blocks` names them: the five blocks, a
/// part of a bounded context, and a tie with the forms of a domain of several contexts.
pub const BLOCKS: [&str; 7] = [
    "value_objects",
    "aggregate",
    "command",
    "bounded_context",
    "part",
    "tie",
    "scenario",
];

/// The domain crate `trustbelt new` writes, with `__Context__` for the bounded context's name in
/// upper camel case (`Desk`) and `__context__` for it in words (`desk`). Every other name is a
/// plain placeholder the author renames.
pub const TEMPLATE: &str = r##"//! The __context__: a bounded context written in the blocks of TrustBelt, as `trustbelt new`
//! wrote it to start from. Every name in it but `__Context__` is a placeholder: rename it to what
//! the business calls it, and grow each block from here. `trustbelt docs blocks` shows every
//! form of a block; `DOMAIN.md` is the document written from these blocks.

use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};

value_objects! {
    /// The number of an item.
    ItemId(u64);

    /// How many of an item.
    Quantity(u16) {
        const NONE = 0;
        fn at_least_one(self) -> bool { self >= 1 }
    }
}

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

bounded_context! {
    /// The __context__: every item, by its number.
    __Context__ {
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

scenario! {
    /// A customer places an item: it is placed, and the customer is told.
    an_item_is_placed {
        given:   initial,
        when:    Customer sends Place(ItemId(1)) { quantity: Quantity(1) },
        then:    __Context__ { items: { ItemId(1) => Item::Placed { quantity: Quantity(1) } } },
        events:  [Item(ItemId(1)): Place::Placed { quantity: Quantity(1) }],
        outside: [TellPlaced(ItemId(1))],
        reply:   Done,
    }
}
"##;

/// The template written for a bounded context: `name` in upper camel case (`ToolHire`), `words`
/// in small words (`tool hire`).
pub fn template(name: &str, words: &str) -> String {
    TEMPLATE
        .replace("__Context__", name)
        .replace("__context__", words)
}

/// The name the reference writes its examples under: the bounded context `trustbelt new desk`
/// writes.
const EXAMPLE_NAME: (&str, &str) = ("Desk", "desk");

/// Another form of a block, or of a part of it.
pub(crate) struct Form {
    /// The word that names its page: `trustbelt docs blocks <block> <name>`.
    pub(crate) name: &'static str,
    /// What it is, in a short sentence: the line that lists its page.
    pub(crate) title: &'static str,
    /// What it is for.
    pub(crate) says: &'static str,
    /// The form, as written.
    pub(crate) written: &'static str,
    /// Where a test expands it.
    pub(crate) host: Host,
}

/// Where a test expands a form.
pub(crate) enum Host {
    /// The form is the inside of a block of its own.
    Itself,
    /// The block of this example domain's file, or of a file of its directory where the path
    /// ends in `/`, that holds the form, as written there but for the spaces: the form is quoted
    /// from it.
    Quoted(&'static str),
}

/// What the reference says of one block.
pub(crate) struct Reference {
    /// The macro, `aggregate`; a part is written in `bounded_context!`.
    pub(crate) name: &'static str,
    pub(crate) macro_name: &'static str,
    /// What the block is for, in a short sentence: the line that lists its page.
    pub(crate) summary: &'static str,
    /// What the block is for.
    pub(crate) says: &'static str,
    /// What its head decides, the text before its first field, and the word that names its page;
    /// none for `value_objects!`.
    pub(crate) head: Option<(&'static str, &'static str)>,
    /// Its fields, in order: the table its parser reads them with.
    pub(crate) fields: &'static [Field],
    /// How deep its fields stand in its text, in spaces.
    pub(crate) indent: usize,
    /// Its complete example: the inside of the block, without `name! {` and its closing brace.
    pub(crate) example: String,
    /// What else may be written.
    pub(crate) forms: &'static [Form],
    /// What to read next.
    pub(crate) next: &'static str,
}

/// The inside of the `name!` block of `text`: the lines between `name! {` at the start of a line
/// and the `}` that closes it at the start of a line, the first such block.
pub(crate) fn inside<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let open = format!("{name}! {{\n");
    let start = if text.starts_with(&open) {
        open.len()
    } else {
        text.find(&format!("\n{open}"))? + 1 + open.len()
    };
    let end = start + text[start..].find("\n}\n")?;
    Some(&text[start..=end])
}

/// The whole example of `name`, with the example's name: the block of the template, or the part
/// quoted from the lender.
fn example_of(name: &str) -> String {
    let template = template(EXAMPLE_NAME.0, EXAMPLE_NAME.1);
    match name {
        "part" => PART_EXAMPLE.to_string(),
        "tie" => TIE_EXAMPLE.to_string(),
        _ => inside(&template, name).map_or_else(String::new, str::to_string),
    }
}

/// The templates of a theorem of the whole the page of `theorems` shows, after the form.
const TIE_THEOREM_TEMPLATE: &str = "\nA theorem of a whole that is sound, and one of every history of commands of the whole:\n\n```rust\n/// What the two ties say together of the whole.\npub proof fn lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined(whole: Hire, booking: BookingId, seat: SeatId)\n    requires\n        whole.sound(),\n        whole.left.bookings.contains_key(booking),\n        whole.left.bookings[booking] is Collected,\n        whole.right.left.seats.contains_key(seat),\n        whole.right.left.seats[seat] is Taken,\n        whole.right.left.seats[seat]->Taken_0.member == whole.left.bookings[booking]->Collected_0.member,\n    ensures\n        whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,\n        spec_has_joined(whole.right.right.right.members, whole.left.bookings[booking]->Collected_0.member),\n{\n}\n\n/// A history of the whole that leaves a booking collected reaches a whole where its member is rewarded.\npub proof fn lemma_every_history_rewards_whoever_collected(history: Seq<<Hire as BoundedContext>::External>, booking: BookingId)\n    requires\n        reached::<Hire>(history) matches Some(whole) && whole.left.bookings.contains_key(booking)\n            && whole.left.bookings[booking] is Collected,\n    ensures\n        reached::<Hire>(history) matches Some(whole)\n            && whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,\n{\n    hire_every_history_reaches_a_sound_context(history);\n}\n```\n";

/// What a proof by hand of a crossing writes, for a chain the block does not walk: the template
/// the page of `proofs` of a tie shows.
const TIE_PROOF_TEMPLATE: &str = "\nWhere a chain of the left is no line, the lemma by hand fills this template, a call for each link of the chain in the order it is carried out. `faithful(both, command)` is what the frame needs of each command of the left: carried out in the pair, it does to the left what it does in the left alone, is rejected where it is rejected there, changes the contexts after the left by entries alone, and keeps the invariants across. `T` is the rest of the whole after the left, and `F1: Finds<Members, T>` says where the members stand in it: `F1::part(both.right)` reads them there, `F1::internal(entry)` lifts an entry into `T`, and `F1::kept_by_entry` says that what every entry of the members keeps, an entry keeps in `T`. The invariants across the left and one context are the predicate the block writes, `<left>_across_<other>(left)`, `courses_across_members(after)` here, which `kept_by_entry` takes:\n\n```rust\n/// `Finish` in the pair: <what its chain does, and why each entry is admitted>.\npub proof fn lemma_finishing_certifies<T: Open, F1: Finds<Members, T>>(\n    both: Both<Courses, T, CoursesTie<F1>>, id: SeatId, command: Finish,\n)\n    requires both.sound(), both.truthful(&Either::Left(External::Finish(id, command))),\n    ensures faithful(both, External::Finish(id, command)),\n{\n    hide(<Courses as BoundedContext>::step);\n    broadcast use group_context;\n    let routed = Routed::<External, Internal>::External(External::Finish(id, command));\n    assert(both.step(routed_left::<Courses, T>(routed)) == step_left(both, routed));\n    lemma_handled_in::<SeatId, Finish, DomainEvent>(both.left.seats, id, command);\n    // Each command issued at once in the left, `next`, from the context `before` it follows:\n    lemma_one_command_follows::<Courses>(before, routed, next);\n    lemma_left_command_follows::<Courses, T, CoursesTie<F1>>(put_left(both, before), routed, next);\n    // The command whose event crosses, with `entry` into the members:\n    lemma_left_crosses::<Courses, T, CoursesTie<F1>>(put_left(both, before), routed, F1::internal(entry));\n    F1::part_sound(both.right); F1::entry_lifts(both.right, entry); F1::enters(both.right, entry);\n    F1::part(both.right).entered(entry);\n    lemma_issued_one::<T>(both.right, F1::internal(entry));\n    lemma_members_keeps_courses_across(after);\n    F1::kept_by_entry(both.right, F1::internal(entry), courses_across_members(after));\n}\n```\n";

/// The complete example of a tie: the tool hire's bookings tied to its members, as
/// `example/hire/bookings-tie/src/lib.rs` writes it (a test holds it there).
pub(crate) const TIE_EXAMPLE: &str = "    /// What ties the bookings to the members.
    tie of Bookings to Members;

    facts {
        /// Whether the member asking joined, as the command says: the fact reads one member by
        /// their key.
        Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {
            Some(Joined) | Some(Rewarded) => true,
            Some(NotJoined) | None => false,
        };
    }

    policies {
        Booking(id) {
            Collect::Collected { member } => now Reward(member);
        }
    }

    invariants {
        /// Whoever asked for a booking joined.
        asked_by_members: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> match bookings.at(id) {
                Asked(booking) => spec_has_joined(members, booking.member),
                Collected(booking) => spec_has_joined(members, booking.member),
                NotAsked => true,
            }
            refuses { bookings: { BookingId(1) => Booking::Asked { member: MemberId(1) } }, rest: empty },
        /// The member of a booking collected is rewarded.
        collected_are_rewarded: forall |id: BookingId| #![trigger bookings.has(id)]
            bookings.has(id) ==> match bookings.at(id) {
                Collected(booking) => members.has(booking.member) && match members.at(booking.member) {
                    Rewarded => true,
                    NotJoined | Joined => false,
                },
                NotAsked | Asked => true,
            }
            refuses { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } }, rest: empty },
    }

    proofs: none,
";

/// The complete example of a part: the lender's book, as `example/lender/domain/src/ledger.rs`
/// writes it (a test holds it there).
pub(crate) const PART_EXAMPLE: &str =
    "    /// What the lender does with the book: the policies of a loan's events post to it, and an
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
";

const SHOP: &str = "example/shop/domain/src/lib.rs";
const GRAMMAR: &str = "example/grammar/domain/src/";

const VALUE_OBJECTS_FORMS: &[Form] = &[
    Form {
        name: "number",
        title: "A number: one machine integer, with a name that says what it counts.",
        says: "A number: one machine integer (`u8` to `u128`, `i8` to `i128`, `usize`, `isize`), with a name that says what it counts.",
        written: "/// The number of an order.\nOrderId(u64);",
        host: Host::Itself,
    },
    Form {
        name: "operations",
        title: "A number with constants and operations, each a formula and code proved equal.",
        says: "A number with constants and operations. Inside an operation `self`, each parameter that is a number of the block, of this type or another, and each constant of this type, by its name alone, are the number they hold, and a literal equal to a constant is refused, so that a changed constant changes the operation with it; an operation is written once and becomes a formula, counting in mathematical integers, and code, counting in the type's integer, proved equal, so its code must not overflow. It gives `bool` for a condition, a value, or `nat` (or `int`) for a measure, which is a formula only (what `steps left` reads). Two values of one number are compared as `==` compares them, `<`, `<=`, `>` and `>=`, in every formula and decision, with no operation: an operation compares with a number of its own, as `at_least_one` does.",
        written: "/// How many attempts to pay are left.\nAttempts(u8) {\n    const THREE = 3;\n    const ONE = 1;\n    const NONE = 0;\n    fn at_least_one(self) -> bool { self >= ONE }\n    fn count(self) -> nat { self }\n    fn one_fewer(self) -> Attempts { if self > NONE { self - ONE } else { self } }\n}",
        host: Host::Itself,
    },
    Form {
        name: "choice",
        title: "A choice among names, whose cases carry nothing.",
        says: "A choice among names: an enum whose cases carry nothing. Where a `bool` would say yes or no, a choice says what each case means.",
        written: "/// What the payment provider answered.\nPayment { Succeeded, Failed }",
        host: Host::Itself,
    },
    Form {
        name: "parameter",
        title: "An operation that takes another number of the block and reads a constant.",
        says: "An operation whose parameter is another number of the block, and that reads a constant of its type by its name: a day and a number of days give a day, at most the last.",
        written: "const LAST = 4294967295;\n/// The day `wait` days after this one. A wait past the last countable day ends on it, so\n/// a due day is never earlier than the day it was set.\nfn later_by(self, wait: Days) -> Day { if wait <= LAST - self { self + wait } else { LAST } }",
        host: Host::Quoted("example/lender/domain/src/value_objects.rs"),
    },
    Form {
        name: "operation-lemma",
        title: "An operation Verus needs an argument for: `proved by` and a lemma.",
        says: "An operation whose code Verus does not see stays inside its integer alone (a product, a quotient): `proved by` and a lemma written by hand after what it gives, with no comma before it. The code calls the lemma first, with `self` and each parameter as the operation reads them, a number as the `int` it holds (`proof fn lemma_a_rate_times_a_length_stays_within(rate: int, length: int)`); it ensures what Verus needs, and the block still asserts at the operator that the result stays inside. Without `proved by` the operation is written as before; a measure, a formula only, takes none.",
        written: "/// The price of `length` metres at this rate a metre, or the limit where it would pass it.\nfn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {\n    if length >= 1 && self <= LIMIT / length { self * length } else { LIMIT }\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "choice-values",
        title: "A choice whose cases carry values.",
        says: "A choice whose cases carry values, each field a value of the block.",
        written: "/// What the credit bureau answered.\nBureau {\n    /// The applicant's score.\n    Scored { score: Score },\n    /// The bureau knows nothing of the applicant, which is common for a first loan.\n    NoRecord,\n}",
        host: Host::Itself,
    },
    Form {
        name: "record",
        title: "A record: values held together under one name.",
        says: "A record: values held together under one name, each field a value of the block.",
        written: "/// One line of an order: an item, and how many of it.\nLine { item: ItemId, quantity: Quantity }",
        host: Host::Itself,
    },
    Form {
        name: "text",
        title: "A text: stored and compared, never looked into.",
        says: "A text: stored, copied and compared for equality, never looked into (no length, no characters), at most 255 bytes. In example data it is written with its content, `Address(\"12 Mill Lane\")`.",
        written: "/// Where the parcel goes. Stored and compared, never looked into.\nAddress(Text);",
        host: Host::Itself,
    },
    Form {
        name: "list",
        title: "A list of at most so many elements, and its operations.",
        says: "A list of a value of the block, with the most it holds (1 to 32), in the order its elements were added. Its operations are the frame's: `EMPTY`, `with`, `count` (a measure), `is_empty`, `is_full`, `has`, `all`, `any`, `sum`, `first`, `without` and `replacing`; a condition, a sum or a replacement is a closure that names the type it binds, `lines.all(|line: Line| line.quantity.at_least_one())`. A list has no places to name: `first` reads the first element that satisfies a condition, or what its second argument gives where none does, `without` takes elements off by a condition, and `replacing` puts what a second closure gives in the place of each element that satisfies one. The application makes a list with `Lines::new(&[..])`, `None` for more than its bound. More than 32 elements are a table of aggregates, keyed by the owner and a number. In example data it is written with its elements, `Lines([Line { item: ItemId(3), quantity: Quantity(2) }])`.",
        written: "/// The lines of an order.\nLines(List<Line>, at most 10);",
        host: Host::Itself,
    },
];

const AGGREGATE_FORMS: &[Form] = &[
    Form {
        name: "no-process",
        title: "An aggregate that is no process: no terminal state, no `steps left`.",
        says: "An aggregate that is no process, which never ends: no terminal state, and so no `steps left`.",
        written: "terminal: none,\nmay become {",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "process-end",
        title: "The end of a process said once, in `terminal`, and staying as `itself`.",
        says: "The end of a process said once, in `terminal`: `steps left` and `may become` name only the states that are not terminal. The block writes 0 steps left for a terminal state, and lets it become only itself, with every field kept; a row that names one is refused. Staying is `itself` on the right, in a row of one state too. A state nothing is read from is written by its name alone, `Open`, also where it holds something.",
        written: "terminal: Paid | Closed,\nsteps left {\n    NotPlaced => 5,\n    Open(order) => order.attempts.count() + 1,\n}\nmay become {\n    NotPlaced => itself | Open | Paid | Closed,\n    Open(before) => itself(after): after.attempts <= before.attempts,\n    Open => Paid | Closed,\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "joined",
        title: "A row of several states joined by `|`, and what a way keeps.",
        says: "A row of several states, joined by `|`: it holds for each of them, and `itself` on its right is each state of its left and no other of them, so a joined member stays joined and never becomes rewarded by this row. What a way keeps: after `:`, a condition over the state it comes from and the state it becomes, each bound to a name; `itself(after)` binds each state of the left for what it keeps. A row binds one name in each of its states, or none, and reads only fields each of them holds.",
        written: "may become {\n    NotJoined => itself | Joined | Rewarded,\n    Joined(before) => Rewarded(after): after.card == before.card,\n    Joined(before) | Rewarded(before) => itself(after): after.card == before.card,\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "lemma",
        title: "A lemma by hand after a command of `handles` or a row of `steps left`.",
        says: "An argument written by hand for a proof the block writes, where Verus does not find it alone (a product of two numbers, a helper that calls itself): `, proved by` and a lemma after a command of `handles` (each of its events goes along a way of `may become`) or after a row of `steps left` (each event from its states lowers them). The block calls the lemma with the aggregate before the event and after it, `proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)`, which ensures what Verus needs, and then asserts the obligation as without it; the statement stays the block's. A row of `steps left` calls it for the event of every command from its states, so it states what it gives as implications and requires nothing. Without `proved by`, nothing is called.",
        written: "handles: Rent, Narrow, proved by lemma_a_narrower_bay_covers_less, Vacate,\ninitial: NotRented,\nterminal: Vacated,\nsteps left {\n    NotRented => Metres::LONGEST.area(Metres::LONGEST) + 2, proved by lemma_a_rented_bay_fits_the_yard,\n    Rented(bay) => bay.width.area(bay.depth) + 1, proved by lemma_a_narrower_bay_covers_less,\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "one-state",
        title: "An aggregate of one state, written with the aggregate's name.",
        says: "An aggregate of one state, which has nothing to tell apart: the state is written with the aggregate's name, after `of one state`.",
        written: "/// A till: what it has taken. Staff open it, and every collection settles into it later.\nTill of one state { takings: Money }\n    invariant takings <= Money::LIMIT\n    refuses { takings: Money(2000000) },\nhandles: Open, Settle,\ninitial: Till { takings: Money::ZERO },\nterminal: none,\nmay become {\n    Till(before) => itself(after): before.takings <= after.takings,\n}",
        host: Host::Quoted(GRAMMAR),
    },
];

const COMMAND_FORMS: &[Form] = &[
    Form {
        name: "creates",
        title: "A command that carries nothing and creates its aggregate.",
        says: "A command that carries nothing, written by its name alone, and that creates its aggregate: the frame decides it only where no aggregate stands under its key, so `decide` has the one row of the initial state, its arrows start there and its examples are given it; the block writes what the frame never asks.",
        written: "/// Pack the parcel of a paid order.\nPack creates Parcel;\n\nevents {\n    /// The parcel is packed.\n    Packed: NotPacked => Packed,\n}\nerrors: none,\n\ndecide {\n    NotPacked => Packed,\n}\n\nexamples {\n    Packed: given NotPacked, when Pack;\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "from-facts",
        title: "A field `from facts`: a claim about the context, read by the application.",
        says: "A field `from facts`: a claim about the context, not the sender's data, which the application reads from the context. The row of the command in `bounded_context!` holds it true: its fact reads it and says what it equals, in an equality whose other side reads the context (`facts: (command.card_use == CardUse::Taken) == members.any(..)`), `facts: none` is refused, a fact on a command without such a field is refused, and the command is `external` and issued by no row of `policies`, since facts enter only with a command an actor or the outside sends. The document says of the field that it comes from facts.",
        written: "Join { card: Card, card_use: CardUse from facts } creates Member;",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "no-errors",
        title: "A command its decision never rejects: `errors: none`.",
        says: "A command its decision never rejects.",
        written: "errors: none,",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "let",
        title: "Values named once at the top of `examples`, used by several rows.",
        says: "Values named once at the top of `examples`, `let <name> = <value>;`, each used by two rows or more: a row writes the name for the value, or `{ <the fields that make this case>, ..<name> }` for a value that differs from it in those fields. The block puts the values in place before it reads anything, and the document prints each example written out.",
        written: "examples {\n    let open = Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),\n                      lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };\n\n    Paid:                   given open, when RecordPayment { payment: Payment::Succeeded };\n    FailedWithAttemptsLeft: given open, when RecordPayment { payment: Payment::Failed };\n    ClosedOnLastAttempt:    given Open { attempts: Attempts::ONE, ..open }, when RecordPayment { payment: Payment::Failed };\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "conditions",
        title: "A tree of conditions in `decide`, and `nothing`.",
        says: "A tree of conditions in `decide`, each branch an event, `reject` with an error, or `nothing`, which means nothing happens (how a late or repeated answer is ignored); a row of several states for what they share. A command that changes its aggregate has no row of the initial state where no arrow leads back to it: the frame rejects the command where nothing stands under its key, and the block writes that arm, which is never read.",
        written: "decide {\n    Open(order) =>\n        if command.payment == Payment::Succeeded {\n            Paid {\n                address: order.address,\n                items: order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| total.plus(line.quantity)),\n            }\n        }\n        else if order.attempts.more_than_one() { FailedWithAttemptsLeft }\n        else { ClosedOnLastAttempt },\n    Paid | Closed => nothing,\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "match",
        title: "A `match` in `decide` on a choice the command carries.",
        says: "A `match` in `decide` on a choice the command carries: an arm for each case, written with its path, and a case that carries values binds them as a pattern does (`Bureau::Scored { score }`). A value bound under the name of the field of the event it is given to is bound under another name, `Scored { score: found }` and then `score: found`: Clippy refuses `score: score`, and the block a field written alone.",
        written: "Scoring => match command.answer {\n    Bureau::Scored { score } =>\n        if score >= command.offer_from { OfferedForGoodScore { due: command.today.later_by(command.wait) } }\n        else if score >= command.refer_from { ReferredForMiddlingScore { due: command.today.later_by(command.wait) } }\n        else { DeclinedForPoorScore },\n    Bureau::NoRecord => ReferredForNoRecord { due: command.today.later_by(command.wait) },\n},",
        host: Host::Quoted("example/lender/domain/src/application/record_score.rs"),
    },
    Form {
        name: "without",
        title: "A list taken from by a condition in an arrow: `without`, `replacing`.",
        says: "A list taken from by a condition, in an arrow, so that the event carries what changed and not the whole list: a list has no places to name, so `without` gives it without every element its closure holds of, the others in their order, and `replacing` with each such element replaced by what a second closure gives of it, the others as they were (`rack.tools.replacing(|held: Tool| held.id == tool, |held: Tool| Tool { id: held.id, rate })`). Each closure names the type it binds, and its parameter is its own: the arrow reads the event's fields and the state it starts from. The frame proves each operation's code equal to its formula, and that the list holds no more than it did and that what every element satisfied, every element of the list without some still satisfies, so an invariant over every element holds across it.",
        written: "events {\n    /// The tool is off the rack, and the other tools stay in the order they were: the event\n    /// carries the tool taken off, and the arrow takes it off by a condition.\n    Withdrawn { tool: ToolId }: Rack(rack) => Rack { tools: rack.tools.without(|held: Tool| held.id == tool) },\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "first",
        title: "One element of a list, read by a condition: `first`.",
        says: "One element of a list, read by a condition: `first` gives the first element that satisfies it, or its second argument where none does, which the decision writes, as nothing is given by default. The frame proves that the element found satisfies the condition where some element does, and satisfies what `all` says of the list.",
        written: "decide {\n    Rack(rack) =>\n        if command.rate > Money::LIMIT { reject TooDear }\n        else if rack.tools.first(|held: Tool| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate == command.rate { nothing }\n        else { Repriced { tool: command.tool, rate: command.rate } },\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "lemma",
        title: "A lemma by hand after an arrow, for its invariant.",
        says: "An argument written by hand for the proof that what an arrow builds keeps the invariant of its state, where Verus does not find it alone (a product of two numbers, a helper that calls itself): `, proved by` and a lemma after the arrow. The block calls the lemma with the aggregate before the event and after it, `proof fn lemma_a_narrower_bay_covers_less(before: Bay, after: Bay)`, where the decision gave the event, and then asserts the invariant as without it; the lemma may require what the decision makes true there. A line from several states calls it for each arrow. Where an arrow can break the invariant, no lemma helps: fix the arrow or `decide`.",
        written: "Narrowed { width: Metres }: Rented(bay) => Rented { width: bay.width.shorter_of(width), depth: bay.depth }, proved by lemma_a_narrower_bay_covers_less,",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "from-several",
        title: "An event from several states: an arrow and an example from each.",
        says: "An event from several states: one arrow from each, and an example for each, which starts from that state.",
        written: "events {\n    /// The due day passed with nothing done.\n    Expired: Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) => Expired { member: booking.member },\n}",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "several-example",
        title: "The example of an arrow from one of several states.",
        says: "The example of an arrow from one of several states: the state after `given` says which arrow it walks.",
        written: "Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when expire;",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "event-data",
        title: "An event that carries data.",
        says: "An event that carries data: its fields on its line; the decision gives each a value, and its arrow reads them and the state it starts from.",
        written: "/// The price is quoted; the arrow reads it from the event and the rest from the state.\nQuoted { price: Money }: Requested(booking) => Quoted { member: booking.member, price, due: booking.due },",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "error-data",
        title: "An error that carries data.",
        says: "An error that carries data: its fields on its line, a value for each where the decision rejects, and its example states the exact error it expects.",
        written: "/// An overpayment would have to be refunded, which this example does not model. `owed` is\n/// what is owed, the most the borrower may repay.\nMoreThanOwed { owed: Paise },",
        host: Host::Quoted("example/lender/domain/src/loan/repay.rs"),
    },
    Form {
        name: "reject-data",
        title: "Where the decision rejects with an error that carries data.",
        says: "Where the decision rejects with an error that carries data.",
        written: "else if command.amount > loan.outstanding { reject MoreThanOwed { owed: loan.outstanding } }",
        host: Host::Quoted("example/lender/domain/src/loan/repay.rs"),
    },
    Form {
        name: "error-example",
        title: "The example of an error that carries data.",
        says: "The example of an error that carries data.",
        written: "reject MoreThanOwed { owed: Paise(5000000) }: given outstanding, when Repay { amount: Paise(6000000), ..repay };",
        host: Host::Quoted("example/lender/domain/src/loan/repay.rs"),
    },
];

const CONTEXT_FORMS: &[Form] = &[
    Form {
        name: "listed",
        title: "A table that lists its keys in order, and an aggregate alone.",
        says: "A table that lists its keys in the order their aggregates were created, and an aggregate alone, which is there from the start and named by no key. The frame keeps the list holding every key of its table, each once, between every two steps (`listed_once`, in `steady`), so a proof and an invariant may use it, and a context written out writes the list beside its table (`opened: [..]`).",
        written: "loans:        Loan by LoanId, listed in opened,\nbook:         Book,",
        host: Host::Quoted("example/lender/domain/src/context.rs"),
    },
    Form {
        name: "parts",
        title: "A context written in parts, in other files of the crate.",
        says: "A context written in parts, in other files of the crate: each part by its path, read after this block in this order (`trustbelt docs blocks part`).",
        written: "parts:\n    crate::person::people,\n    crate::application::context::applications,\n    crate::loan::context::loans,\n    crate::ledger::book,",
        host: Host::Quoted("example/lender/domain/src/context.rs"),
    },
    Form {
        name: "actor-value",
        title: "An actor that carries who it is, beside one that carries nothing.",
        says: "An actor that carries who it is, the one value of `value_objects!` that names them, beside an actor that carries nothing.",
        written: "actors {\n    /// A signed-in buyer, who places an order.\n    Buyer(BuyerId),\n    /// Records the answer to each attempt to pay.\n    PaymentProvider,\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "command-row",
        title: "The row of a command: key, table, who sends it, facts, proof, scenario.",
        says: "One row for each command holds everything the context says of it: its key by name, whose type its table says (`orders: Order by OrderId`), and the table it creates an aggregate in or changes one of; for an external command then, in this order, who may send it, what it says of other aggregates (`facts:`, a condition, or `none` where it says nothing of them), the lemma written by hand that proves it keeps the invariants where the block does not (`proved by`), and the scenario in which a permitted actor sends it and its chain is carried out (`shown by`). The block proves the one step of every external command without `proved by`. Who may send it: `sent by Buyer(command.buyer)` lets in only the buyer who carries the value written, an expression over the command and its key; `sent by PaymentProvider` the actor of that name, which carries nothing; `A(..) | B` either; `sent by anyone` every actor, those declared later too. A context of one actor names it. A row has a doc comment only where it states a fact, and it says what the fact is: the command's own sentence is the doc comment of its `command!`.",
        written: "external PlaceOrder(id) creates orders, sent by Buyer(command.buyer), facts: none,\n    shown by an_order_is_placed_and_its_payment_asked_for;\nexternal RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n    proved by lemma_recording_a_payment_keeps_the_invariants,\n    shown by a_paid_order_is_packed_in_the_same_unit_of_work;",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "internal",
        title: "An internal command, which only a policy issues.",
        says: "An internal command: only a policy issues it, at once (`now`) or as an attempt; it names no actor, carries no fact, is proved with the command that leads to it and starts no scenario, so its row ends after its table. `on` changes an aggregate that exists, `creates` makes one under a free key.",
        written: "internal Pack(id) creates parcels;",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "alone",
        title: "A command to an aggregate alone, which names no key.",
        says: "A command to an aggregate alone, which names no key.",
        written: "external Adjust on book, sent by Accountant(command.by), facts: none,\n    shown by an_accountant_enters_capital_paid_in;",
        host: Host::Quoted("example/lender/domain/src/ledger.rs"),
    },
    Form {
        name: "fact",
        title: "A fact: what an external command says of other aggregates.",
        says: "A fact: what an external command says of other aggregates, a condition over the command, its key and the tables, which the unit of work checks before any decision, with a doc comment on the row that says what it is. It reads one aggregate by its key (`members.get(..)`), every aggregate (`members.any(..)`), or one aggregate by its key for each element of a list the command carries (`command.members.all(..)`), and an aggregate alone by its name (`book`); where none of these says it, it asks a question written by hand (`spec_joined(members, command)`); a `match` names every state. A command that says nothing of other aggregates writes `facts: none`, and its row has no doc comment. `facts` is always written, because nothing else decides it. A field of the command that the fact holds true is declared `from facts` in `command!`: then the fact reads it, and `facts: none` is refused. A fact a command should carry and does not, where no field says so, is found by Verus only where an invariant of the context states the rule, as one the command does not keep, so a rule over a table is stated as an invariant as well.",
        written: "/// Whether the member asking joined, as the command says: the fact reads one member by\n/// their key.\nexternal Ask(id) creates bookings, sent by Customer(command.member),\n    facts: (command.membership == Membership::Member) == match members.get(command.member) {\n        Some(Joined) | Some(Rewarded) => true,\n        Some(NotJoined) | None => false,\n    },\n    shown by a_member_asks_and_a_review_is_awaited;",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "fact-alone",
        title: "A fact that reads an aggregate alone, by its name.",
        says: "A fact that reads an aggregate alone, under no key: by its name, as an invariant reads it.",
        written: "/// Whether the book has room for the repayment's entry, as the command says: the fact\n/// reads the book, on the two sides the entry posts to.\nexternal Repay(id) on loans, sent by Borrower(command.by),\n    facts: (command.room == BookRoom::HasRoom)\n        == (book.cash.debit.can_add(command.amount) && book.receivable.credit.can_add(command.amount)),\n    proved by lemma_repaying_keeps_the_invariants,\n    shown by a_repayment_posts_to_the_book_in_the_same_command;",
        host: Host::Quoted("example/lender/domain/src/loan/context.rs"),
    },
    Form {
        name: "fact-each",
        title: "A fact that reads a table for each element of a list.",
        says: "A fact that reads a table by key for each element of a list the command carries: the frame's `all` or `any` of a field of the command, `command.members.all(|member: MemberId| ..)`, its element's type written, whose closure reads a table by key alone, no walk of a whole table and no other list that reads one. The store answers it as a question of the context's port, as a walk of a whole table, and may read every element's aggregate in one query (`accredit_all_members(command)`). A command whose event issues a command for each element (`each`) carries this fact so that none of those commands is rejected.",
        written: "/// Whether each member of the group joined, as the command says: the fact reads each by\n/// their key.\nexternal Accredit on course, sent by Staff,\n    facts: (command.standing == Membership::Member) == command.members.all(|member: MemberId| match members.get(member) {\n        Some(Joined) | Some(Rewarded) => true,\n        Some(NotJoined) | None => false,\n    }),\n    proved by lemma_accrediting_keeps_the_invariants,\n    shown by a_group_trained_elsewhere_is_accredited;",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "fact-question",
        title: "A fact that asks the store a question written by hand.",
        says: "A fact that asks the store a question written by hand, where no other form says what the fact needs: a call of a helper formula, `spec_joined(members, command)`, given each table it reads, each aggregate alone, `command` and the key, each by its name. Beside it in `verus!` the author writes the formula, a `spec fn` with a doc comment over each table as a `Map` (the document prints it), and its code over each table held in memory, `fn joined(members: &Table<MemberId, Member>, command: Enrol) -> (out: bool) ensures out == spec_joined(members@, command)`. The block makes it a question of the context's port whose `ensures` is the formula over what the store shows, which the port that holds the context in memory answers with the code, proved; a store answers it with the query of its choice.",
        written: "/// Whether the member put on the course joined, as the command says: the fact asks the\n/// store a question written by hand, the helper `spec_joined` and its code `joined`.\nexternal Enrol on course, sent by Staff,\n    facts: (command.standing == Membership::Member) == spec_joined(members, command),\n    shown by a_member_is_put_on_the_course;",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "fact-fields",
        title: "A fact says what each field `from facts` equals, on every way.",
        says: "A fact determines each field `from facts`: on every way through it, under `&&`, in each arm of a `match` and each branch of an `if`, it says once what each field equals, and the working set reads it so before the command is sent (`work::ReadsFacts`, which the block writes for each command that states a fact, through the questions `checks` asks). `command.f == <value>` reads the value; `(command.f == Case) == <condition>` reads `Case` where the condition holds and the other variant where it does not, on a choice of two variants that carry nothing alone. Where what a field equals depends on a state, the `match` stands on the side of the value, with a value in every arm. `true` as an arm, an arm that says nothing of a field another says, and `(command.f == Case) == ..` on a choice of three variants determine nothing, and a field said twice may be said two values: each is refused.",
        written: "external AcceptOffer(id) on applications, sent by Borrower(command.by),\n    facts: ((command.open_loans == OpenLoans::HasOne) == match applications.get(id) {\n        Some(AwaitingKyc(application)) | Some(Scoring(application)) | Some(AwaitingDecision(application))\n        | Some(Offered(application)) | Some(Accepted(application)) | Some(Declined(application))\n        | Some(Expired(application)) =>\n            loans.any(|loan| match loan {\n                Outstanding(open) => open.borrower == application.applicant,\n                NotOpened | Closed => false,\n            }),\n        // Nobody applied: there is no applicant to ask about, and the command is rejected.\n        Some(NotApplied) | None => false,\n    })\n        && ((command.room == BookRoom::HasRoom) == match applications.get(id) {\n            Some(Offered(application)) =>\n                book.receivable.debit.can_add(application.terms.principal)\n                    && book.cash.credit.can_add(application.terms.principal),\n            Some(NotApplied) | Some(AwaitingKyc) | Some(Scoring) | Some(AwaitingDecision)\n            | Some(Accepted) | Some(Declined) | Some(Expired) | None => true,\n        }),\n    proved by lemma_accepting_an_offer_keeps_the_invariants,\n    shown by accepting_an_offer_opens_the_loan_and_posts_it_in_the_same_unit_of_work;",
        host: Host::Quoted("example/lender/domain/src/application/context.rs"),
    },
    Form {
        name: "answered-by",
        title: "Each request, and the commands that may answer it.",
        says: "What the context asks of the outside: each request with a doc comment and the types it carries, then `answered by` and the external commands that may answer it, joined by `|`, or `nothing` where nothing comes back. It is a decision, so it is always written. An answer comes back as a command under the place of its request (`answer` of `trustbelt-application` refuses a command the request does not name there, `NotAnAnswer`, through `Working::answering`); the tie is by the kind of command, not by its key. A name there is an external command of the context, each once, and a row of `waiting` is asked only by a request something answers.",
        written: "requests {\n    /// Ask for a payment of the order.\n    AskPayment(OrderId), answered by RecordPayment;\n    /// Ship the paid order's parcel, of so many items, to its address.\n    Ship(OrderId, Address, Quantity), answered by nothing;\n    /// Say that the order is closed, unpaid.\n    TellClosed(OrderId), answered by nothing;\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "waiting-rows",
        title: "What a state waits for, in the shape of `policies`.",
        says: "What a state waits for, in the shape of `policies`: a group for each aggregate a table holds by key, with its key, and in it a row for every state but the initial and the terminal ones, the state on the left, then what an actor is told while the aggregate stands in it, each value it carries over the key and the state with its type, and the requests that bring the answer, or `nothing` where the state waits for nothing (the actor is told `Done`, and no request is owed); states that wait for nothing share a row, joined by `|`. A timer is a request to the clock. The initial state and the terminal ones have no row, since nothing is awaited before an aggregate stands or after it ends; `waiting: none` is written only where no aggregate has another state. The policy of every event that leaves an aggregate in a state that waits must send the row's requests, but one the aggregate already waited for before the step, with the same arguments, where the command of the step does not answer it.",
        written: "waiting {\n    Order(id) {\n        /// An open order waits for a payment, which the provider was asked for.\n        Open => Payment(id: OrderId), asked by AskPayment(id);\n    }\n    Parcel(id) {\n        // A packed parcel is shipped from outside, and nothing comes back.\n        Packed => nothing;\n    }\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "waiting-two",
        title: "A row of `waiting` that binds its state and is asked by two requests.",
        says: "A row of `waiting` that binds the state, so that what the actor is told and the requests read what it holds, and that is asked by two requests, joined by `,`: the party waited for, and the clock, to wake the aggregate on its due day.",
        written: "/// The application waits for the KYC provider until this day.\nAwaitingKyc(application) => AwaitingKyc(id: ApplicationId, application.due: Day),\n    asked by AskKyc(id), WakeOn(id, application.due);",
        host: Host::Quoted("example/lender/domain/src/application/context.rs"),
    },
    Form {
        name: "issues",
        title: "A row of `policies` that issues several things: `now`, `attempt`, `later`, `outside`.",
        says: "A row of `policies` that issues several things: `now` an internal command in the same unit of work, `attempt` one whose rejection is expected and leaves no trace, `later` an external command put off to a unit of work of its own, `because HotAggregate` or `because UnboundedFanOut`, and `outside` a request. A row names the fields of its event it reads, and the event alone where it reads none; a command that carries nothing is written by its name and key.",
        written: "Collect::Collected { member, price } =>\n    now Take(id) { amount: price },\n    attempt Reward(member),\n    later Settle(TillId::COUNTER) { amount: price } because HotAggregate,\n    outside HandOver(id);",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "each",
        title: "A row of `policies` with `each`: one thing for each element of a list.",
        says: "A row of `policies` that issues one thing for each element of a list its event carries, in the list's order, beside fixed things: `each`, the field of the event that holds the list, and a closure that names the type of each element, as a list's `all` does, and gives what is issued for an element with its word, `now`, `attempt`, `outside` or `later`, read from the element; never an `each`. A row joins any number of fixed things and of `each`, in any order. The commands may go to a different aggregate each, or to one twice, a command issued for each element may lead on at once, and an empty list issues nothing; a request sent for each element does not count as what a state that waits is asked by. The reaction is the stretches joined in order, and the chain the links of each stretch in turn (`lemma_carried_joined`): a stretch for each element is the fold of whole chains over the elements (`lemma_linked_each`), which a proof by hand takes apart one element at a time (`lemma_linked_each_keeps`).",
        written: "Hold::Given { attendees } =>\n    each attendees, |attendee: MemberId| now Certify(attendee),\n    outside PrintCertificates(attendees);",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "invariant",
        title: "An invariant across the aggregates, with a context it refuses.",
        says: "An invariant across the aggregates, named, with after `refuses` a context it refuses, in braces as a state's refused value is: the tables it holds something in, and `rest: empty` for the others. A `forall` names its trigger at its binder, `#![trigger ..]`, which the document leaves out.",
        written: "invariants {\n    /// The shop packs what is paid for and nothing else. Between the steps of a command this is\n    /// broken; after the command it holds again.\n    paid_orders_are_packed: forall |id: OrderId| #![trigger parcels.has(id)]\n        (parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid))\n        && (parcels.has(id) ==> parcels.at(id) is Packed)\n        refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "invariant-helper",
        title: "An invariant that reads a state through a helper formula.",
        says: "An invariant that reads what a state holds, through a helper formula (`spec fn`) written by hand in `verus!` beside the block and given the tables it reads. There a table is a `Map` (`contains_key`, `[key]`), and every state is written with its aggregate's path, `match booking { Booking::NotRequested => true, Booking::Requested(b) => is_member(members, b.member), .. }`: a helper is Verus, where a bare `Requested` would be a name that catches every case. In a `match` the invariant itself writes over what a table holds (`match bookings.at(id) { .. }`), a state is written as in a fact, bare, and the block writes the path.",
        written: "bookings_belong_to_members_and_are_paid: forall |id: BookingId| #![trigger bookings.has(id)]\n    bookings.has(id) ==> belongs_and_is_paid(members, payments, id, bookings.at(id))",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "proved-by",
        title: "A command proved by a lemma written by hand.",
        says: "A command proved by a lemma written by hand, which the block's proof of its one step cannot be: one whose events issue a command at once (`now` or `attempt`), or whose step needs an argument Verus does not find. The lemma is named after `proved by`, before `shown by`.",
        written: "external Collect(id) on bookings, sent by Staff, facts: none,\n    proved by lemma_collecting_keeps_the_invariants,\n    shown by a_collection_is_paid_rewarded_and_settled_later;",
        host: Host::Quoted(GRAMMAR),
    },
];

const TIE_FORMS: &[Form] = &[
    Form {
        name: "fact-read",
        title: "A fact of a tie: a table read by key, or a question the other context opens.",
        says: "The facts of the left's commands that say `facts: tied`, each with its doc comment: the command, its key by name, `:` and a condition in the language of a fact, over the command, its key and the tables the contexts after the left open. A table is read by key alone; a wider read is a question the other context opens, called as its helper formula (`spec_has_joined(members, command.member)`). The unit of work checks each against the other context's store; and each command of the left's examples must state a true fact wherever the other context stands as its `stands` says.",
        written: "facts {\n    /// Whether the member asking joined, as the command says: the fact reads one member by\n    /// their key.\n    Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {\n        Some(Joined) | Some(Rewarded) => true,\n        Some(NotJoined) | None => false,\n    };\n}",
        host: Host::Quoted(HIRE_BOOKINGS_TIE),
    },
    Form {
        name: "now",
        title: "What an event of the left issues into another context at once.",
        says: "The rows of the left's events that issue into the contexts after it, as rows of `policies` are written, each issuing `now` one or several entries they open, in the same unit of work: a rejection there rejects the whole command. Only `now`: for `attempt`, give the entry an event for the case where nothing changes and issue it `now`; for `each`, issue one entry that carries the list and fan it out inside its context; for `later`, issue an entry whose own policy puts the command off. A row's other things stay in the left's own `policies`.",
        written: "policies {\n    Booking(id) {\n        Collect::Collected { member } => now Reward(member);\n    }\n}",
        host: Host::Quoted(HIRE_BOOKINGS_TIE),
    },
    Form {
        name: "across",
        title: "An invariant across the left and one context after it.",
        says: "An invariant across, written as an invariant of a context is, over the left's tables and those of one context after it, with the context it refuses after `refuses`, whose tables are of both. One across three contexts is stated pairwise, or the contexts merged. The block proves that every command of the left, every command and entry of the other, and every entry, keeps it; where an example relies on something the entries do not keep, `stands` says it, or the rule belongs to the context that owns the table.",
        written: "invariants {\n    /// Every member on a seat joined.\n    seats_are_taken_by_members: forall |id: SeatId| #![trigger seats.has(id)]\n        seats.has(id) ==> match seats.at(id) {\n            Taken(seat) => spec_has_joined(members, seat.member),\n            Finished(seat) => spec_has_joined(members, seat.member),\n            Awarded(seat) => spec_has_joined(members, seat.member),\n            NotTaken => true,\n        }\n        refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, rest: empty },\n}",
        host: Host::Quoted(HIRE_COURSES_TIE),
    },
    Form {
        name: "proved-by",
        title: "The lemmas written by hand where the tie's own proof does not go.",
        says: "The block proves every command of the left whose chain stays in it, step by step, the frame carrying each step along the chain (`lemma_left_runs_calm_kept`); every command of a context after the left, the same way (`lemma_chain_keeps`); and a crossing whose chain in the left is a line: each event of each command issues one command of the left at once, first in its row, and the last issues nothing at once in the left and one entry for each row of the tie. Any other names its lemma: `<Command> proved by lemma_..;`, or `<Context>::<Command> proved by lemma_..;` for a command of another context, generic in what follows (`<T: Open, F1: Finds<Members, T>>`), taking the pair `Both<Left, T, LeftTie<F1>>`, the key and the command, requiring `both.sound()` and its facts true, ensuring the frame's `faithful(both, ..)`: the template on `trustbelt docs blocks tie proofs`. The frame's lemmas are public.",
        written: "/// What ties the bookings to the members.\ntie of Bookings to Members;\n\nfacts: none,\n\npolicies: none,\n\ninvariants: none,\n\nproofs {\n    Collect proved by lemma_collecting_rewards_the_member;\n}",
        host: Host::Itself,
    },
    Form {
        name: "open",
        title: "What a context opens to the contexts tied to it, written last.",
        says: "The last field of a context joined with others, in a domain of several each its own crate (`trustbelt docs blocks tie joins`). `tables` are the tables a tie may read, in a fact or an invariant across; `questions` the questions written by hand a fact of a tie may ask of the store (the helper formula `spec_<name>` over the tables named, each value with its type, and its code `<name>` written in `verus!`), each a method of the context's port; `entries` the internal commands a tie issues into the context at once, each with where it is taken; `stage` the scenario after which `stands` holds, what the examples of the contexts tied to it suppose of it, which every entry keeps. Each is written, `none` where empty and `stands: nothing`; a context joined that opens nothing writes `open: nothing,`. The block proves each entry: taken where admitted, it is carried out whole, leaves the context sound and keeps what stands. A context without `open` is not joined.",
        written: "open {\n    tables: members,\n    questions {\n        /// Whether a member joined, rewarded or not.\n        spec_has_joined(members, member: MemberId);\n    }\n    entries {\n        /// Rewards a member who joined.\n        Reward(id) where match members.get(id) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n        /// Certifies a member who joined.\n        Certify(id) where match members.get(id) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n    }\n    stage: after a_member_joins,\n    stands: match members.get(MemberId(1)) {\n        Some(Joined) | Some(Rewarded) => true,\n        Some(NotJoined) | None => false,\n    },\n}",
        host: Host::Quoted(HIRE_MEMBERS),
    },
    Form {
        name: "open-entry",
        title: "An entry another context issues at once, where it is admitted.",
        says: "An entry: an internal command of the context, its key by name, `where` and the condition, in the language of a fact over the tables, the key and `command`, under which a tie may issue it. The block proves an entry whose events issue nothing at once; another names its lemma after `proved by`, whose `ensures` is the frame's `Open::entered` over the context and the command's key and command: `carried(..) matches Ok(done) && done.context.sound() && (members.stands() ==> done.context.stands())`. An entry's chain stays in its context: a further command is issued from the context that issues the entry, or put off inside the entered one.",
        written: "/// Certifies a member who joined.\nCertify(id) where match members.get(id) {\n    Some(Joined) | Some(Rewarded) => true,\n    Some(NotJoined) | None => false,\n};",
        host: Host::Quoted(HIRE_MEMBERS),
    },
    Form {
        name: "fact-tied",
        title: "A fact a tie states of another context: `facts: tied`.",
        says: "A command whose fact is about another context's tables says `facts: tied`, and the tie of its context states it (`trustbelt docs blocks tie fact-read`); one that says something of its own tables too writes `facts: <condition> and tied`. Alone, in its context, the field `from facts` the tie holds true is free; in the joined context the unit of work reads it in the other context's store. A command put off carries none. The row has a doc comment only where it states a fact of its own.",
        written: "external Ask(id) creates bookings, sent by Customer(command.member), facts: tied,\n    shown by a_member_asks;",
        host: Host::Quoted(HIRE_BOOKINGS),
    },
    Form {
        name: "joins",
        title: "Several contexts joined into one bounded context, in order.",
        says: "Contexts, each its own crate proved alone, joined into one bounded context, in a crate that depends on them and their ties: in order, each tied only to contexts listed after it. Every row but the last says by which tie (`tied by <Context>Tie`) or `untied`; the last says neither. Every context writes `open`; a tie of a context joined is never left out. At most 60 contexts; a `joins` of joins is not built, merge two contexts instead. Last, `theorems` names the theorems about the whole written by hand in this crate, or says `theorems: none,` (`trustbelt docs blocks tie theorems`); a `scenario!` is of one context, and a crate that joins holds none. The block writes the whole as the frame's pairs, the three theorems of the whole, its working set over each context's port (`<Name>Working`), and an enum of each kind of thing, a variant for each context, with its conversions. A crate starts as `trustbelt new <name> --joins <crate>,..`.",
        written: "/// The tool hire: its bookings, its safety course, its racks and its members as one bounded\n/// context.\nHire joins {\n    Bookings tied by BookingsTie,\n    Courses tied by CoursesTie,\n    Racks untied,\n    Members,\n}\ntheorems {\n    lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined,\n    lemma_every_history_rewards_whoever_collected,\n}",
        host: Host::Quoted(HIRE_JOINED),
    },
    Form {
        name: "theorems",
        title: "A theorem about the whole, written by hand and named in `theorems`.",
        says: "What the invariants across give of the whole is no scenario's, which is of one context: it is a theorem, a `proof fn` written by hand in the crate of the `joins`, named in `theorems`. The whole is the frame's pairs, the first context and the rest: `whole.left` is the first context, `whole.right.left` the second, and the last is `whole.right..right`. Its `sound()` holds every invariant of every context and every invariant across, so a theorem of a whole that is sound, or of a history of commands of the whole, which reaches a sound whole (`<name>_every_history_reaches_a_sound_context`), reads them as they are written; the theorems of the tool hire, as its `joins` names them, and their statements below.",
        written: "theorems {\n    lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined,\n    lemma_every_history_rewards_whoever_collected,\n}",
        host: Host::Quoted(HIRE_JOINED),
    },
];

const HIRE_MEMBERS: &str = "example/hire/members/src/lib.rs";
const HIRE_BOOKINGS: &str = "example/hire/bookings/src/lib.rs";
const HIRE_BOOKINGS_TIE: &str = "example/hire/bookings-tie/src/lib.rs";
const HIRE_COURSES_TIE: &str = "example/hire/courses-tie/src/lib.rs";
const HIRE_JOINED: &str = "example/hire/hire/src/lib.rs";

const PART_FORMS: &[Form] = &[Form {
    name: "named",
    title: "Where the block that declares the context names the part.",
    says: "Where the block that declares the context names the part: by the path of its module from the crate's root and its name. That block, too, writes only the fields it holds something in; of `commands`, `requests`, `waiting`, `policies` and `invariants`, one that no block of the context holds anything in is written `<field>: none` once, there.",
    written: "parts:\n    crate::person::people,\n    crate::application::context::applications,\n    crate::loan::context::loans,\n    crate::ledger::book,",
    host: Host::Quoted("example/lender/domain/src/context.rs"),
}];

const SCENARIO_FORMS: &[Form] = &[
    Form {
        name: "after",
        title: "A scenario that starts where another ends, and `then` says what changed.",
        says: "A scenario that starts where another ends, in its `then`: a history of commands from `initial`. `then` says what changed: in each table it names, the aggregates the command and its chain changed or created; everything else is as it was in `given`. An aggregate that stays in its state writes the fields that changed and `..before` for the rest; one that moves to another state is written whole; a list of keys that changed is written whole. `then: nothing,` where nothing changed. The block proves that each row, and each field beside `..before`, differs from what `given` held.",
        written: "given:   after an_order_is_placed_and_its_payment_asked_for,\nwhen:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\nthen:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "let",
        title: "`let` names a value two places of a scenario or more write.",
        says: "`let` at the top of a scenario names a value two places of it or more write; a field written alone, `{ address }`, takes the value of that name. A name used once or never is refused, and a short key such as `OrderId(7)` is better written out. A scenario does not see another scenario's names.",
        written: "let address = Address(\"12 Mill Lane\");\nlet lines   = Lines([Line { item: ItemId(3), quantity: Quantity(2) }]);\ngiven:   initial,\nwhen:    Buyer(BuyerId(1)) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines },",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "waiting",
        title: "What the actor is told while the aggregate waits; the lists always written.",
        says: "What the actor is told while the aggregate waits (`waiting`). `events`, `outside` and `reply` are written in every scenario carried out, `[]` where a list is empty; an ending states values and calls no operation, so that it checks the operations of the domain rather than computing them again.",
        written: "reply:   Waiting(Payment(OrderId(7))),",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "put-off",
        title: "A command put off, with its reason; a long list one entry a line.",
        says: "A command put off, with its reason. `later` is written only where the chain puts a command off. A list too long for a line is written one entry a line.",
        written: "events:  [\n    Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) },\n    Payment(BookingId(1)): Take::Taken { amount: Money(5) },\n    Member(MemberId(1)): Reward::Rewarded,\n],\noutside: [HandOver(BookingId(1))],\nlater:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "supposing",
        title: "A context written out and supposed, and `rejected: ChainRejected`.",
        says: "A context no command need reach, written out and said to be supposed: the rows it supposes, and last `rest: after <scenario>`, the context that scenario ends in with these rows put in, or `rest: empty`, every other table empty. Only a scenario no `shown by` names may suppose its context. `rejected: ChainRejected` ends one whose command is carried out and a command its chain issues at once is rejected, which rejects the whole command: never in a context a command reaches, which is sound.",
        written: "given:    supposing Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed_and_its_payment_asked_for },\nwhen:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },\nrejected: ChainRejected,",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "rejected",
        title: "A command rejected by its own decision, with its error.",
        says: "A command rejected by its own decision, with the error and what it carries: the chain gives the command's case of the context's `Rejection`, `Rejection::Repay(RepayError::MoreThanOwed { owed: Paise(3000000) })`, which the block proves.",
        written: "rejected: Repay::MoreThanOwed { owed: Paise(3000000) },",
        host: Host::Quoted("example/lender/domain/src/scenarios.rs"),
    },
    Form {
        name: "not-found",
        title: "A command refused since no aggregate stands under its key.",
        says: "A command the frame refuses before any decision, since no aggregate stands under its key: `Rejection::NotFound`. Where its own decision rejects it, the scenario names the error, and the block proves that it does not.",
        written: "when:     Staff sends Review(BookingId(9)) { verdict: Verdict::Quote, price: Money(5) },\nrejected: NotFound,",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "already-exists",
        title: "A command that creates, refused since an aggregate stands under its key.",
        says: "A command that creates, refused before any decision since an aggregate stands already under its key: `Rejection::AlreadyExists`.",
        written: "when:     Staff sends Join(MemberId(1)) { card: Card(30), card_use: CardUse::Free },\nrejected: AlreadyExists,",
        host: Host::Quoted(GRAMMAR),
    },
    Form {
        name: "untrue",
        title: "A command whose facts are not true of `given`.",
        says: "A command whose facts are not true of `given`: the unit of work turns it away before any step.",
        written: "when:  Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {\n    by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,\n},\nuntrue,",
        host: Host::Quoted("example/lender/domain/src/scenarios.rs"),
    },
    Form {
        name: "unauthorized",
        title: "An actor who may not send the command, turned away.",
        says: "An actor who may not send the command is turned away, whatever the context: no `given`.",
        written: "/// Only the payment provider records a payment; a buyer who sends one is turned away.\nan_actor_without_the_permit_is_turned_away {\n    when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },\n    unauthorized,\n}",
        host: Host::Quoted(SHOP),
    },
    Form {
        name: "alone",
        title: "A command to an aggregate alone, sent with no key.",
        says: "A command to an aggregate alone, sent with no key.",
        written: "when:    Accountant(StaffId(3)) sends Adjust { by: StaffId(3), adjustment: Adjustment::CapitalPaidIn, amount: Paise(10000000) },",
        host: Host::Quoted("example/lender/domain/src/scenarios.rs"),
    },
];

/// What the reference says of a block but its example, in the order of [`Reference`]'s fields.
type Said = (
    &'static str,
    &'static str,
    &'static str,
    Option<(&'static str, &'static str)>,
    &'static [Field],
    usize,
    &'static [Form],
    &'static str,
);

/// The reference of `name`, one of `BLOCKS`.
pub(crate) fn reference(name: &str) -> Option<Reference> {
    let (macro_name, summary, says, head, fields, indent, forms, next): Said = match name {
        "value_objects" => (
            "value_objects",
            "`value_objects!`: every number and text a domain holds, each a type with a name.",
            "Every number and every text of a domain has a type, with a name and a meaning: a number, a choice, a record, a text or a list. Outside it no bare number or text is written (the rule `literals`), and no value is taken apart with `.0` (the rule `inside`); a field, a key or a parameter is never a bare `bool`, integer or text. Example data (`examples`, the value a state `refuses`, the context an invariant of the context `refuses`, `scenario!`) writes a value with its number, `ItemId(1)`.",
            None,
            &[],
            4,
            VALUE_OBJECTS_FORMS,
            "An aggregate holds these values in its states: `trustbelt docs blocks aggregate`.",
        ),
        "aggregate" => (
            "aggregate",
            "`aggregate!`: an aggregate, its states, what each holds, its invariant, which follow which.",
            "An aggregate is a container of its states: each says what it holds and the invariant that holds there, and a state with an invariant gives a value of it that the invariant refuses. Its events are those of the commands that change it (`handles`).",
            Some((
                "states",
                "its name and its states, each with a doc comment and what it holds; a state with an invariant writes after it `refuses` and the fields of a value of that state the invariant refuses, a state without one writes neither. An aggregate of one state writes `of one state` after its name, and what it holds",
            )),
            crate::aggregate::FIELDS,
            4,
            AGGREGATE_FORMS,
            "Each command it handles is a `command!`: `trustbelt docs blocks command`.",
        ),
        "command" => (
            "command",
            "`command!`: a command, its events, its errors, the decision, and an example of each.",
            "A command is a request to do something, and it can be rejected. Its block says what can come of it: each event with its arrow, from the state it starts at to the state it leads to, each error, the decision, and an example of each event and each error. Who may send it is the bounded context's to say.",
            Some((
                "head",
                "its name, the fields it carries in braces (each a value of `value_objects!`; nothing for a command that carries none), and `creates` or `changes` and the aggregate, which names it in `handles`",
            )),
            crate::command::FIELDS,
            4,
            COMMAND_FORMS,
            "The bounded context routes it and says who sends it: `trustbelt docs blocks bounded_context`.",
        ),
        "bounded_context" => (
            "bounded_context",
            "`bounded_context!`: the tables, who sends what, requests, what waits, policies, invariants.",
            "The bounded context holds every aggregate in a table, says who may send each command, the policy of each event, what each state waits for, and the invariants across the aggregates. A command and everything its policies issue at once (`now`, `attempt`) is one unit of work.",
            Some((
                "tables",
                "its name and its tables: each a name, the aggregate it holds and the type of its key, a value of `value_objects!`",
            )),
            crate::bounded_context::FIELDS,
            4,
            CONTEXT_FORMS,
            "A context written in parts writes `parts:` after its tables, and in this block and its parts each field only where it holds something: `trustbelt docs blocks part`. A domain of several contexts ties and joins them: `trustbelt docs blocks tie`. Each external command names its scenario after `shown by`: `trustbelt docs blocks scenario`.",
        ),
        "part" => (
            "bounded_context",
            "A part of a `bounded_context!`, written in another file of the crate.",
            "A part of a bounded context: the same block, `bounded_context!`, written in another file of the crate beside its aggregates, and gathered into the block that declares the context, which names it in `parts`. The tables, `parts` and `actors` stand in the declaring block alone. A part writes only the fields it holds something in, each as in the declaring block, and never `<field>: none`; a name a part uses is imported where the declaring block stands, and a proof by hand a part names stands in the part's file.",
            Some(("head", "its name and the context it is a part of")),
            crate::bounded_context::PART_FIELDS,
            4,
            PART_FORMS,
            "Where no block of the context holds anything in a field, the block that declares it writes `<field>: none,` once. The fields are written as in the declaring block: `trustbelt docs blocks bounded_context`.",
        ),
        "tie" => (
            "bounded_context",
            "A tie of a context to contexts after it, and the forms of a domain of several contexts.",
            "A tie, in a crate that depends on the crates of the contexts it names: the head `tie of <Left> to <Context>, ..;`, then `facts`, `policies`, `invariants` and `proofs`, each written, `none` where empty. It reads what the contexts after the left open, and only that; tables are named bare, and two contexts that hold a table of one name are refused at `to`. Ties run one way: the contexts after `to` stand after the left in the `joins`. The block writes the tie's type, `<Left>Tie`, generic in where each context stands, its proofs and its code, and a crate imports the contexts it names (`use members::Members;`), which brings the macro each writes of its name. A crate starts as `trustbelt new <name> --tie-of <crate> --to <crate>`.",
            Some((
                "head",
                "its doc comment and `tie of <Left> to <Context>, ..;`",
            )),
            crate::tie::TIE_FIELDS,
            4,
            TIE_FORMS,
            "A context joined writes `open` last (`trustbelt docs blocks tie open`), and the contexts are joined by `joins` (`trustbelt docs blocks tie joins`); every other field of a context is written as in `trustbelt docs blocks bounded_context`.",
        ),
        "scenario" => (
            "scenario",
            "`scenario!`: one command carried out in a stated context, and all that comes of it, proved.",
            "A scenario is one command carried out in a stated bounded context, and all that comes of it, proved on concrete values. A domain crate holds no test: what a test would show is a scenario. Each external command names one after `shown by` in its row of `commands`, in which a permitted actor sends it and its chain is carried out, and each row of `policies` that issues something has its event in the `events` of one.",
            Some((
                "head",
                "its doc comment and its name, a function's name in small words",
            )),
            crate::scenario::FIELDS,
            8,
            SCENARIO_FORMS,
            "A scenario ends in `then` and the fields after it, in `rejected: ..`, in `untrue` or in `unauthorized`, as its forms show.",
        ),
        _ => return None,
    };
    Some(Reference {
        name: BLOCKS.iter().find(|b| **b == name)?,
        macro_name,
        summary,
        says,
        head,
        fields,
        indent,
        example: example_of(name),
        forms,
        next,
    })
}

/// The lines of `example` that write the field `key`: from the line that starts it, at `indent`
/// spaces, to the line before the next field or the end, blank lines at the end dropped.
pub(crate) fn field_text(example: &str, key: &str, keys: &[&str], indent: usize) -> Option<String> {
    let lines: Vec<&str> = example.lines().collect();
    let starts = |line: &str, key: &str| {
        line.len() > indent
            && line[..indent].trim().is_empty()
            && line[indent..].starts_with(key)
            && line[indent + key.len()..]
                .chars()
                .next()
                .is_some_and(|c| c == ':' || c == ' ')
    };
    let first = lines.iter().position(|line| starts(line, key))?;
    let end = lines[first + 1..]
        .iter()
        .position(|line| {
            keys.iter().any(|other| starts(line, other))
                || (!line.trim().is_empty() && line.len() - line.trim_start().len() < indent)
        })
        .map_or(lines.len(), |at| first + 1 + at);
    let mut written: Vec<&str> = lines[first..end].to_vec();
    while written.last().is_some_and(|line| line.trim().is_empty()) {
        written.pop();
    }
    Some(unindented(&written.join("\n"), indent))
}

/// The lines of `example` before its first field: what the head writes.
pub(crate) fn head_text(example: &str, first: &str, indent: usize) -> String {
    let lines: Vec<&str> = example.lines().collect();
    let end = lines
        .iter()
        .position(|line| {
            line.len() > indent
                && line[..indent].trim().is_empty()
                && line[indent..].starts_with(first)
        })
        .unwrap_or(lines.len());
    let mut written: Vec<&str> = lines[..end].to_vec();
    while written.last().is_some_and(|line| line.trim().is_empty()) {
        written.pop();
    }
    unindented(&written.join("\n"), 4)
}

/// `text` with `indent` spaces taken off the start of each line that has them.
fn unindented(text: &str, indent: usize) -> String {
    let cut = " ".repeat(indent);
    text.lines()
        .map(|line| line.strip_prefix(&cut).unwrap_or(line.trim_start()))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `text` as a fenced block of Rust, each line indented by `indent` spaces.
fn fenced(text: &str, indent: &str) -> String {
    let mut out = format!("{indent}```rust\n");
    for line in text.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            out.push_str(&format!("{indent}{line}\n"));
        }
    }
    out.push_str(&format!("{indent}```\n"));
    out
}

/// One page of a block's reference: the word that names it, what it holds in a short sentence,
/// and its text, Markdown that reads as text in a terminal.
pub struct Part {
    pub name: String,
    pub summary: String,
    pub text: String,
}

/// What `trustbelt docs blocks <block>` prints of a block: what it is for in a short sentence and
/// in full, and its pages: the block whole, its head, each field in order, and every other form,
/// each one the block's own macro expands.
pub struct Explained {
    pub summary: &'static str,
    pub says: String,
    pub parts: Vec<Part>,
}

/// The example domain a form is quoted from, by the file it stands in, as a reader knows it.
fn quoted_from(path: &str) -> &'static str {
    if path.starts_with("example/shop/") {
        "the shop"
    } else if path.starts_with("example/grammar/") {
        "the tool hire"
    } else if path.starts_with("example/hire/") {
        "the tool hire of several contexts"
    } else {
        "the lender"
    }
}

/// The first clause of what a field decides, up to its first `:` or `;` outside code, ending in
/// a full stop: the line that lists the field's page, after the field's name.
fn first_clause(text: &str) -> String {
    let mut code = false;
    let mut end = text.len();
    for (at, c) in text.char_indices() {
        match c {
            '`' => code = !code,
            ':' | ';' if !code => {
                end = at;
                break;
            }
            _ => {}
        }
    }
    format!("{}.", text[..end].trim())
}

/// The reference of `name`, one of `BLOCKS`, a page at a time.
pub fn explained(name: &str) -> Option<Explained> {
    let reference = reference(name)?;
    let says = format!("{}\n\n{}", reference.says, reference.next);
    let mut parts = Vec::new();
    let whole = if reference.name == "part" {
        "This part, the lender's book:".to_string()
    } else if reference.name == "tie" {
        "This tie, of the tool hire's bookings to its members:".to_string()
    } else {
        "As `trustbelt new desk` writes it:".to_string()
    };
    parts.push(Part {
        name: "whole".to_string(),
        summary: "The block whole, with a field of each kind.".to_string(),
        text: format!(
            "{whole}\n\n{}",
            fenced(
                &format!("{}! {{\n{}}}", reference.macro_name, reference.example),
                ""
            )
        ),
    });
    let keys: Vec<&str> = reference.fields.iter().map(|f| f.key).collect();
    if let Some((word, head)) = reference.head {
        let first = keys.first().copied().unwrap_or("");
        parts.push(Part {
            name: word.to_string(),
            summary: format!("The head: {}", first_clause(head)),
            text: format!(
                "The head, before the first field: {head}.\n\n{}",
                fenced(&head_text(&reference.example, first, reference.indent), "")
            ),
        });
        for (at, field) in reference.fields.iter().enumerate() {
            let place = match (at, reference.name) {
                (0, _) => format!("After the head, first: `{}`.", field.key),
                (_, "part") => format!(
                    "After `{}`, where the part holds something in it: `{}`.",
                    keys[at - 1],
                    field.key
                ),
                _ => format!("After `{}`: `{}`.", keys[at - 1], field.key),
            };
            let mut text = format!("{place} It holds {}.\n", field.decides);
            if reference.name == "tie" && field.key == "proofs" {
                text.push_str(TIE_PROOF_TEMPLATE);
            }
            if let Some(written) =
                field_text(&reference.example, field.key, &keys, reference.indent)
            {
                text.push('\n');
                text.push_str(&fenced(&written, ""));
            }
            parts.push(Part {
                name: field.key.replace(' ', "-"),
                summary: format!("`{}`: {}", field.key, first_clause(field.decides)),
                text,
            });
        }
    }
    for form in reference.forms {
        let from = match form.host {
            Host::Itself => String::new(),
            Host::Quoted(path) => format!(" From {}:", quoted_from(path)),
        };
        let mut text = format!("{}{from}\n\n{}", form.says, fenced(form.written, ""));
        if reference.name == "tie" && form.name == "proved-by" {
            text.push_str(TIE_PROOF_TEMPLATE);
        }
        if reference.name == "tie" && form.name == "theorems" {
            text.push_str(TIE_THEOREM_TEMPLATE);
        }
        parts.push(Part {
            name: form.name.to_string(),
            summary: form.title.to_string(),
            text,
        });
    }
    Some(Explained {
        summary: reference.summary,
        says,
        parts,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The repository this crate is developed in, where the example domains stand.
    fn repository() -> std::path::PathBuf {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    /// `text` with every run of spaces and line breaks one space.
    fn spaced(text: &str) -> String {
        text.split_whitespace().collect::<Vec<_>>().join(" ")
    }

    /// What the macro `name` makes of the inside of a block, or its refusal.
    fn expanded(name: &str, inside: &str) -> Result<proc_macro2::TokenStream, String> {
        let tokens: proc_macro2::TokenStream = inside.parse().map_err(|e| format!("{e}"))?;
        let expanded = match name {
            "value_objects" => crate::expand_value_objects(tokens),
            "aggregate" => crate::expand_aggregate(tokens),
            "command" => crate::expand_command(tokens),
            "bounded_context" => crate::expand_bounded_context(tokens),
            "scenario" => crate::expand_scenario(tokens),
            other => return Err(format!("no block `{other}!`")),
        };
        expanded.map_err(|error| error.to_string())
    }

    /// The inside of every `name!` block of `text`.
    fn blocks<'a>(text: &'a str, name: &str) -> Vec<&'a str> {
        let mut out = Vec::new();
        let mut rest = text;
        while let Some(inside) = inside(rest, name) {
            out.push(inside);
            let at = rest.find(inside).unwrap_or(0) + inside.len();
            rest = &rest[at..];
        }
        out
    }

    /// The complete example of each block expands, the template's and the part's, and the part is
    /// the lender's as written.
    #[test]
    fn each_complete_example_expands() {
        for name in BLOCKS {
            let reference = reference(name).expect("a reference of each block");
            assert!(
                !reference.example.is_empty(),
                "no complete example of `{name}`"
            );
            if let Err(refused) = expanded(reference.macro_name, &reference.example) {
                panic!("the complete example of `{name}` is refused: {refused}");
            }
        }
        let ledger =
            std::fs::read_to_string(repository().join("example/lender/domain/src/ledger.rs"))
                .expect("the lender's ledger");
        assert!(
            blocks(&ledger, "bounded_context")
                .iter()
                .any(|block| spaced(block) == spaced(PART_EXAMPLE)),
            "the part the reference shows is no longer the lender's `book`, as \
             `example/lender/domain/src/ledger.rs` writes it"
        );
        let tie =
            std::fs::read_to_string(repository().join("example/hire/bookings-tie/src/lib.rs"))
                .expect("the tool hire's tie of its bookings");
        assert!(
            blocks(&tie, "bounded_context")
                .iter()
                .any(|block| spaced(block) == spaced(TIE_EXAMPLE)),
            "the tie the reference shows is no longer the tool hire's of its bookings, as \
             `example/hire/bookings-tie/src/lib.rs` writes it"
        );
        assert!(
            !template("Desk", "desk").contains("__"),
            "a placeholder of the template is left"
        );
    }

    /// Each field of each block stands in its complete example, at its place, in the order of the
    /// block's table; and the head is written before it.
    #[test]
    fn each_field_stands_in_the_complete_example() {
        for name in BLOCKS {
            let reference = reference(name).expect("a reference of each block");
            let keys: Vec<&str> = reference.fields.iter().map(|f| f.key).collect();
            let mut last = 0;
            for key in &keys {
                // A part writes only the fields it holds something in, a scenario `later` only
                // where its chain puts a command off, and `proved by` only where no walk of the
                // block takes its chain.
                let Some(text) = field_text(&reference.example, key, &keys, reference.indent)
                else {
                    assert!(
                        name == "part"
                            || (name == "scenario" && (*key == "later" || *key == "proved by")),
                        "`{key}` is not written in the example of `{name}`"
                    );
                    continue;
                };
                let at = reference
                    .example
                    .find(text.lines().next().unwrap_or_default().trim())
                    .unwrap_or_default();
                assert!(at >= last, "`{key}` of `{name}` stands out of order");
                last = at;
            }
            if reference.head.is_some() {
                let head = head_text(&reference.example, keys[0], reference.indent);
                assert!(
                    !head.trim().is_empty(),
                    "no head in the example of `{name}`"
                );
            }
        }
    }

    /// The text a form is quoted from: a file of an example, or each file of the example's
    /// directory, `.rs` file by file, its blocks one after another.
    fn quoted_text(path: &str) -> String {
        let at = repository().join(path);
        if !path.ends_with('/') {
            return std::fs::read_to_string(&at).unwrap_or_else(|_| panic!("no file {path}"));
        }
        let mut files = Vec::new();
        let mut dirs = vec![at];
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap_or_else(|_| panic!("no directory {path}")) {
                let entry = entry.expect("an entry of the directory");
                let found = entry.path();
                if found.is_dir() {
                    dirs.push(found);
                } else if found.extension().is_some_and(|e| e == "rs") {
                    files.push(found);
                }
            }
        }
        files.sort();
        files
            .iter()
            .map(|file| {
                let text = std::fs::read_to_string(file).expect("a file of the example");
                // The blocks of the file, without its inner doc comments, so that the files
                // joined parse as one.
                text.lines()
                    .filter(|line| !line.starts_with("//!"))
                    .collect::<Vec<_>>()
                    .join("\n")
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    /// Every other form the reference prints is expanded by its block: alone, or in the block of
    /// the example it is quoted from, where it stands as written but for the spaces.
    #[test]
    fn each_form_expands_in_its_block() {
        let mut refused = Vec::new();
        for name in BLOCKS {
            let reference = reference(name).expect("a reference of each block");
            for form in reference.forms {
                let first = form.written.lines().next().unwrap_or_default();
                let outcome = match form.host {
                    Host::Itself => expanded(reference.macro_name, form.written).map(|_| ()),
                    Host::Quoted(path) => {
                        let text = quoted_text(path);
                        let written = spaced(form.written);
                        match blocks(&text, reference.macro_name)
                            .into_iter()
                            .find(|block| spaced(block).contains(&written))
                        {
                            Some(block) => expanded(reference.macro_name, block).map(|_| ()),
                            None => Err(format!("it does not stand in a block of {path}")),
                        }
                    }
                };
                if let Err(why) = outcome {
                    refused.push(format!("`{name}`, the form `{first}`: {why}"));
                }
            }
        }
        assert!(refused.is_empty(), "{}", refused.join("\n"));
    }

    /// The pages of each block hold its complete example and every form, each page under a word
    /// of its own.
    #[test]
    fn each_reference_prints_its_example_and_its_forms() {
        for name in BLOCKS {
            let explained = explained(name).expect("a reference of each block");
            let printed: String = explained
                .parts
                .iter()
                .map(|part| part.text.as_str())
                .collect();
            let reference = reference(name).expect("a reference of each block");
            for form in reference.forms {
                let first = form.written.lines().next().unwrap_or_default();
                assert!(printed.contains(first), "`{name}` does not print `{first}`");
            }
            assert!(printed.contains(&format!("{}! {{", reference.macro_name)));
            let mut words = std::collections::BTreeSet::new();
            for part in &explained.parts {
                assert!(
                    words.insert(part.name.as_str()),
                    "`{name}` has two pages named `{}`",
                    part.name
                );
                assert!(
                    part.name
                        .chars()
                        .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-'),
                    "`{}` of `{name}` is not a word of small letters",
                    part.name
                );
                assert!(!part.summary.is_empty() && part.summary.ends_with('.'));
            }
        }
        assert!(explained("unknown").is_none());
    }
}
