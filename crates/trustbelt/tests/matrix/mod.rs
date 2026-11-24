//! The matrix of an author's mistakes, one table: each row a small edit of one of the examples,
//! the gate of `trustbelt check` that must stop it, and where its first message stands and how it
//! begins (the rule, or the start of an error). A mistake whose first message does not teach yet
//! is in the table too, marked so, with the message it gives today, and the mark goes with the
//! change. The whole of each first message (a finding of a rule, or the first line of an error)
//! is kept in `tests/mistakes.txt`, so that a test fails when any first message changes, for
//! better or worse: write it again with `MISTAKES=overwrite`, and read the diff. It promises, of
//! each mistake not marked, that the first message stands at the author's line, names the rule or
//! the block and says what to write, before Verus wherever no proof is needed to see the mistake.
//!
//! Two harnesses read the table. The rows the gate `rules` stops are made in copies of the
//! repository and read in-process, by the function the gate calls (`known_tests` in
//! `src/rules.rs`); every other row, and the first row of each rule, is made in a copy and run
//! through the binary, `trustbelt check -p <example>` (`tests/mistakes.rs`). The file is read by
//! both, and left out of the published package.

// Each harness reads its part of what is declared here.
#![allow(dead_code)]

/// The examples' files the rows edit.
pub const SHOP: &str = "example/shop/domain/src/lib.rs";
pub const SHOP_MANIFEST: &str = "example/shop/domain/Cargo.toml";
pub const GRAMMAR: &str = "example/grammar/domain/src/lib.rs";
pub const LENDER: &str = "example/lender/domain/src/lib.rs";
pub const LENDER_CONTEXT: &str = "example/lender/domain/src/context.rs";
pub const LENDER_PERSON: &str = "example/lender/domain/src/person.rs";
pub const LENDER_LOANS: &str = "example/lender/domain/src/loan/context.rs";
pub const LENDER_REPAY: &str = "example/lender/domain/src/loan/repay.rs";
pub const LENDER_SCENARIOS: &str = "example/lender/domain/src/scenarios.rs";
pub const LENDER_APPLICATIONS: &str = "example/lender/domain/src/application/context.rs";

/// The file that keeps the whole first message of each row, under the tool's directory.
pub const KEPT: &str = "tests/mistakes.txt";

/// The example a mistake is made in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Example {
    Shop,
    Grammar,
    Lender,
}

impl Example {
    pub fn package(self) -> &'static str {
        match self {
            Example::Shop => "shop-domain",
            Example::Grammar => "grammar-domain",
            Example::Lender => "lender-domain",
        }
    }
}

/// The gate of `trustbelt check` that stops a mistake. A mistake Verus stops is made in the batch
/// of its number, with the others of that batch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Gate {
    Format,
    Rules,
    Clippy,
    Verify(u8),
}

impl Gate {
    pub fn name(self) -> &'static str {
        match self {
            Gate::Format => "format",
            Gate::Rules => "rules",
            Gate::Clippy => "clippy",
            Gate::Verify(_) => "verify",
        }
    }

    /// The number of the batch of a mistake Verus stops.
    pub fn batch(self) -> Option<u8> {
        match self {
            Gate::Verify(number) => Some(number),
            Gate::Format | Gate::Rules | Gate::Clippy => None,
        }
    }

    /// Whether the gate needs the crate built: the mistakes it stops share one copy that builds.
    pub fn builds(self) -> bool {
        match self {
            Gate::Format | Gate::Rules => false,
            Gate::Clippy | Gate::Verify(_) => true,
        }
    }
}

/// Whether the first message teaches: in the words of the block or of the tool, at the author's
/// line, with what to write. `NotYet` is a defect that `BACKLOG.md` holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Taught {
    Yes,
    NotYet,
}

/// One edit: `old`, which occurs exactly once in `file`, becomes `new`.
pub struct Edit {
    pub file: &'static str,
    pub old: &'static str,
    pub new: &'static str,
}

/// One mistake of an author, and where the first message `trustbelt check` gives for it stands.
pub struct Mistake {
    pub name: &'static str,
    pub example: Example,
    pub edits: &'static [Edit],
    pub gate: Gate,
    /// Where the first message stands, in the files as the edits leave them: the file, and the
    /// first line holding the last text there, after the line where the middle text first
    /// stands, or anywhere when the middle text is empty (then the last text stands once).
    pub at: (&'static str, &'static str, &'static str),
    /// How the first message begins: the rule, for the gate `rules`; the start of the error
    /// (`error`, `error[E0599]`) for the compiler and Verus.
    pub by: &'static str,
    pub taught: Taught,
}

/// A finding a row's run holds after its first, which no row of its own meets first: the mistake
/// that reaches it is found first at an earlier line, by another rule or by what the mistake
/// leaves out (a row of `policies` written elsewhere leaves its own place empty). The gate prints
/// it with the others, and the rows the gate `rules` stops are read in-process with every finding.
pub struct Later {
    /// The row whose run holds it.
    pub row: &'static str,
    pub rule: &'static str,
    /// Where it stands, as `Mistake::at`.
    pub at: (&'static str, &'static str, &'static str),
    /// What it says, each read with runs of white space as one space.
    pub says: &'static [&'static str],
}

pub const LATER: &[Later] = &[
    Later {
        row: "rules: a requires on an impl of a trait",
        rule: "conditions",
        at: (SHOP, "impl Clone for Note {", "requires"),
        says: &["`fn clone` of an implementation of a trait writes `requires`; delete it"],
    },
    Later {
        row: "context: a row names a command of the crate",
        rule: "known",
        at: (SHOP, "", "Wrap::Packed => nothing;"),
        says: &[
            "the row `Wrap::Packed` of `Parcel` names `Wrap`, and no `command!` of this crate is \
             `Wrap`",
            "`Pack::<event> => nothing;`",
        ],
    },
    Later {
        row: "context: a row stands in the group of the aggregate its command changes",
        rule: "known",
        at: (
            SHOP,
            "",
            "RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);",
        ),
        says: &[
            "stands in the rows of `Parcel`, and `RecordPayment` changes `Order`: write it in the \
             rows of `Order`",
        ],
    },
    Later {
        row: "command: a fact names states of the aggregate of its table",
        rule: "known",
        at: (GRAMMAR, "", "Some(Joined) | Some(Banned) => true,"),
        says: &["the fact of `Ask` names `Banned`, and `Member` has no state `Banned`"],
    },
    Later {
        row: "facts: an internal command with a field from facts",
        rule: "known",
        at: (GRAMMAR, "", "now Take(id) { amount: price },"),
        says: &[
            "`Take` declares `amount` `from facts`",
            "and a row of `policies` issues it",
        ],
    },
    Later {
        row: "context: a group of policies is of an aggregate a table holds",
        rule: "unparsed",
        at: (SHOP, "", "Box(id) {"),
        says: &[
            "no table of `Shop` holds `Box`, so no event of it reaches these rows",
            "one of `Order`, `Parcel`",
        ],
    },
];

/// Whether the binary runs the row (`tests/mistakes.rs`): every row a gate other than `rules`
/// stops, and the first row of each rule, so that the whole way through `check` is held for each
/// rule once; the rows the gate `rules` stops are all read in-process.
pub fn end_to_end(mistake: &Mistake) -> bool {
    mistake.gate != Gate::Rules
        || MISTAKES
            .iter()
            .find(|m| m.gate == Gate::Rules && m.by == mistake.by)
            .is_some_and(|first| std::ptr::eq(first, mistake))
}

/// `text` with every run of white space read as one space.
pub fn spaced(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The line, counted from 1, of `at` in `text`.
pub fn line_of(text: &str, (_, after, holds): (&str, &str, &str)) -> Option<usize> {
    let lines: Vec<&str> = text.lines().collect();
    let from = if after.is_empty() {
        if text.matches(holds).count() != 1 {
            return None;
        }
        0
    } else {
        text[..text.find(after)?].matches('\n').count() + 1
    };
    (from..lines.len())
        .find(|index| lines[*index].contains(holds))
        .map(|index| index + 1)
}

/// The whole first message of each row `tests/mistakes.txt` keeps, by the row's name.
pub fn kept(tool: &std::path::Path) -> Vec<(String, String)> {
    std::fs::read_to_string(tool.join(KEPT))
        .unwrap_or_default()
        .split("\n\n")
        .filter_map(|entry| {
            let (name, words) = entry.split_once('\n')?;
            Some((name.to_string(), words.trim().to_string()))
        })
        .collect()
}

/// Each row's first message, `now`, against what `tests/mistakes.txt` keeps: what differs. With
/// `MISTAKES=overwrite` the file is written again instead, with these rows' messages and every
/// other row's as kept, in the order of the table. `tool` is the tool's directory.
pub fn against_kept(tool: &std::path::Path, now: &[(&Mistake, String)]) -> Vec<String> {
    let kept = kept(tool);
    if std::env::var("MISTAKES").as_deref() == Ok("overwrite") {
        let written: Vec<String> = MISTAKES
            .iter()
            .filter_map(|mistake| {
                let words = now
                    .iter()
                    .find(|(m, _)| std::ptr::eq(*m, mistake))
                    .map(|(_, words)| words.clone())
                    .or_else(|| {
                        kept.iter()
                            .find(|(name, _)| name == mistake.name)
                            .map(|(_, words)| words.clone())
                    })?;
                Some(format!("{}\n    {words}\n", mistake.name))
            })
            .collect();
        if let Err(error) = std::fs::write(tool.join(KEPT), written.join("\n")) {
            return vec![format!("{KEPT} is not written: {error}")];
        }
        return Vec::new();
    }
    let mut wrong = Vec::new();
    for (mistake, words) in now {
        match kept.iter().find(|(name, _)| name == mistake.name) {
            Some((_, kept)) if kept == words => {}
            Some((_, kept)) => wrong.push(format!(
                "{}: its first message is not the one {KEPT} keeps\n  kept:    {kept}\n  \
                 printed: {words}\nif the change is meant, write the file again with \
                 `MISTAKES=overwrite` and read the diff",
                mistake.name
            )),
            None => wrong.push(format!(
                "{}: {KEPT} keeps no first message of it; write the file again with \
                 `MISTAKES=overwrite` and read the diff",
                mistake.name
            )),
        }
    }
    wrong
}

/// The mistakes: those of each block first, then what is written by hand, the rules of a crate
/// and its manifest, and the forms only the tool hire and the lender write.
pub static MISTAKES: &[Mistake] = &[
    Mistake {
        name: "aggregate: a field left out (terminal)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    terminal: Paid | Closed,\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "steps left {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: fields out of order (steps left before terminal)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    terminal: Paid | Closed,\n    steps left {\n        NotPlaced => 5,\n        Open(order) => order.attempts.count() + 1,\n    }\n",
            new: "    steps left {\n        NotPlaced => 5,\n        Open(order) => order.attempts.count() + 1,\n    }\n    terminal: Paid | Closed,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "steps left {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a field twice (initial)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    initial: NotPlaced,\n    terminal: Paid | Closed,",
            new: "    initial: NotPlaced,\n    initial: NotPlaced,\n    terminal: Paid | Closed,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "initial: NotPlaced,", "initial: NotPlaced,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a state declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// Closed unpaid. Nothing more happens to it.\n        Closed,\n",
            new: "        /// Closed unpaid. Nothing more happens to it.\n        Closed,\n        /// Closed again.\n        Closed,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Closed again.", "Closed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a state without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// Closed unpaid. Nothing more happens to it.\n        Closed,\n",
            new: "        Closed,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Paid. Nothing more happens to it.", "Closed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: initial names no state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    initial: NotPlaced,",
            new: "    initial: Placed,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "initial: Placed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a state left out of steps left",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        NotPlaced => 5,\n        Open(order) => order.attempts.count() + 1,\n    }\n    may become",
            new: "        Open(order) => order.attempts.count() + 1,\n    }\n    may become",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "steps left {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a row of may become twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open => Paid | Closed,\n",
            new: "        Open => Paid | Closed,\n        Open => Paid,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Open => Paid | Closed,", "Open => Paid,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a binding of may become reads no field of its state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "itself(after): after.attempts <= before.attempts",
            new: "itself(after): after.tries <= before.attempts",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open(before) => itself(after): after.tries <= before.attempts,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an invariant without refuses",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: " line.quantity.at_least_one())\n            refuses { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),\n                      lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }]), attempts: Attempts::THREE },\n",
            new: " line.quantity.at_least_one())\n            ,\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a field of a state with a bare bool",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }\n",
            new: "        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts, rush: bool }\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts, rush: bool }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a field of a state with a String",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }\n",
            new: "        Open { buyer: BuyerId, address: String, lines: Lines, attempts: Attempts }\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open { buyer: BuyerId, address: String, lines: Lines, attempts: Attempts }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a field of a state with a Vec",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }\n",
            new: "        Open { buyer: BuyerId, address: Address, lines: Vec<Line>, attempts: Attempts }\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open { buyer: BuyerId, address: Address, lines: Vec<Line>, attempts: Attempts }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a field of a state with a HashMap",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }\n",
            new: "        Open { buyer: BuyerId, address: Address, lines: std::collections::HashMap<ItemId, Quantity>, attempts: Attempts }\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open { buyer: BuyerId, address: Address, lines: std::collections::HashMap<ItemId, Quantity>, attempts: Attempts }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: handles a command that is not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    handles: PlaceOrder, RecordPayment,",
            new: "    handles: PlaceOrder, RecordPayment, Refund,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "handles: PlaceOrder, RecordPayment, Refund,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: handles a command that changes another aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    handles: PlaceOrder, RecordPayment,",
            new: "    handles: PlaceOrder, RecordPayment, Pack,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "handles: PlaceOrder, RecordPayment, Pack,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an invariant that refuses nothing",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            invariant attempts.at_least_one() && !lines.is_empty()",
            new: "            invariant attempts.at_least_one() || !lines.is_empty()",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "refuses { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a state left out of may become (2)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Packed => itself,\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "handles: Pack,", "may become {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a value declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// The number of an item the shop sells.\n    ItemId(u64);\n",
            new: "    /// The number of an item the shop sells.\n    ItemId(u64);\n\n    /// An order's number again.\n    OrderId(u64);\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// An order's number again.", "OrderId(u64);"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a value without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// The number of an item the shop sells.\n    ItemId(u64);\n",
            new: "    ItemId(u64);\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "ItemId(u64);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a number that wraps a bool",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// The number of an item the shop sells.\n    ItemId(u64);\n",
            new: "    /// The number of an item the shop sells.\n    ItemId(u64);\n\n    /// Whether the order is a gift.\n    Gift(bool);\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Gift(bool);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a text that wraps a String",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    Address(Text);",
            new: "    Address(String);",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Address(String);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a list without its bound",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    Lines(List<Line>, at most 10);",
            new: "    Lines(List<Line>);",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Lines(List<Line>);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: an operation that gives a bare integer",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        fn count(self) -> nat { self }\n",
            new: "        fn count(self) -> nat { self }\n        fn left(self) -> u8 { self }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "fn left(self) -> u8 { self }"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: an operation that can overflow",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        fn one_fewer(self) -> Attempts { if self > NONE { self - ONE } else { self } }",
            new: "        fn one_fewer(self) -> Attempts { self - ONE }",
        }],
        gate: Gate::Verify(1),
        at: (SHOP, "", "fn one_fewer(self) -> Attempts { self - ONE }"),
        by: "error",
        taught: Taught::NotYet,
    },
    Mistake {
        name: "value_objects: a name a block takes (OrderEvent)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n",
            new: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n\n    /// What happened to an order.\n    OrderEvent { Happened, NotHappened }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "OrderEvent { Happened, NotHappened }"),
        by: "taken",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a name a block takes (Actor)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n",
            new: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n\n    /// Who acts.\n    Actor { Person, System }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Actor { Person, System }"),
        by: "taken",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: an aggregate's name declared again",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n",
            new: "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n\n    /// An order, again.\n    Order { Small, Large }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Order { Small, Large }", "Order {"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "value_objects: a constant with a bare number past its integer",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        const THREE = 3;",
            new: "        const THREE = 300;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "const THREE = 300;"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field left out (errors)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    errors: none,\n\n    decide {\n        Open(order) =>",
            new: "\n    decide {\n        Open(order) =>",
        }],
        gate: Gate::Rules,
        at: (SHOP, "ClosedOnLastAttempt:    Open => Closed,", "decide {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: fields out of order (decide before errors)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    errors: none,\n\n    decide {\n        NotPacked => Packed,\n    }\n",
            new: "    decide {\n        NotPacked => Packed,\n    }\n    errors: none,\n\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Packed: NotPacked => Packed,", "decide {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field twice (events)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    events {\n        /// The parcel is packed.\n        Packed: NotPacked => Packed,\n    }\n",
            new: "    events {\n        /// The parcel is packed.\n        Packed: NotPacked => Packed,\n    }\n    events {\n        /// The parcel is wrapped.\n        Wrapped: NotPacked => Packed,\n    }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Packed: NotPacked => Packed,", "events {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: changes an aggregate not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    Pack creates Parcel;",
            new: "    Pack creates Parcels;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Pack creates Parcels;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field of an undeclared type",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    RecordPayment { payment: Payment } changes Order;",
            new: "    RecordPayment { payment: PaymentAnswer } changes Order;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment { payment: PaymentAnswer } changes Order;",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field with a bare bool",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    RecordPayment { payment: Payment } changes Order;",
            new: "    RecordPayment { succeeded: bool } changes Order;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "RecordPayment { succeeded: bool } changes Order;"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an event written on two lines with two doc comments",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// The payment failed on the last attempt.\n        ClosedOnLastAttempt:    Open => Closed,\n",
            new: "        /// The payment failed on the last attempt.\n        ClosedOnLastAttempt:    Open => Closed,\n        /// Again.\n        ClosedOnLastAttempt:    Open => Closed,\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "/// Again.",
            "ClosedOnLastAttempt:    Open => Closed,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        NothingOrdered,\n    }\n",
            new: "        NothingOrdered,\n        /// Again.\n        NothingOrdered,\n    }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Again.", "NothingOrdered,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an event without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// The parcel is packed.\n        Packed: NotPacked => Packed,\n",
            new: "        Packed: NotPacked => Packed,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Packed: NotPacked => Packed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide leaves a state out",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        Paid => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "errors: none,", "Open(order) =>"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide of a command that changes names the initial state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        NotPlaced | Paid | Closed => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "NotPlaced | Paid | Closed => nothing,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow of a command that changes starts from the initial state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        ClosedOnLastAttempt:    Open => Closed,",
            new: "        ClosedOnLastAttempt:    Open | NotPlaced => Closed,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "ClosedOnLastAttempt:    Open | NotPlaced => Closed,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example of a command that changes is given the initial state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid:                   given open, when RecordPayment",
            new: "        Paid:                   given NotPlaced, when RecordPayment",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Paid:                   given NotPlaced, when RecordPayment",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide names a state twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        Paid | Closed => nothing,\n        Closed => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Paid | Closed => nothing,", "Closed => nothing,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide with a wildcard arm",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        _ => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "_ => nothing,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide names a state not of its aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        Paid | Closed => nothing,\n        Shipped => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Shipped => nothing,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide binds a state that holds nothing",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        Paid(paid) | Closed => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Paid(paid) | Closed => nothing,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide reads a field the command does not have",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            if command.payment == Payment::Succeeded {",
            new: "            if command.answer == Payment::Succeeded {",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "if command.answer == Payment::Succeeded {"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide reads a field the state does not hold",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }",
            new: "            else if order.tries.more_than_one() { FailedWithAttemptsLeft }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "else if order.tries.more_than_one() { FailedWithAttemptsLeft }",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide rejects with an error not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "{ reject NothingOrdered }",
            new: "{ reject NoLines }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "if command.lines.is_empty() || !command.lines.all(|line: Line| line.quantity.at_least_one()) { reject NoLines }",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide gives an event not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        NotPacked => Packed,\n    }",
            new: "        NotPacked => Wrapped,\n    }",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "NotPacked => Wrapped,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a bare number in decide",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }",
            new: "            else if order.attempts.count() > 1 { FailedWithAttemptsLeft }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "else if order.attempts.count() > 1 { FailedWithAttemptsLeft }",
        ),
        by: "literals",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a value taken apart with .0 in decide",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }",
            new: "            else if order.attempts.0 > Attempts::ONE.0 { FailedWithAttemptsLeft }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "else if order.attempts.0 > Attempts::ONE.0 { FailedWithAttemptsLeft }",
        ),
        by: "inside",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a number built from a bare number in decide",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }",
            new: "            else if order.attempts != Attempts(1) { FailedWithAttemptsLeft }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "else if order.attempts != Attempts(1) { FailedWithAttemptsLeft }",
        ),
        by: "literals",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a text looked into in decide",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            if command.lines.is_empty() ||",
            new: "            if command.address.is_empty() || command.lines.is_empty() ||",
        }],
        gate: Gate::Clippy,
        at: (
            SHOP,
            "",
            "if command.address.is_empty() || command.lines.is_empty() || !command.lines.all(|line: Line| line.quantity.at_least_one()) { reject NothingOrdered }",
        ),
        by: "error[E0599]",
        taught: Taught::NotYet,
    },
    Mistake {
        name: "command: unwrap in decide",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            if command.lines.is_empty() ||",
            new: "            if command.lines.first().unwrap().quantity == Quantity::NONE || command.lines.is_empty() ||",
        }],
        gate: Gate::Clippy,
        at: (
            SHOP,
            "",
            "if command.lines.first().unwrap().quantity == Quantity::NONE || command.lines.is_empty() || !command.lines.all(|line: Line| line.quantity.at_least_one()) { reject NothingOrdered }",
        ),
        by: "error[E0599]",
        taught: Taught::NotYet,
    },
    Mistake {
        name: "command: an event without an example",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        FailedWithAttemptsLeft: given open, when RecordPayment { payment: Payment::Failed };\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "FailedWithAttemptsLeft: Open(order) =>"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error without an example",
        example: Example::Shop,
        edits: &[
            Edit {
                file: SHOP,
                old: "        reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place };\n",
                new: "",
            },
            Edit {
                file: SHOP,
                old: "        let place = PlaceOrder { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),\n                                 lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) };\n\n",
                new: "",
            },
            Edit {
                file: SHOP,
                old: "given NotPlaced, when place;",
                new: "given NotPlaced, when PlaceOrder { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) };",
            },
        ],
        gate: Gate::Rules,
        at: (
            SHOP,
            "/// An order holds at least one line, and each line at least one of its item.",
            "NothingOrdered,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example with a field the command does not have",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Packed: given NotPacked, when Pack;",
            new: "        Packed: given NotPacked, when Pack { quickly: Payment::Failed };",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Packed: given NotPacked, when Pack { quickly: Payment::Failed };",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example that leaves a field of the state out",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "\n                          lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };",
            new: "\n                          attempts: Attempts::THREE };",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "let open = Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example that does not walk its arrow",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "given Open { attempts: Attempts::ONE, ..open }",
            new: "given Open { attempts: Attempts::TWO, ..open }",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "ClosedOnLastAttempt:    given Open { attempts: Attempts::TWO, ..open }, when RecordPayment { payment: Payment::Failed };",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow that breaks an invariant",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Placed { buyer: BuyerId, address: Address, lines: Lines }: NotPlaced => Open { buyer, address, lines, attempts: Attempts::THREE },",
            new: "        Placed { buyer: BuyerId, address: Address, lines: Lines }: NotPlaced => Open { buyer, address, lines, attempts: Attempts::NONE },",
        }],
        gate: Gate::Verify(3),
        at: (
            SHOP,
            "",
            "Placed { buyer: BuyerId, address: Address, lines: Lines }: NotPlaced => Open { buyer, address, lines, attempts: Attempts::NONE },",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow that leads elsewhere, so a state is not reached",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Packed: NotPacked => Packed,\n    }",
            new: "        Packed: NotPacked => NotPacked,\n    }",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Packed. A parcel is packed once.", "Packed,"),
        by: "reached",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow out of a terminal state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        ClosedOnLastAttempt:    Open => Closed,\n",
            new: "        ClosedOnLastAttempt:    Paid => Closed,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "ClosedOnLastAttempt:    Paid => Closed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a list past its bound in an example",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when PlaceOrder { lines: Lines::EMPTY, ..place };",
            new: "when PlaceOrder { lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }]), ..place };",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }, Line { item: ItemId(3), quantity: Quantity::NONE }]), ..place };",
        ),
        by: "literals",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow not in may become (2)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        ClosedOnLastAttempt:    Open => Closed,\n",
            new: "        ClosedOnLastAttempt:    Open => NotPlaced,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "ClosedOnLastAttempt:    Open => NotPlaced,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an arrow may become has no way for",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        NotPacked => itself | Packed,\n",
            new: "        NotPacked => itself,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Packed: NotPacked => Packed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: identifiers written, which the frame names",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    }\n\n    commands {\n",
            new: "    }\n\n    identifiers: CommandId(u64),\n\n    commands {\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "identifiers: CommandId(u64),"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: fields out of order (requests before commands)",
        example: Example::Shop,
        edits: &[
            Edit {
                file: SHOP,
                old: "    requests {\n        /// Ask for a payment of the order.\n        AskPayment(OrderId),\n        /// Ship the paid order's parcel, of so many items, to its address.\n        Ship(OrderId, Address, Quantity),\n        /// Say that the order is closed, unpaid.\n        TellClosed(OrderId),\n    }\n\n",
                new: "",
            },
            Edit {
                file: SHOP,
                old: "    commands {\n        external PlaceOrder(id)",
                new: "    requests {\n        /// Ask for a payment of the order.\n        AskPayment(OrderId),\n        /// Ship the paid order's parcel, of so many items, to its address.\n        Ship(OrderId, Address, Quantity),\n        /// Say that the order is closed, unpaid.\n        TellClosed(OrderId),\n    }\n\n    commands {\n        external PlaceOrder(id)",
            },
        ],
        gate: Gate::Rules,
        at: (SHOP, "", "requests {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: parts: none in a context of one block",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    actors {\n        /// A signed-in buyer",
            new: "    parts: none,\n\n    actors {\n        /// A signed-in buyer",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "parts: none,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a table of an aggregate not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        parcels: Parcel by OrderId,\n",
            new: "        parcels: Parcel by OrderId,\n        refunds: Refund by OrderId,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "refunds: Refund by OrderId,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a table twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        parcels: Parcel by OrderId,\n",
            new: "        parcels: Parcel by OrderId,\n        parcels: Parcel by OrderId,\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "parcels: Parcel by OrderId,",
            "parcels: Parcel by OrderId,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a table keyed by a bare integer",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        parcels: Parcel by OrderId,\n",
            new: "        parcels: Parcel by u64,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "parcels: Parcel by u64,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an actor declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// Records the answer to each attempt to pay.\n        PaymentProvider,\n",
            new: "        /// Records the answer to each attempt to pay.\n        PaymentProvider,\n        /// Again.\n        PaymentProvider,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Again.", "PaymentProvider,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an actor without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// Records the answer to each attempt to pay.\n        PaymentProvider,\n",
            new: "        PaymentProvider,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "Buyer(BuyerId),", "PaymentProvider,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a command not routed",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        internal Pack(id) creates parcels;\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "now Pack(id)"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a command routed twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        internal Pack(id) creates parcels;\n",
            new: "        internal Pack(id) creates parcels;\n        // Again.\n        internal Pack(id) creates parcels;\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "// Again.", "internal Pack(id) creates parcels;"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a command routed to a table of another aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        internal Pack(id) creates parcels;",
            new: "        internal Pack(id) creates orders;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "internal Pack(id) creates orders;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an external command sent by nobody (sent by left out)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
            new: "        external RecordPayment(id) on orders, facts: none,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "external RecordPayment(id) on orders,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an external command that does not say its facts (facts left out)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
            new: "        external RecordPayment(id) on orders, sent by PaymentProvider,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "external RecordPayment(id) on orders,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: sent by an actor not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider,",
            new: "        external RecordPayment(id) on orders, sent by Bank,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by Bank,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a permit names its actor by a value of another type",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider,",
            new: "        external RecordPayment(id) on orders, sent by Buyer(command.payment) | PaymentProvider,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by Buyer(command.payment) | PaymentProvider,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a permit compares a value that nothing else reads",
        example: Example::Lender,
        edits: &[
            Edit {
                file: LENDER_REPAY,
                old: "        /// Only the borrower repays.\n        NotTheBorrower,\n",
                new: "",
            },
            Edit {
                file: LENDER_REPAY,
                old: "            if command.by != loan.borrower { reject NotTheBorrower }\n            else if command.amount.is_nothing()",
                new: "            if command.amount.is_nothing()",
            },
            Edit {
                file: LENDER_REPAY,
                old: "        reject NotTheBorrower: given outstanding, when Repay { by: PersonId(2), ..repay };\n",
                new: "",
            },
        ],
        gate: Gate::Rules,
        at: (
            LENDER_LOANS,
            "",
            "external Repay(id) on loans, sent by Borrower(command.by),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: sent by a role without its person",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external PlaceOrder(id) creates orders, sent by Buyer(command.buyer),",
            new: "        external PlaceOrder(id) creates orders, sent by Buyer,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external PlaceOrder(id) creates orders, sent by Buyer,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: sent by an actor with a value it does not carry",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider,",
            new: "        external RecordPayment(id) on orders, sent by PaymentProvider(command.payment),",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by PaymentProvider(command.payment),",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a permit that reads a field the command does not have",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "sent by Buyer(command.buyer),",
            new: "sent by Buyer(command.customer),",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external PlaceOrder(id) creates orders, sent by Buyer(command.customer),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an internal command with sent by",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        internal Pack(id) creates parcels;",
            new: "        internal Pack(id) creates parcels, sent by PaymentProvider;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "internal Pack(id) creates parcels, sent by PaymentProvider;",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a request declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// Say that the order is closed, unpaid.\n        TellClosed(OrderId),\n",
            new: "        /// Say that the order is closed, unpaid.\n        TellClosed(OrderId),\n        /// Again.\n        AskPayment(OrderId),\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "/// Again.", "AskPayment(OrderId),"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a request with a bare type",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        TellClosed(OrderId),",
            new: "        TellClosed(u64),",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "TellClosed(u64),"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy that issues an unknown command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "now Pack(id), outside Ship",
            new: "now Wrap(id), outside Ship",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address, items } => now Wrap(id), outside Ship(id, address, items);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy that issues an external command now",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "now Pack(id), outside Ship",
            new: "now RecordPayment(id) { payment: Payment::Failed }, outside Ship",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address, items } => now RecordPayment(id) { payment: Payment::Failed }, outside Ship(id, address, items);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy that sends a request not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);",
            new: "            RecordPayment::ClosedOnLastAttempt     => outside TellBuyer(id);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::ClosedOnLastAttempt     => outside TellBuyer(id);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy that sends a request with too few values",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);",
            new: "RecordPayment::Paid { address } => now Pack(id), outside Ship(id, address);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address } => now Pack(id), outside Ship(id, address);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy row missing",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "ClosedOnLastAttempt:    Open => Closed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy row twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n",
            new: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n            RecordPayment::ClosedOnLastAttempt     => nothing;\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::ClosedOnLastAttempt     => nothing;",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy row with an event not of the command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);",
            new: "            RecordPayment::Closed    => outside TellClosed(id);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Closed    => outside TellClosed(id);",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy row names a field it does not read",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);",
            new: "            RecordPayment::Paid { address, items, buyer } => now Pack(id), outside Ship(id, address, items);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address, items, buyer } => now Pack(id), outside Ship(id, address, items);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy that issues a command with a field it does not have",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "now Pack(id), outside Ship",
            new: "now Pack(id) { quickly: Payment::Failed }, outside Ship",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address, items } => now Pack(id) { quickly: Payment::Failed }, outside Ship(id, address, items);",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a policy in a group of another aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Parcel(id) {\n            Pack::Packed => nothing;\n        }\n",
            new: "        Parcel(id) {\n            Pack::Packed => nothing;\n            PlaceOrder::Placed => nothing;\n        }\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "PlaceOrder::Placed => nothing;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a cycle of now",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            Pack::Packed => nothing;",
            new: "            Pack::Packed => now Pack(id);",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Pack::Packed => now Pack(id);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a waiting state without its request",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Open => Payment(id: OrderId), asked by AskPayment(id);",
            new: "Open => Payment(id: OrderId);",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Open => Payment(id: OrderId);"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a waiting row with a request not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Open => Payment(id: OrderId), asked by AskPayment(id);",
            new: "Open => Payment(id: OrderId), asked by AskForPayment(id);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Open => Payment(id: OrderId), asked by AskForPayment(id);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: rows of waiting of an aggregate no table holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Order(id) {\n            /// An open order waits",
            new: "        Orders(id) {\n            /// An open order waits",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Orders(id) {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a waiting row on a state not of the aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Open => Payment(id: OrderId), asked by AskPayment(id);",
            new: "Unpaid => Payment(id: OrderId), asked by AskPayment(id);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Unpaid => Payment(id: OrderId), asked by AskPayment(id);",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a waiting state whose request a policy drops",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::FailedWithAttemptsLeft  => outside AskPayment(id);",
            new: "            RecordPayment::FailedWithAttemptsLeft  => nothing;",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "RecordPayment::FailedWithAttemptsLeft  => nothing;",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an invariant without a refused value",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            && (parcels.has(id) ==> parcels.at(id) is Packed)\n            refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },\n",
            new: "            && (parcels.has(id) ==> parcels.at(id) is Packed),\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "paid_orders_are_packed: forall |id: OrderId|"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a refused context that names nothing",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },",
            new: "            refuses { rest: empty },",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "refuses { rest: empty },"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an invariant without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        /// The shop packs what is paid for and nothing else. Between the steps of a command this is\n        /// broken; after the command it holds again.\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "paid_orders_are_packed: forall |id: OrderId|"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an invariant names a state with its binding written wrong",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "(orders.has(id) && orders.at(id) is Paid))",
            new: "(orders.has(id) && orders.at(id) is Payed))",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "(parcels.has(id) <==> (orders.has(id) && orders.at(id) is Payed))",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an invariant names a table not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            && (parcels.has(id) ==> parcels.at(id) is Packed)\n",
            new: "            && (packages.has(id) ==> parcels.at(id) is Packed)\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "&& (packages.has(id) ==> parcels.at(id) is Packed)",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a proof named that is not written",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            shown by an_order_is_placed_and_its_payment_asked_for;",
            new: "            proved by lemma_placing_keeps_the_invariants,\n            shown by an_order_is_placed_and_its_payment_asked_for;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "proved by lemma_placing_keeps_the_invariants,"),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a lemma left out for a command that issues a command at once",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            proved by lemma_recording_a_payment_keeps_the_invariants,\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by PaymentProvider,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an example scenario not written",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            shown by an_order_is_placed_and_its_payment_asked_for;",
            new: "            shown by an_order_is_placed;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "shown by an_order_is_placed;"),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an example scenario that starts from a context supposed",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            shown by a_paid_order_is_packed_in_the_same_unit_of_work;",
            new: "            shown by a_rejection_inside_the_chain_rejects_the_whole_command;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "shown by a_rejection_inside_the_chain_rejects_the_whole_command;",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an external command without an example scenario",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "_keeps_the_invariants,\n            shown by a_paid_order_is_packed_in_the_same_unit_of_work;",
            new: "_keeps_the_invariants;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by PaymentProvider,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a wrong proof by hand",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    } else {\n        lemma_quiet_command::<Shop>(shop, routed);\n    }\n}",
            new: "    }\n}",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "carried(shop, Routed::External(External::RecordPayment(id, command))) matches Ok(done)",
        ),
        by: "error",
        taught: Taught::NotYet,
    },
    Mistake {
        name: "context: a proof by hand that does not say nothing after the step rejects the command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        shop.step(Routed::External(External::RecordPayment(id, command))) is Ok ==> carried(\n            shop,\n            Routed::External(External::RecordPayment(id, command)),\n        ) is Ok,\n",
            new: "",
        }],
        gate: Gate::Verify(2),
        at: (
            SHOP,
            "",
            "proved by lemma_recording_a_payment_keeps_the_invariants,",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error decide never gives",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "{ reject NothingOrdered }",
            new: "{ Placed { buyer: command.buyer, address: command.address, lines: command.lines } }",
        }],
        gate: Gate::Verify(2),
        at: (
            SHOP,
            "",
            "reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place };",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error example that is not rejected",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when PlaceOrder { lines: Lines::EMPTY, ..place };",
            new: "when PlaceOrder { lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), ..place };",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "reject NothingOrdered: given NotPlaced, when PlaceOrder { lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), ..place };",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a field left out (outside)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        outside: [TellClosed(OrderId(7))],\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
            "reply:   Done,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: fields out of order (events before then)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Closed } },\n        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],\n",
            new: "        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],\n        then:    Shop { orders: { OrderId(7) => Order::Closed } },\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a field twice (when)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
            new: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "given:   after a_second_failed_payment_leaves_one_attempt,",
            "when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a name declared twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    the_last_failed_payment_closes_the_order {",
            new: "    a_second_failed_payment_leaves_one_attempt {",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "/// awaited.",
            "a_second_failed_payment_leaves_one_attempt {",
        ),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: without a doc comment",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    /// The last payment fails: the order is closed unpaid, the buyer is told, and nothing more is\n    /// awaited.\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "the_last_failed_payment_closes_the_order {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an actor not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
            new: "        when:    Bank sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:    Bank sends RecordPayment(OrderId(7)) { payment: Payment::Failed },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an actor without the person it carries",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    Buyer(BuyerId(1)) sends PlaceOrder(OrderId(7))",
            new: "        when:    Buyer sends PlaceOrder(OrderId(7))",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:    Buyer sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an internal command sent",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
            new: "        when:    PaymentProvider sends Pack(OrderId(7)),\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "when:    PaymentProvider sends Pack(OrderId(7)),"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a command without its key",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
            new: "        when:    PaymentProvider sends RecordPayment { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:    PaymentProvider sends RecordPayment { payment: Payment::Failed },",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a table not of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Closed } },",
            new: "        then:    Shop { order: { OrderId(7) => Order::Closed } },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { order: { OrderId(7) => Order::Closed } },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: rest as before written in then",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Closed } },",
            new: "        then:    Shop { orders: { OrderId(7) => Order::Closed }, rest: as before },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Closed }, rest: as before },",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a state written without what it holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address, lines, attempts: Attempts::THREE } } },",
            new: "        then:    Shop { orders: { OrderId(7) => Order::Open } },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Open } },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an event not of the command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
            new: "        events:  [Order(OrderId(7)): RecordPayment::Closed],",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Order(OrderId(7)): RecordPayment::Closed],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an event on an aggregate not held",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
            new: "        events:  [Orders(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Orders(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a request not declared",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        outside: [TellClosed(OrderId(7))],",
            new: "        outside: [TellBuyer(OrderId(7))],",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "outside: [TellBuyer(OrderId(7))],"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a reply waiting for what no row of waiting names",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        reply:   Waiting(Payment(OrderId(7))),\n    }\n}\n\nscenario! {\n    /// The second",
            new: "        reply:   Waiting(Pay(OrderId(7))),\n    }\n}\n\nscenario! {\n    /// The second",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "reply:   Waiting(Pay(OrderId(7))),"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: given after a scenario not written",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:   after a_second_failed_payment_leaves_one_attempt,",
            new: "        given:   after a_second_payment_fails,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "given:   after a_second_payment_fails,"),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a cycle of after",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:   after an_order_is_placed_and_its_payment_asked_for,\n        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
            new: "        given:   after the_last_failed_payment_closes_the_order,\n        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "given:   after the_last_failed_payment_closes_the_order,",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: given after a scenario that is rejected",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:   after a_second_failed_payment_leaves_one_attempt,",
            new: "        given:   after an_actor_without_the_permit_is_turned_away,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "given:   after an_actor_without_the_permit_is_turned_away,",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a false ending",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Closed } },",
            new: "        then:    Shop { orders: { OrderId(7) => Order::Paid } },",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Paid } },",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a false list of requests",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        outside: [TellClosed(OrderId(7))],",
            new: "        outside: [AskPayment(OrderId(7))],",
        }],
        gate: Gate::Verify(2),
        at: (
            SHOP,
            "events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
            "outside: [AskPayment(OrderId(7))],",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a false reply",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        reply:   Waiting(Payment(OrderId(7))),\n    }\n}\n\nscenario! {\n    /// The second payment fails too",
            new: "        reply:   Done,\n    }\n}\n\nscenario! {\n    /// The second payment fails too",
        }],
        gate: Gate::Verify(2),
        at: (
            SHOP,
            "a_failed_payment_asks_again_and_packs_nothing {",
            "reply:   Done,",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: unauthorized, and the actor may send",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
            new: "        when:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
        }],
        gate: Gate::Verify(1),
        at: (SHOP, "", "an_actor_without_the_permit_is_turned_away {"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context supposed that is not steady",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:    supposing Shop { parcels:",
            new: "        given:    supposing Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines::EMPTY, attempts: Attempts::THREE } }, parcels:",
        }],
        gate: Gate::Verify(2),
        at: (
            SHOP,
            "",
            "given:    supposing Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines::EMPTY, attempts: Attempts::THREE } }, parcels:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a bare number in a scenario",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
            new: "        when:    PaymentProvider sends RecordPayment(OrderId(7 + 1)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:    PaymentProvider sends RecordPayment(OrderId(7 + 1)) { payment: Payment::Failed },",
        ),
        by: "literals",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a row of policies no scenario shows (2)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "scenario! {\n    /// The last payment fails: the order is closed unpaid, the buyer is told, and nothing more is\n    /// awaited.\n    the_last_failed_payment_closes_the_order {\n        given:   after a_second_failed_payment_leaves_one_attempt,\n        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Failed },\n        then:    Shop { orders: { OrderId(7) => Order::Closed } },\n        events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],\n        outside: [TellClosed(OrderId(7))],\n        reply:   Done,\n    }\n}\n\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);",
        ),
        by: "reached",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: sent by an actor listed twice",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "on orders, sent by PaymentProvider,",
            new: "on orders, sent by PaymentProvider | PaymentProvider,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by PaymentProvider | PaymentProvider,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: sent by every actor, each listed",
        example: Example::Shop,
        edits: &[
            Edit {
                file: SHOP,
                old: "        Buyer(BuyerId),\n",
                new: "        Buyer,\n",
            },
            Edit {
                file: SHOP,
                old: "sent by Buyer(command.buyer),",
                new: "sent by Buyer,",
            },
            Edit {
                file: SHOP,
                old: "on orders, sent by PaymentProvider,",
                new: "on orders, sent by Buyer | PaymentProvider,",
            },
        ],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external RecordPayment(id) on orders, sent by Buyer | PaymentProvider,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a helper unused",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\n/// Whether an order holds one line.\nspec fn holds_one_line(lines: Lines) -> bool {\n    !lines.spec_is_empty()\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "spec fn holds_one_line(lines: Lines) -> bool {"),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a proof no block names",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\n/// A lemma nothing uses.\nproof fn lemma_nothing() {\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "proof fn lemma_nothing() {"),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: an executable fn that is no formula",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\n/// The quantity of an order.\npub fn total(quantity: Quantity) -> Quantity {\n    quantity\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "/// The quantity of an order."),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: an impl",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\nimpl Quantity {\n    /// Twice.\n    pub open spec fn twice(self) -> Quantity {\n        self\n    }\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "impl Quantity {"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a struct",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\n/// A note on an order.\npub struct Note {\n    pub order: OrderId,\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "/// A note on an order."),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a spec fn with the name of an import",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\n/// Whether nothing follows.\nspec fn carried(quantity: Quantity) -> bool {\n    true\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "BoundedContext, Routed, carried, lemma_created_in, lemma_handled_in, lemma_one_command_follows,",
        ),
        by: "hidden",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: an assume",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));\n",
            new: "    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));\n    assume(false);\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "assume(false);"),
        by: "escapes",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: external_body",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "proof fn lemma_recording_a_payment_keeps_the_invariants(",
            new: "#[verifier::external_body]\nproof fn lemma_recording_a_payment_keeps_the_invariants(",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "#[verifier::external_body]"),
        by: "escapes",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: an allow",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "proof fn lemma_recording_a_payment_keeps_the_invariants(",
            new: "#[allow(unused_variables)]\nproof fn lemma_recording_a_payment_keeps_the_invariants(",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "#[allow(unused_variables)]"),
        by: "escapes",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a match with a wildcard in a proof",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    if shop.orders.contains_key(id) && shop.orders[id] is Open && command.payment is Succeeded {",
            new: "    if shop.orders.contains_key(id) && match command.payment {\n        Payment::Succeeded => shop.orders[id] is Open,\n        _ => false,\n    } {",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "_ => false,"),
        by: "wildcards",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a catch-all inside the field of a variant",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    if shop.orders.contains_key(id) && shop.orders[id] is Open && command.payment is Succeeded {",
            new: "    if shop.orders.contains_key(id) && match Some(command.payment) {\n        Some(Payment::Succeeded) => shop.orders[id] is Open,\n        Some(_) | None => false,\n    } {",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Some(_) | None => false,"),
        by: "wildcards",
        taught: Taught::Yes,
    },
    Mistake {
        name: "bounded_context: a state in a match of an invariant written with its path",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            && (parcels.has(id) ==> parcels.at(id) is Packed)\n",
            new: "            && (parcels.has(id) ==> match parcels.at(id) { Parcel::Packed => true, Parcel::NotPacked => false })\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "match parcels.at(id) { Parcel::Packed => true"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a block imported under another name",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};",
            new: "use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects as values};",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects as values};",
        ),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: an import renamed",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;",
            new: "use vstd::prelude::Seq as List;\nuse vstd::prelude::*;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "use vstd::prelude::Seq as List;"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a cfg",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;",
            new: "#[cfg(test)]\nuse vstd::prelude::Seq;\nuse vstd::prelude::*;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "#[cfg(test)]"),
        by: "hidden",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a macro by hand",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\nmacro_rules! line_of {\n    ($item:expr) => {\n        Line {\n            item: $item,\n            quantity: Quantity::NONE,\n        }\n    };\n}\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "macro_rules! line_of {"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a block called in a function",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));\n",
            new: "    let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));\n    value_objects! {\n        /// A number.\n        Count(u8);\n    }\n",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "let routed = Routed::<External, Internal>::External(External::RecordPayment(id, command));",
            "value_objects! {",
        ),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a module written out",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\nmod tests {}\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "mod tests {}"),
        by: "unverified",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a test in a domain crate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\n#[test]\nfn an_order_is_placed() {}\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "#[test]"),
        by: "unverified",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a Default derived",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\n#[derive(Default)]\npub struct Cart {}\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "#[derive(Default)]"),
        by: "unverified",
        taught: Taught::Yes,
    },
    Mistake {
        name: "imports: a name of another file not imported",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "use crate::loan::aggregate::{Loan, LoanEvent};\n",
            new: "",
        }],
        gate: Gate::Format,
        at: (
            LENDER_CONTEXT,
            "",
            "use crate::application::accept_offer::{AcceptOffer, AcceptOfferEvent};",
        ),
        by: "fmt",
        taught: Taught::Yes,
    },
    Mistake {
        name: "imports: an import for a proof without cfg(verus_only)",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "#[cfg(verus_only)]\nuse crate::loan::aggregate::OutstandingLoan;\n",
            new: "use crate::loan::aggregate::OutstandingLoan;\n",
        }],
        gate: Gate::Format,
        at: (
            LENDER_CONTEXT,
            "",
            "use crate::application::accept_offer::{AcceptOffer, AcceptOfferEvent};",
        ),
        by: "fmt",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a file that does not parse",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\nthe order is placed\n",
        }],
        gate: Gate::Format,
        at: (SHOP, "", "the order is placed"),
        by: "error",
        taught: Taught::NotYet,
    },
    Mistake {
        name: "rules: include!",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\ninclude!(\"more.rs\");\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "include!(\"more.rs\");"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a requires on an impl of a trait",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "verus! {\n\n/// Recording a payment keeps",
            new: "verus! {\n\nimpl Clone for Note {\n    fn clone(&self) -> (out: Self)\n        requires\n            true,\n    {\n        *self\n    }\n}\n\n/// Recording a payment keeps",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "impl Clone for Note {"),
        by: "blocks",
        taught: Taught::Yes,
    },
    Mistake {
        name: "manifest: a dependency the domain may not have",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP_MANIFEST,
            old: "trustbelt-macros = { path = \"../../../crates/trustbelt-macros\" }\n",
            new: "trustbelt-macros = { path = \"../../../crates/trustbelt-macros\" }\nsyn = \"2\"\n",
        }],
        gate: Gate::Rules,
        at: (SHOP_MANIFEST, "", "syn = \"2\""),
        by: "manifest",
        taught: Taught::Yes,
    },
    Mistake {
        name: "manifest: dev-dependencies",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP_MANIFEST,
            old: "\n[package.metadata.verus]",
            new: "\n[dev-dependencies]\ntrustbelt-domain.workspace = true\n\n[package.metadata.verus]",
        }],
        gate: Gate::Rules,
        at: (SHOP_MANIFEST, "", "[dev-dependencies]"),
        by: "manifest",
        taught: Taught::Yes,
    },
    Mistake {
        name: "manifest: a key in metadata.verus",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP_MANIFEST,
            old: "verify = true\n",
            new: "verify = true\nskip = false\n",
        }],
        gate: Gate::Rules,
        at: (SHOP_MANIFEST, "", "[package.metadata.verus]"),
        by: "declared",
        taught: Taught::Yes,
    },
    Mistake {
        name: "manifest: lints not from the workspace",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP_MANIFEST,
            old: "[lints]\nworkspace = true\n",
            new: "[lints.rust]\nunused = \"allow\"\n",
        }],
        gate: Gate::Rules,
        at: (SHOP_MANIFEST, "", "[lints.rust]"),
        by: "manifest",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a helper with a name a block takes",
        example: Example::Grammar,
        edits: &[
            Edit {
                file: GRAMMAR,
                old: "pub open spec fn belongs_and_is_paid(",
                new: "pub open spec fn a_member_joins_with_a_card_nobody_holds(",
            },
            Edit {
                file: GRAMMAR,
                old: "==> belongs_and_is_paid(members",
                new: "==> a_member_joins_with_a_card_nobody_holds(members",
            },
        ],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "pub open spec fn a_member_joins_with_a_card_nobody_holds(",
        ),
        by: "taken",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a helper without a doc comment",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "/// Whether `member` is a member who joined: stored among `members`, and not in the state Not\n/// joined.\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "pub open spec fn is_member(members: Map<MemberId, Member>, member: MemberId) -> bool {",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a helper with a wildcard",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        Booking::Expired(b) => is_member(members, b.member),\n",
            new: "        _ => true,\n",
        }],
        gate: Gate::Rules,
        at: (GRAMMAR, "", "_ => true,"),
        by: "wildcards",
        taught: Taught::Yes,
    },
    Mistake {
        name: "parts: a part not named in parts",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "        crate::person::people,\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (LENDER_PERSON, "", "part people of Lender;"),
        by: "parts",
        taught: Taught::Yes,
    },
    Mistake {
        name: "parts: a part named that no file holds",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "        crate::person::people,\n",
            new: "        crate::person::persons,\n",
        }],
        gate: Gate::Rules,
        at: (LENDER_CONTEXT, "", "crate::person::persons,"),
        by: "parts",
        taught: Taught::Yes,
    },
    Mistake {
        name: "parts: two parts of one name",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_LOANS,
            old: "    part loans of Lender;",
            new: "    part people of Lender;",
        }],
        gate: Gate::Rules,
        at: (LENDER_CONTEXT, "", "crate::loan::context::loans,"),
        by: "parts",
        taught: Taught::Yes,
    },
    Mistake {
        name: "parts: a part of a context not declared",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_LOANS,
            old: "    part loans of Lender;",
            new: "    part loans of Bank;",
        }],
        gate: Gate::Rules,
        at: (LENDER_CONTEXT, "", "crate::loan::context::loans,"),
        by: "parts",
        taught: Taught::Yes,
    },
    Mistake {
        name: "parts: a part with a field of the declaring block",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_PERSON,
            old: "    part people of Lender;\n",
            new: "    part people of Lender;\n\n    actors {\n        /// The system.\n        System,\n    }\n",
        }],
        gate: Gate::Rules,
        at: (LENDER_PERSON, "", "actors {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact that reads a field the command does not have",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_PERSON,
            old: "facts: (command.taken == PanUse::Taken)",
            new: "facts: (command.used == PanUse::Taken)",
        }],
        gate: Gate::Rules,
        at: (
            LENDER_PERSON,
            "",
            "facts: (command.used == PanUse::Taken) == people.any(|person| match person {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a field from facts with facts: none",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        /// Whether a member who joined holds the card already, as the command says: the fact\n        /// walks every member.\n        external Join(id) creates members, sent by Staff,\n            facts: (command.card_use == CardUse::Taken) == members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            }),\n",
            new: "        external Join(id) creates members, sent by Staff, facts: none,\n",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "external Join(id) creates members, sent by Staff, facts: none,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact that does not read a field from facts",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "facts: (command.card_use == CardUse::Taken) == members.any(",
            new: "facts: members.any(",
        }],
        gate: Gate::Rules,
        at: (GRAMMAR, "", "facts: members.any(|member| match member {"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact on the context alone",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
            new: "        /// Whether the order's lines are each of one at least.\n        external RecordPayment(id) on orders, sent by PaymentProvider,\n            facts: match orders.get(id) {\n                Some(Open(order)) => order.lines.all(|line: Line| line.quantity.at_least_one()),\n                Some(NotPlaced) | Some(Paid) | Some(Closed) | None => true,\n            },\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "facts: match orders.get(id) {"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact that says when a field from facts may be a value",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "facts: (command.card_use == CardUse::Taken) == members.any(",
            new: "facts: command.card_use == CardUse::Free || members.any(",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "facts: command.card_use == CardUse::Free || members.any(|member| match member {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: an internal command with a field from facts",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "    Take { amount: Money } creates Payment;",
            new: "    Take { amount: Money from facts } creates Payment;",
        }],
        gate: Gate::Rules,
        at: (GRAMMAR, "", "internal Take(id) creates payments;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact's match that leaves a state out",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_PERSON,
            old: "                NotRegistered => false,\n            }),",
            new: "            }),",
        }],
        gate: Gate::Rules,
        at: (
            LENDER_PERSON,
            "",
            "facts: (command.taken == PanUse::Taken) == people.any(|person| match person {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "facts: a fact's match with a wildcard",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_PERSON,
            old: "                NotRegistered => false,\n            }),",
            new: "                _ => false,\n            }),",
        }],
        gate: Gate::Rules,
        at: (LENDER_PERSON, "", "_ => false,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "rules: a file no mod reaches",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER,
            old: "pub mod scenarios;\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (
            LENDER_SCENARIOS,
            "",
            "//! The scenarios of the lender, proved on concrete values.",
        ),
        by: "unverified",
        taught: Taught::Yes,
    },
    Mistake {
        name: "policies: attempt of an external command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "                attempt Reward(member),",
            new: "                attempt Open(TillId::COUNTER), attempt Reward(member),",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "attempt Open(TillId::COUNTER), attempt Reward(member),",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "policies: later of an internal command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "                later Settle(TillId::COUNTER) { amount: price } because HotAggregate,",
            new: "                later Take(id) { amount: price } because HotAggregate,",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later Take(id) { amount: price } because HotAggregate,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "policies: later with a reason the frame does not know",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "{ amount: price } because HotAggregate,",
            new: "{ amount: price } because Busy,",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later Settle(TillId::COUNTER) { amount: price } because Busy,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "policies: later without a reason",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "{ amount: price } because HotAggregate,",
            new: "{ amount: price },",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later Settle(TillId::COUNTER) { amount: price },",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: one state written as a state of several",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "    initial: Till { takings: Money::ZERO },",
            new: "    initial: Opened { takings: Money::ZERO },",
        }],
        gate: Gate::Rules,
        at: (GRAMMAR, "", "initial: Opened { takings: Money::ZERO },"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a refused context its invariant keeps",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },",
            new: "            refuses { orders: { OrderId(1) => Order::Closed }, rest: empty },",
        }],
        gate: Gate::Verify(1),
        at: (
            SHOP,
            "",
            "refuses { orders: { OrderId(1) => Order::Closed }, rest: empty },",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an example names a scenario of another command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            shown by a_paid_order_is_packed_in_the_same_unit_of_work;",
            new: "            shown by an_order_is_placed_and_its_payment_asked_for;\n            // Of another command.",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "_keeps_the_invariants,",
            "shown by an_order_is_placed_and_its_payment_asked_for;",
        ),
        by: "named",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an actor turned away from a context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    an_actor_without_the_permit_is_turned_away {\n        when:",
            new: "    an_actor_without_the_permit_is_turned_away {\n        given:    initial,\n        when:",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "an_actor_without_the_permit_is_turned_away {",
            "given:    initial,",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a state of an example written with its aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Packed: given NotPacked, when Pack;",
            new: "        Packed: given Parcel::NotPacked, when Pack;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Packed: given Parcel::NotPacked, when Pack;"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field whose type is an aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    RecordPayment { payment: Payment } changes Order;",
            new: "    RecordPayment { payment: Payment, parcel: Parcel } changes Order;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment { payment: Payment, parcel: Parcel } changes Order;",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an actor's value of another type",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "when:    Customer(MemberId(1)) sends Accept(BookingId(1))",
            new: "when:    Customer(BookingId(1)) sends Accept(BookingId(1))",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "when:    Customer(BookingId(1)) sends Accept(BookingId(1))",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a key of another type",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "when:    Customer(MemberId(1)) sends Accept(BookingId(1))",
            new: "when:    Customer(MemberId(1)) sends Accept(MemberId(1))",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "when:    Customer(MemberId(1)) sends Accept(MemberId(1))",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a state of a context without its aggregate",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "then:    Hire { bookings: { BookingId(1) => Booking::Quoted {",
            new: "then:    Hire { bookings: { BookingId(1) => Quoted {",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "then:    Hire { bookings: { BookingId(1) => Quoted {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a way on that the first state does not name",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        NotPlaced => itself | Open | Paid | Closed,",
            new: "        NotPlaced => itself | Open | Paid,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "NotPlaced => itself | Open | Paid,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: the old field rank",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    steps left {\n        NotPlaced",
            new: "    rank {\n        NotPlaced",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "rank {"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: the old words proved by one step",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "creates orders, sent by Buyer(command.buyer), facts: none,\n",
            new: "creates orders, sent by Buyer(command.buyer), facts: none, proved by one step,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "proved by one step,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: the states of terminal joined by commas",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    terminal: Paid | Closed,",
            new: "    terminal: Paid, Closed,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "terminal: Paid, Closed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "by hand: a message on a clause of ensures",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    ensures\n        carried(shop, Routed::External(External::RecordPayment(id, command))) matches Ok(done)",
            new: "    ensures\n        #![verifier::custom_err(\"recording a payment breaks an invariant\")]\n        carried(shop, Routed::External(External::RecordPayment(id, command))) matches Ok(done)",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "#![verifier::custom_err(\"recording a payment breaks an invariant\")]",
        ),
        by: "escapes",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a command its decision rejects, ending in then",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:   after a_second_failed_payment_leaves_one_attempt,",
            new: "        given:   initial,",
        }],
        gate: Gate::Verify(3),
        at: (
            SHOP,
            "the_last_failed_payment_closes_the_order {",
            "events:  [Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    // What one block uses of another, which the rule `known` holds, and what `bounded_context!`
    // refuses itself of what a row of `policies` issues.
    Mistake {
        name: "command: a closure that binds a name again reads its own value",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "|total: Quantity, line: Line| total.plus(line.quantity)",
            new: "|total: Quantity, line: Line| total.plus(order.quantity)",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "total.plus(order.quantity)"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a field holds a value and no block (2)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    RecordPayment { payment: Payment } changes Order;",
            new: "    RecordPayment { payment: Payment, shop: Shop } changes Order;",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment { payment: Payment, shop: Shop } changes Order;",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a command changes an aggregate of the crate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    Pack creates Parcel;",
            new: "    Pack creates Box;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Pack creates Box;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a command is named in handles of its aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    handles: PlaceOrder, RecordPayment,",
            new: "    handles: PlaceOrder,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment { payment: Payment } changes Order;",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: every aggregate with events has a group in policies",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Parcel(id) {\n            Pack::Packed => nothing;\n        }\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Packed: NotPacked => Packed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row names a command of the crate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            Pack::Packed => nothing;",
            new: "            Wrap::Packed => nothing;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "        Packed: NotPacked => Packed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row stands in the group of the aggregate its command changes",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n        }\n        Parcel(id) {\n",
            new: "        }\n        Parcel(id) {\n            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "        ClosedOnLastAttempt:    Open => Closed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row binds only what its event carries",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "RecordPayment::Paid { address, items } => now Pack(id), outside Ship(id, address, items);",
            new: "RecordPayment::Paid { address, total } => now Pack(id), outside Ship(id, address, total);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::Paid { address, total } => now Pack(id), outside Ship(id, address, total);",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: decide names only states of the aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n",
            new: "        Paid | Closed | Shipped => nothing,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Paid | Closed | Shipped => nothing,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a state nothing is read from is written by its name alone",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,",
            new: "        Paid | Closed(_) => nothing,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Paid | Closed(_) => nothing,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a state bound to a name nothing reads",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        ClosedOnLastAttempt:    Open => Closed,",
            new: "        ClosedOnLastAttempt:    Open(order) => Closed,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "ClosedOnLastAttempt:    Open(order) => Closed,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow gives each field of its state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "address: order.address, lines: order.lines, attempts: order.attempts.one_fewer() },",
            new: "address: order.address, attempts: order.attempts.one_fewer() },",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Open { buyer: order.buyer,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow gives only fields of its state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "attempts: order.attempts.one_fewer() },",
            new: "attempts: order.attempts.one_fewer(), due: order.attempts },",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Open { buyer: order.buyer,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow starts at a state of the aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Placed { buyer: BuyerId, address: Address, lines: Lines }: NotPlaced =>",
            new: "Placed { buyer: BuyerId, address: Address, lines: Lines }: Draft =>",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Placed { buyer: BuyerId, address: Address, lines: Lines }: Draft =>",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example writes its state as it holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "given NotPlaced, when PlaceOrder { lines: Lines::EMPTY, ..place };",
            new: "given NotPlaced {}, when PlaceOrder { lines: Lines::EMPTY, ..place };",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "reject NothingOrdered: given NotPlaced {}, when PlaceOrder { lines: Lines::EMPTY, ..place };",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example writes each field of its command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "let place = PlaceOrder { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"),\n",
            new: "let place = PlaceOrder { buyer: BuyerId(1),\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "let place = PlaceOrder { buyer: BuyerId(1),"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a row of several states reads what each holds",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "            if command.today > booking.due { Expired } else { nothing },",
            new: "            if command.today > booking.due && booking.price <= Money::LIMIT { Expired } else { nothing },",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "if command.today > booking.due && booking.price <= Money::LIMIT { Expired } else { nothing },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a fact names states of the aggregate of its table",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "                Some(Joined) | Some(Rewarded) => true,",
            new: "                Some(Joined) | Some(Banned) => true,",
        }],
        gate: Gate::Rules,
        at: (GRAMMAR, "", "== match members.get(command.member) {"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a fact names every state",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "                Some(Joined) | Some(Rewarded) => true,",
            new: "                Some(Joined) => true,",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "facts: (command.membership == Membership::Member) == match members.get(command.member) {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a fact reads fields of its command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "held.card == command.card,",
            new: "held.card == command.cards,",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "Joined(held) | Rewarded(held) => held.card == command.cards,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row of waiting writes a state nothing is read from by its name alone",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            Open => Payment(id: OrderId),",
            new: "            Open(_) => Payment(id: OrderId),",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Open(_) => Payment(id: OrderId),"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row of waiting names a state of its table",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            Open => Payment(id: OrderId),",
            new: "            order => Payment(id: OrderId),",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "order => Payment(id: OrderId),"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a state that lives without a row of waiting",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Parcel(id) {\n            // A packed parcel is shipped from outside, and nothing comes back.\n            Packed => nothing;\n        }\n",
            new: "",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "    waiting {"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a row of waiting of a terminal state",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "            Open => Payment(id: OrderId), asked by AskPayment(id);\n",
            new: "            Open => Payment(id: OrderId), asked by AskPayment(id);\n            Paid => nothing;\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "            Paid => nothing;"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a permit reads fields of its command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "creates orders, sent by Buyer(command.buyer)",
            new: "creates orders, sent by Buyer(command.by)",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external PlaceOrder(id) creates orders, sent by Buyer(command.by),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a command a row issues is written with its fields",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "later Settle(TillId::COUNTER) { amount: price } because",
            new: "later Settle(TillId::COUNTER) because",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later Settle(TillId::COUNTER) because HotAggregate,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: the context an invariant refuses holds states of its tables",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },",
            new: "refuses { orders: { OrderId(1) => Parcel::Packed }, rest: empty },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "refuses { orders: { OrderId(1) => Parcel::Packed }, rest: empty },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario names an actor of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when:     Buyer(BuyerId(1)) sends RecordPayment",
            new: "when:     Courier sends RecordPayment",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:     Courier sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario writes values of their types and states with their aggregate (3)",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "then:    Hire { bookings: { BookingId(1) => Booking::Quoted {",
            new: "then:    Hire { bookings: { MemberId(1) => Booking::Quoted {",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "then:    Hire { bookings: { MemberId(1) => Booking::Quoted {",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario names no value of an actor that carries none",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when:     Buyer(BuyerId(1)) sends RecordPayment",
            new: "when:     PaymentProvider(BuyerId(1)) sends RecordPayment",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:     PaymentProvider(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario sends a command of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7))",
            new: "when:     Buyer(BuyerId(1)) sends Refund(OrderId(7))",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:     Buyer(BuyerId(1)) sends Refund(OrderId(7)) { payment: Payment::Succeeded },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario sends an external command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "when:     Buyer(BuyerId(1)) sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },",
            new: "when:     Buyer(BuyerId(1)) sends Pack(OrderId(7)),",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:     Buyer(BuyerId(1)) sends Pack(OrderId(7)),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a scenario writes the fields of its command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "{ payment: Payment::Succeeded },\n        rejected:",
            new: "{ paid: Payment::Succeeded },\n        rejected:",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:     PaymentProvider sends RecordPayment(OrderId(7)) { paid: Payment::Succeeded },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context written out names fields of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "then:    Shop { orders: { OrderId(7) => Order::Closed } },",
            new: "then:    Shop { orders: { OrderId(7) => Order::Closed }, boxes: { OrderId(7) => Order::Paid } },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Closed }, boxes: { OrderId(7) => Order::Paid } },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context written out holds each state as it holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "address, lines, attempts: Attempts::THREE } } },",
            new: "address, lines } } },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address, lines } } },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context written out holds the aggregates of its tables",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "parcels: { OrderId(7) => Parcel::Packed } },\n        events:",
            new: "parcels: { OrderId(7) => Order::Packed } },\n        events:",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "then:    Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Order::Packed } },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events names an aggregate the context holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "[Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt]",
            new: "[Box(OrderId(7)): RecordPayment::ClosedOnLastAttempt]",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Box(OrderId(7)): RecordPayment::ClosedOnLastAttempt],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events names the key of an aggregate held by key",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "[Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt]",
            new: "[Order: RecordPayment::ClosedOnLastAttempt]",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Order: RecordPayment::ClosedOnLastAttempt],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events names no key of an aggregate alone",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "Book: Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(3000000) }",
            new: "Book(LoanId { application: ApplicationId(10) }): Post::Posted { debit: Account::Cash, credit: Account::LoansReceivable, amount: Paise(3000000) }",
        }],
        gate: Gate::Rules,
        at: (
            LENDER_SCENARIOS,
            "",
            "Book(LoanId { application: ApplicationId(10) }): Post::Posted",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events names a command of the crate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "[Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt]",
            new: "[Order(OrderId(7)): Refund::ClosedOnLastAttempt]",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "events:  [Order(OrderId(7)): Refund::ClosedOnLastAttempt],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events names a command of the aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "[Order(OrderId(7)): RecordPayment::ClosedOnLastAttempt]",
            new: "[Order(OrderId(7)): Pack::Packed]",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "events:  [Order(OrderId(7)): Pack::Packed],"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events states what each event carries",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "RecordPayment::Paid { address: Address(\"12 Mill Lane\"), items: Quantity(2) },",
            new: "RecordPayment::Paid,",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Order(OrderId(7)): RecordPayment::Paid,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events states nothing of an event that carries nothing",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Parcel(OrderId(7)): Pack::Packed,",
            new: "Parcel(OrderId(7)): Pack::Packed { items: Quantity(2) },",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "Parcel(OrderId(7)): Pack::Packed { items: Quantity(2) },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: outside names a request of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "outside: [TellClosed(OrderId(7))],",
            new: "outside: [TellShipped(OrderId(7))],",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "outside: [TellShipped(OrderId(7))],"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: outside gives a request one value for each type",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "outside: [Ship(OrderId(7), Address(\"12 Mill Lane\"), Quantity(2))],",
            new: "outside: [Ship(OrderId(7), Quantity(2))],",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "outside: [Ship(OrderId(7), Quantity(2))],"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: later puts off an external command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        outside: [HandOver(BookingId(1))],\n        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
            new: "        outside: [HandOver(BookingId(1))],\n        later:   [Take(BookingId(1)) { amount: Money(5) } because HotAggregate],",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later:   [Take(BookingId(1)) { amount: Money(5) } because HotAggregate],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: later gives one of the frames reasons",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        outside: [HandOver(BookingId(1))],\n        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
            new: "        outside: [HandOver(BookingId(1))],\n        later:   [Settle(TillId(1)) { amount: Money(5) } because Busy],",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "later:   [Settle(TillId(1)) { amount: Money(5) } because Busy],",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: rejected names an error of the command",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "rejected: Repay::MoreThanOwed { owed: Paise(3000000) },",
            new: "rejected: Repay::Overpaid,",
        }],
        gate: Gate::Rules,
        at: (LENDER_SCENARIOS, "", "rejected: Repay::Overpaid,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: rejected states what the error carries",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "rejected: Repay::MoreThanOwed { owed: Paise(3000000) },",
            new: "rejected: Repay::MoreThanOwed,",
        }],
        gate: Gate::Rules,
        at: (LENDER_SCENARIOS, "", "rejected: Repay::MoreThanOwed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: rejected states only what the error carries",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "rejected: Repay::MoreThanOwed { owed: Paise(3000000) },",
            new: "rejected: Repay::MoreThanOwed { due: Paise(3000000) },",
        }],
        gate: Gate::Rules,
        at: (
            LENDER_SCENARIOS,
            "",
            "rejected: Repay::MoreThanOwed { due: Paise(3000000) },",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: reply waits for a row of waiting",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],\n        outside: [AskPayment(OrderId(7))],\n        reply:   Waiting(Payment(OrderId(7))),",
            new: "PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],\n        outside: [AskPayment(OrderId(7))],\n        reply:   Waiting(Shipment(OrderId(7))),",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "reply:   Waiting(Shipment(OrderId(7))),"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: reply gives what is awaited one value for each type",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],\n        outside: [AskPayment(OrderId(7))],\n        reply:   Waiting(Payment(OrderId(7))),",
            new: "PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],\n        outside: [AskPayment(OrderId(7))],\n        reply:   Waiting(Payment(OrderId(7), OrderId(8))),",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "reply:   Waiting(Payment(OrderId(7), OrderId(8))),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: now carries out an internal command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "now Take(id) { amount: price },",
            new: "now Settle(TillId::COUNTER) { amount: price },",
        }],
        gate: Gate::Rules,
        at: (
            GRAMMAR,
            "",
            "now Settle(TillId::COUNTER) { amount: price },",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: outside sends a request of the context",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "=> outside TellClosed(id);",
            new: "=> outside TellShipped(id);",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "RecordPayment::ClosedOnLastAttempt     => outside TellShipped(id);",
        ),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a group of policies is of an aggregate a table holds",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Parcel(id) {\n            Pack::Packed => nothing;",
            new: "        Box(id) {\n            Pack::Packed => nothing;",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "        Packed: NotPacked => Packed,"),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: initial builds a state of the aggregate",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    initial: NotPlaced,\n",
            new: "    initial: Draft,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "initial: Draft,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: initial builds a state of the aggregate (2)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    initial: NotPlaced,\n",
            new: "    initial: Open,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "initial: Open,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an entry without the `,` that ends it",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    initial: NotPlaced,\n",
            new: "    initial: NotPlaced\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "initial: NotPlaced"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    // What Verus says where a proof the blocks write fails, in batches whose messages do not hide
    // each other: the shop's blocks, its aggregates and proofs by hand, a quantifier without a
    // trigger (which stops Verus before it proves anything), the lender, and the tool hire.
    Mistake {
        name: "aggregate: a value refused that keeps its invariant",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "quantity: Quantity::NONE }]), attempts: Attempts::THREE },",
            new: "quantity: Quantity(2) }]), attempts: Attempts::THREE },",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "", "refuses { buyer:"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: may become that is not transitive",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Open(before) => itself(after): after.attempts <= before.attempts,",
            new: "Open(before) => itself(after): after.attempts == before.attempts.one_fewer() || after.attempts == before.attempts,",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "", "Open(before) => itself(after)"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: steps left that do not fall",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "NotPlaced => 5,",
            new: "NotPlaced => 3,",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "", "NotPlaced => 3,"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example that does not walk its arrow (another payment)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Paid:                   given open, when RecordPayment { payment: Payment::Succeeded };",
            new: "Paid:                   given open, when RecordPayment { payment: Payment::Failed };",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "", "        Paid:  "),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an arrow that breaks an invariant, from a decision that lets an empty order through",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "if command.lines.is_empty() || !command.lines.all(",
            new: "if !command.lines.all(",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "", ": NotPlaced => Open {"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error example that is not rejected, from a decision that lets an empty order through",
        example: Example::Shop,
        edits: &[],
        gate: Gate::Verify(4),
        at: (SHOP, "", "reject NothingOrdered:"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: events that are false, of the first command",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "events:  [Order(OrderId(7)): PlaceOrder::Placed { buyer: BuyerId(1), address, lines }],",
            new: "events:  [Order(OrderId(7)): PlaceOrder::Placed { buyer: BuyerId(2), address, lines }],",
        }],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "then:    Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address, lines, attempts: Attempts::THREE } } },",
            "events:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an actor that may not send",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    a_paid_order_is_packed_in_the_same_unit_of_work {\n        given:   after an_order_is_placed_and_its_payment_asked_for,\n        when:    PaymentProvider sends",
            new: "    a_paid_order_is_packed_in_the_same_unit_of_work {\n        given:   after an_order_is_placed_and_its_payment_asked_for,\n        when:    Buyer(BuyerId(1)) sends",
        }],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "",
            "a_paid_order_is_packed_in_the_same_unit_of_work {",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a then that leaves out a table the chain changes",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        then:    Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },",
            new: "        then:    Shop { orders: { OrderId(7) => Order::Paid } },",
        }],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "a_paid_order_is_packed_in_the_same_unit_of_work {",
            "then:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a false list of requests (none sent out)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "outside: [Ship(OrderId(7), Address(\"12 Mill Lane\"), Quantity(2))],",
            new: "outside: [],",
        }],
        gate: Gate::Verify(4),
        at: (SHOP, "Parcel(OrderId(7)): Pack::Packed,", "outside:"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a table the chain leaves otherwise",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "attempts: Attempts::ONE, ..before } } },",
            new: "attempts: Attempts::THREE, ..before } } },",
        }],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "given:   after a_failed_payment_asks_again_and_packs_nothing,",
            "then:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context supposed that is not steady (no attempts left)",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        given:    supposing Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after",
            new: "        given:    supposing Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::NONE } }, rest: after",
        }],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "a_rejection_inside_the_chain_rejects_the_whole_command {",
            "given:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a rejection that does not happen",
        example: Example::Shop,
        edits: &[],
        gate: Gate::Verify(4),
        at: (
            SHOP,
            "",
            "a_rejection_inside_the_chain_rejects_the_whole_command {",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a way of may become a state cannot stay by",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Open(before) => itself(after): after.attempts <= before.attempts,",
            new: "Open(before) => itself(after): after.attempts <= before.attempts.one_fewer(),",
        }],
        gate: Gate::Verify(5),
        at: (SHOP, "", "Open(before) => itself(after)"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an event that goes along no way of may become",
        example: Example::Shop,
        edits: &[],
        gate: Gate::Verify(5),
        at: (SHOP, "", "handles: PlaceOrder, RecordPayment,"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a terminal state in steps left",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        Open(order) => order.attempts.count() + 1,\n",
            new: "        Open(order) => order.attempts.count() + 1,\n        Paid => 1,\n",
        }],
        gate: Gate::Rules,
        at: (SHOP, "", "Paid => 1,"),
        by: "unparsed",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an example that starts from a value its invariant refuses",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "Paid:                   given open, when RecordPayment { payment: Payment::Succeeded };",
            new: "Paid:                   given Open { attempts: Attempts::NONE, ..open }, when RecordPayment { payment: Payment::Succeeded };",
        }],
        gate: Gate::Verify(5),
        at: (SHOP, "", "        Paid:  "),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an invariant the initial context breaks",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "paid_orders_are_packed: forall |id: OrderId|",
            new: "paid_orders_are_packed: (exists |any: OrderId| orders.has(any)) && forall |id: OrderId|",
        }],
        gate: Gate::Verify(5),
        at: (SHOP, "", "paid_orders_are_packed:"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a proof by hand that says no command follows where one does",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "lemma_one_command_follows::<Shop>(shop, routed, pack);",
            new: "lemma_quiet_command::<Shop>(shop, routed);",
        }],
        gate: Gate::Verify(5),
        at: (
            SHOP,
            "lemma_quiet_command::<Shop>(paid, Routed::Internal(pack));",
            "lemma_quiet_command::<Shop>(shop, routed);",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a proof by hand that says a command follows where none does",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    } else {\n        lemma_quiet_command::<Shop>(shop, routed);",
            new: "    } else {\n        lemma_one_command_follows::<Shop>(shop, routed, Internal::Pack(id, Pack));",
        }],
        gate: Gate::Verify(5),
        at: (SHOP, "", "lemma_one_command_follows::<Shop>(shop, routed,"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a quantifier of a proof by hand without a trigger",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "    lemma_handled_in::<OrderId, RecordPayment, DomainEvent>(shop.orders, id, command);\n",
            new: "    lemma_handled_in::<OrderId, RecordPayment, DomainEvent>(shop.orders, id, command);\n    assert(forall|attempt: int| 0 <= attempt ==> attempt < attempt + 1);\n",
        }],
        gate: Gate::Verify(6),
        at: (SHOP, "", "assert(forall|attempt: int|"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: an aggregate in a context refused that breaks its state's invariant",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "            // A loan with no application behind it.\n            refuses {\n                loans: {\n                    LoanId { application: ApplicationId(1) } =>\n                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) },",
            new: "            // A loan with no application behind it.\n            refuses {\n                loans: {\n                    LoanId { application: ApplicationId(1) } =>\n                        Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(200) },",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_CONTEXT,
            "// A loan with no application behind it.",
            "Loan::Outstanding",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a context refused whose list does not hold the keys of its table",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_CONTEXT,
            old: "                opened: [LoanId { application: ApplicationId(1) }, LoanId { application: ApplicationId(2) }],",
            new: "                opened: [LoanId { application: ApplicationId(2) }],",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_CONTEXT,
            "// One person with two open loans.",
            "opened:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an aggregate alone that is not what the chain leaves",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "cash: Turnover { debit: Total(2000000), credit: Total(5000000) },",
            new: "cash: Turnover { debit: Total(3000000), credit: Total(5000000) },",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "a_repayment_posts_to_the_book_in_the_same_command {",
            "then:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: facts that are false of the context",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "open_loans: OpenLoans::HasOne",
            new: "open_loans: OpenLoans::HasNone",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "accepting_an_offer_while_the_applicant_has_an_open_loan_is_rejected {",
            "when:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a context supposed that writes a listed table without its list",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "        given:    supposing Lender {\n            book: Book {",
            new: "        given:    supposing Lender {\n            loans: { LoanId { application: ApplicationId(1) } => Loan::Outstanding { borrower: PersonId(1), principal: Paise(100), outstanding: Paise(100) } },\n            book: Book {",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "a_manual_entry_that_would_overflow_the_book_is_rejected {",
            "given:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a decision that does not reject with the error the scenario names",
        example: Example::Lender,
        edits: &[],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "accepting_an_offer_while_the_applicant_has_an_open_loan_is_rejected {",
            "rejected:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: untrue facts that are true",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "    accepting_an_offer_with_the_untrue_fact_of_no_open_loan_is_turned_away {\n        given: after the_second_application_is_offered,\n        when:  Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {\n            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasNone, room: BookRoom::HasRoom,",
            new: "    accepting_an_offer_with_the_untrue_fact_of_no_open_loan_is_turned_away {\n        given: after the_second_application_is_offered,\n        when:  Borrower(PersonId(1)) sends AcceptOffer(ApplicationId(20)) {\n            by: PersonId(1), today: Day(105), open_loans: OpenLoans::HasOne, room: BookRoom::HasRoom,",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "",
            "accepting_an_offer_with_the_untrue_fact_of_no_open_loan_is_turned_away {",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: the frame's lemma of a sum given the table after the step",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_APPLICATIONS,
            old: "                lemma_sum_along_created(\n                    lender.loans,",
            new: "                lemma_sum_along_created(\n                    opened.0.loans,",
        }],
        gate: Gate::Verify(7),
        at: (LENDER_APPLICATIONS, "", "lemma_sum_along_created("),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: an error that does not carry what the scenario says",
        example: Example::Lender,
        edits: &[Edit {
            file: LENDER_SCENARIOS,
            old: "rejected: Repay::MoreThanOwed { owed: Paise(3000000) },",
            new: "rejected: Repay::MoreThanOwed { owed: Paise(2000000) },",
        }],
        gate: Gate::Verify(7),
        at: (
            LENDER_SCENARIOS,
            "when:     Borrower(PersonId(1)) sends Repay(LoanId { application: ApplicationId(10) }) { by: PersonId(1), amount: Paise(4000000), room: BookRoom::HasRoom },",
            "rejected:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: an initial value that breaks its invariant",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "initial: Till { takings: Money::ZERO },",
            new: "initial: Till { takings: Money::LIMIT.plus(Money::LIMIT) },",
        }],
        gate: Gate::Verify(8),
        at: (GRAMMAR, "", "initial: Till"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "aggregate: a state that is not terminal and ranks 0",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        Accepted => 1,",
            new: "        Accepted => 0,",
        }],
        gate: Gate::Verify(8),
        at: (GRAMMAR, "", "Accepted => 0,"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: an error example that starts from a value its invariant refuses",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "reject NotAccepted: given Quoted { member: MemberId(1), price: Money(5),",
            new: "reject NotAccepted: given Quoted { member: MemberId(1), price: Money(2000000),",
        }],
        gate: Gate::Verify(8),
        at: (GRAMMAR, "", "reject NotAccepted:"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: two keys of a table written out in a refused context that are one value",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "                rest: empty,",
            new: "                tills: { TillId(1) => Till { takings: Money(5) }, TillId::COUNTER => Till { takings: Money(5) } },\n                rest: empty,",
        }],
        gate: Gate::Verify(8),
        at: (GRAMMAR, "            refuses {", "tills: {"),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a later left out, of a first event that issues several things",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        outside: [HandOver(BookingId(2))],\n        later:   [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
            new: "        outside: [HandOver(BookingId(2))],",
        }],
        gate: Gate::Verify(8),
        at: (
            GRAMMAR,
            "",
            "    a_second_collection_attempts_the_reward_and_goes_on {",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: two keys of a table written out in then that are one value",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "tills: { TillId(1) => Till { takings: Money(5) } }",
            new: "tills: { TillId(1) => Till { takings: Money(5) }, TillId::COUNTER => Till { takings: Money(5) } }",
        }],
        gate: Gate::Verify(8),
        at: (
            GRAMMAR,
            "when:    System sends Settle(TillId(1)) { amount: Money(5) },",
            "then:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a later that is false, of one command",
        example: Example::Grammar,
        edits: &[Edit {
            file: GRAMMAR,
            old: "        events:  [Till(TillId(1)): Open::Opened],\n        outside: [],",
            new: "        events:  [Till(TillId(1)): Open::Opened],\n        outside: [],\n        later:    [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],",
        }],
        gate: Gate::Verify(8),
        at: (
            GRAMMAR,
            "events:  [Till(TillId(1)): Open::Opened],",
            "later:",
        ),
        by: "error",
        taught: Taught::Yes,
    },
    Mistake {
        name: "context: a command that creates routed on its table",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "external PlaceOrder(id) creates orders,",
            new: "external PlaceOrder(id) on orders,",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "external PlaceOrder(id) on orders, sent by Buyer(command.buyer),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "command: a command that creates decided in a state not its initial one",
        example: Example::Shop,
        edits: &[
            Edit {
                file: SHOP,
                old: "        Packed: NotPacked => Packed,\n",
                new: "        Packed: Packed => Packed,\n",
            },
            Edit {
                file: SHOP,
                old: "        NotPacked => Packed,\n    }\n",
                new: "        Packed => Packed,\n    }\n",
            },
            Edit {
                file: SHOP,
                old: "        Packed: given NotPacked, when Pack;",
                new: "        Packed: given Packed, when Pack;",
            },
        ],
        gate: Gate::Rules,
        at: (
            SHOP,
            "errors: none,\n\n    decide {\n        Packed",
            "Packed => Packed,",
        ),
        by: "known",
        taught: Taught::Yes,
    },
    Mistake {
        name: "scenario: a command written by its name alone that carries something",
        example: Example::Shop,
        edits: &[Edit {
            file: SHOP,
            old: "        when:    PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },\n        then:    Shop { orders: { OrderId(7) => Order::Paid }",
            new: "        when:    PaymentProvider sends RecordPayment(OrderId(7)),\n        then:    Shop { orders: { OrderId(7) => Order::Paid }",
        }],
        gate: Gate::Rules,
        at: (
            SHOP,
            "",
            "when:    PaymentProvider sends RecordPayment(OrderId(7)),",
        ),
        by: "known",
        taught: Taught::Yes,
    },
];
