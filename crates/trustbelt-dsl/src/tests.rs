//! Each block: an input it accepts and what it becomes, and inputs it refuses with the message.

use proc_macro2::TokenStream;

type Expand = fn(TokenStream) -> syn::Result<TokenStream>;

fn tokens(text: &str) -> TokenStream {
    text.parse().expect("the sample is Rust tokens")
}

/// What a block becomes, with the spaces `quote` writes, the doc comments it passes on and the
/// messages of its assertions removed, for matching; `told` reads the messages.
fn becomes(expand: Expand, text: &str) -> String {
    without_messages(&told(expand, text))
}

/// What a block becomes, with the spaces `quote` writes and the doc comments it passes on removed,
/// `vstd`'s prelude read without its path (`::vstd::prelude::Seq` as `Seq`, which
/// `the_blocks_write_what_they_write_of_vstd_by_its_path` holds), and the message of each
/// assertion kept.
fn told(expand: Expand, text: &str) -> String {
    match expand(tokens(text)) {
        Ok(out) => given_back(&without_docs(
            &out.to_string()
                .replace(' ', "")
                .replace("::vstd::prelude::", ""),
        )),
        Err(error) => panic!("refused: {error}"),
    }
}

/// The items a scenario writes beside its lemma, each read under the name its module gives it
/// back (`fngiven(` for `fngiven_of_a_paid_order(`), as the tests of what a scenario writes name
/// them; `a_scenario_writes_its_lemma_and_beside_it_a_module_of_its_name` holds what is written.
fn given_back(out: &str) -> String {
    let mut out = out.to_string();
    let mut from = 0;
    while let Some(at) = out[from..].find("pubmod") {
        let start = from + at + "pubmod".len();
        let Some(open) = out[start..].find('{') else {
            break;
        };
        let module = out[start..start + open].to_string();
        from = start;
        if !out[start + open..].starts_with("{pubusesuper::") {
            continue;
        }
        let ending = format!("_of_{module}(");
        let mut renamed = String::new();
        let mut rest = out.as_str();
        while let Some(found) = rest.find(&ending) {
            let before = &rest[..found];
            let name_start = before.rfind("fn").map(|f| f + 2);
            match name_start {
                Some(n)
                    if before[n..]
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_') =>
                {
                    renamed.push_str(before);
                    renamed.push('(');
                }
                _ => {
                    renamed.push_str(before);
                    renamed.push_str(&ending);
                }
            }
            rest = &rest[found + ending.len()..];
        }
        renamed.push_str(rest);
        out = renamed;
    }
    out
}

/// What the blocks write of `vstd` they write by its path, so that a file of blocks imports
/// nothing for it: in what each block of the three examples becomes, every name of `vstd`'s
/// prelude a block writes (`Map`, `Seq`, `map!`, `seq!`, `int`, `nat`, `StructuralEq`, and
/// `Ghost` as a type) stands in a path (`::vstd::prelude::Seq`, `::vstd::seq::Seq`). `Ghost(..)` as a value stands bare, since
/// `verus!` reads it by that name and writes its path itself.
/// The files of the grammar example, each with its path in the crate: a crate of several files,
/// as an author writes one of its size.
pub(crate) const GRAMMAR_FILES: [(&str, &str); 17] = [
    (
        "src/lib.rs",
        include_str!("../../../example/grammar/domain/src/lib.rs"),
    ),
    (
        "src/values.rs",
        include_str!("../../../example/grammar/domain/src/values.rs"),
    ),
    (
        "src/member.rs",
        include_str!("../../../example/grammar/domain/src/member.rs"),
    ),
    (
        "src/booking.rs",
        include_str!("../../../example/grammar/domain/src/booking.rs"),
    ),
    (
        "src/till.rs",
        include_str!("../../../example/grammar/domain/src/till.rs"),
    ),
    (
        "src/course.rs",
        include_str!("../../../example/grammar/domain/src/course.rs"),
    ),
    (
        "src/rack.rs",
        include_str!("../../../example/grammar/domain/src/rack.rs"),
    ),
    (
        "src/book.rs",
        include_str!("../../../example/grammar/domain/src/book.rs"),
    ),
    (
        "src/yard.rs",
        include_str!("../../../example/grammar/domain/src/yard.rs"),
    ),
    (
        "src/context.rs",
        include_str!("../../../example/grammar/domain/src/context.rs"),
    ),
    (
        "src/scenarios/mod.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/mod.rs"),
    ),
    (
        "src/scenarios/joining.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/joining.rs"),
    ),
    (
        "src/scenarios/booking.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/booking.rs"),
    ),
    (
        "src/scenarios/rack.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/rack.rs"),
    ),
    (
        "src/scenarios/course.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/course.rs"),
    ),
    (
        "src/scenarios/book.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/book.rs"),
    ),
    (
        "src/scenarios/yard.rs",
        include_str!("../../../example/grammar/domain/src/scenarios/yard.rs"),
    ),
];

/// The grammar example's files joined, as text.
pub(crate) fn grammar_text() -> String {
    GRAMMAR_FILES
        .iter()
        .map(|(_, text)| *text)
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn the_blocks_write_what_they_write_of_vstd_by_its_path() {
    use proc_macro2::TokenTree;
    const NAMES: [&str; 8] = [
        "Map",
        "Seq",
        "Set",
        "map",
        "seq",
        "int",
        "nat",
        "StructuralEq",
    ];
    fn walk(tokens: TokenStream, bare: &mut Vec<String>) {
        let trees: Vec<TokenTree> = tokens.into_iter().collect();
        for (at, tree) in trees.iter().enumerate() {
            let text = |index: usize| trees.get(index).map(ToString::to_string);
            match tree {
                TokenTree::Group(group) => walk(group.stream(), bare),
                TokenTree::Ident(ident) => {
                    let name = ident.to_string();
                    let ghost_type = name == "Ghost" && text(at + 1).as_deref() == Some("<");
                    if !NAMES.contains(&name.as_str()) && !ghost_type {
                        continue;
                    }
                    let after_dot = at > 0 && text(at - 1).as_deref() == Some(".");
                    let pathed = at >= 2
                        && text(at - 2).as_deref() == Some(":")
                        && text(at - 1).as_deref() == Some(":");
                    if !after_dot && !pathed {
                        bare.push(name);
                    }
                }
                TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            }
        }
    }
    for text in GRAMMAR_FILES.iter().map(|(_, text)| *text).chain([
        include_str!("../../../example/shop/domain/src/lib.rs"),
        include_str!("../../../example/lender/domain/src/value_objects.rs"),
        include_str!("../../../example/lender/domain/src/application/aggregate.rs"),
        include_str!("../../../example/lender/domain/src/application/accept_offer.rs"),
        include_str!("../../../example/lender/domain/src/scenarios.rs"),
    ]) {
        let file = syn::parse_file(text).expect("the example parses");
        for item in file.items {
            let syn::Item::Macro(call) = item else {
                continue;
            };
            let Some(name) = call.mac.path.segments.last().map(|s| s.ident.to_string()) else {
                continue;
            };
            let expanded = match name.as_str() {
                "value_objects" => crate::expand_value_objects(call.mac.tokens),
                "aggregate" => crate::expand_aggregate(call.mac.tokens),
                "command" => crate::expand_command(call.mac.tokens),
                "bounded_context" => crate::expand_bounded_context(call.mac.tokens),
                "scenario" => crate::expand_scenario(call.mac.tokens),
                _ => continue,
            };
            let mut bare = Vec::new();
            walk(expanded.expect("the example's block expands"), &mut bare);
            assert_eq!(bare, Vec::<String>::new(), "`{name}!` writes these bare");
        }
    }
}

/// The text without the messages of its assertions, `#[verifier::custom_err("...")]`.
fn without_messages(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("#[verifier::custom_err(\"") {
        out.push_str(&rest[..at]);
        let after = &rest[at + "#[verifier::custom_err(\"".len()..];
        let mut escaped = false;
        let close = after.char_indices().find(|(_, c)| {
            let end = *c == '"' && !escaped;
            escaped = *c == '\\' && !escaped;
            end
        });
        match close {
            Some((close, _)) if after[close..].starts_with("\")]") => {
                rest = &after[close + "\")]".len()..];
            }
            Some(_) | None => panic!("a message that does not close: {after}"),
        }
    }
    out.push_str(rest);
    out
}

/// The text without its doc attributes, `#[doc="..."]` and `#[doc=r"..."]`.
fn without_docs(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("#[doc=") {
        out.push_str(&rest[..at]);
        let after = &rest[at..];
        let Some(open) = after.find('"') else {
            out.push_str(after);
            return out;
        };
        let Some(close) = after[open + 1..].find("\"]") else {
            out.push_str(after);
            return out;
        };
        rest = &after[open + 1 + close + 2..];
    }
    out.push_str(rest);
    out
}

fn refused(expand: Expand, text: &str) -> String {
    match expand(tokens(text)) {
        Ok(_) => panic!("accepted: {text}"),
        Err(error) => error.to_string(),
    }
}

fn says(message: &str, parts: &[&str]) {
    for part in parts {
        assert!(message.contains(part), "`{part}` is not in: {message}");
    }
}

fn holds(out: &str, parts: &[&str]) {
    for part in parts {
        let part = without_docs(&part.replace(' ', "").replace("::vstd::prelude::", ""));
        assert!(out.contains(&part), "`{part}` is not in: {out}");
    }
}

/// The text without the lines that hold `marker`.
fn without(text: &str, marker: &str) -> String {
    text.lines()
        .filter(|line| !line.contains(marker))
        .collect::<Vec<_>>()
        .join("\n")
}

const VALUE_OBJECTS: &str = r#"
    /// How many attempts to pay are left.
    Attempts(u8) {
        const THREE = 3;
        const NONE = 0;
        fn more_than_one(self) -> bool { self > 1 }
        fn up_to_three(self, other: Attempts) -> bool { other <= THREE - self }
        fn count(self) -> nat { self }
        fn one_fewer(self) -> Attempts { if self > NONE { self - 1 } else { self } }
    }
    /// Payment.
    Payment { Succeeded, Failed }
"#;

#[test]
fn value_objects_writes_each_operation_as_a_formula_and_as_code_proved_equal() {
    let out = becomes(crate::expand_value_objects, VALUE_OBJECTS);
    holds(
        &out,
        &[
            "pub struct Attempts(pub u8);",
            "pub const THREE: Attempts = Attempts(3);",
            "pub open spec fn spec_more_than_one(self) -> bool { (self.0 as int) > 1 }",
            "pub fn more_than_one(self) -> (out: bool) ensures out == self.spec_more_than_one(), { self.0 > 1 }",
            "pub open spec fn spec_count(self) -> nat { ((self.0 as int)) as nat }",
            "Attempts((if (self.0 as int) > (Attempts::NONE.0 as int) { (self.0 as int) - 1 } else { (self.0 as int) }) as u8)",
            "Attempts(if self.0 > Attempts::NONE.0 { { assert((u8::MIN as int) <= (self.0 - 1) && (self.0 - 1) <= (u8::MAX as int)); self.0 - 1 } } else { self.0 })",
            "impl ::trustbelt_domain::table::Key for Attempts",
            "pub enum Payment { Succeeded, Failed }",
        ],
    );
    assert!(!out.contains("fncount("), "a measure is a formula only");
}

/// An operation reads each constant of its type by its name, as the number it stands for, in
/// its formula and in its code; a constant written by its path, `Attempts::THREE` or
/// `Self::THREE`, is read the same.
#[test]
fn value_objects_reads_a_constant_by_its_name_in_an_operation() {
    let out = becomes(crate::expand_value_objects, VALUE_OBJECTS);
    holds(
        &out,
        &[
            "pub open spec fn spec_up_to_three(self, other: Attempts) -> bool { (other.0 as int) <= (Attempts::THREE.0 as int) - (self.0 as int) }",
            "{ other.0 <= Attempts::THREE.0 - self.0 }",
        ],
    );
    for path in ["Attempts::THREE", "Self::THREE"] {
        let out = becomes(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace("other <= THREE - self", &format!("other <= {path} - self")),
        );
        holds(&out, &["{ other.0 <= Attempts::THREE.0 - self.0 }"]);
    }
}

/// A literal in an operation that is the number of a constant of its type is refused, naming
/// the constant, and so is a parameter named as a constant: a changed constant changes the
/// operation with it.
#[test]
fn value_objects_refuses_a_literal_of_a_constant_and_a_parameter_named_as_one() {
    says(
        &refused(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace("other <= THREE - self", "other <= 3 - self"),
        ),
        &[
            "`3` in `up_to_three` is the number of the constant `THREE` of `Attempts`: write `THREE`",
        ],
    );
    says(
        &refused(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace("if self > NONE {", "if self > 0 {"),
        ),
        &["`0` in `one_fewer` is the number of the constant `NONE` of `Attempts`: write `NONE`"],
    );
    says(
        &refused(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace(
                "fn up_to_three(self, other: Attempts) -> bool { other <=",
                "fn up_to_three(self, THREE: Attempts) -> bool { THREE <=",
            ),
        ),
        &["the parameter `THREE` of `up_to_three` is named as the constant `THREE` of `Attempts`"],
    );
}

/// Two values of one number compare as the numbers they hold: a formula for each of `<`, `<=`,
/// `>` and `>=`, which Verus reads `a < b` as in a formula, and `PartialOrd`, which Rust reads it
/// as in code, whose order `vstd` is told is those formulas', where Verus builds the crate alone.
#[test]
fn value_objects_compares_two_values_of_a_number_as_the_numbers_they_hold() {
    let out = becomes(crate::expand_value_objects, "/// An order.\nOrderId(u64);");
    holds(
        &out,
        &[
            "pub struct OrderId(pub u64);",
            "impl ::trustbelt_domain::table::Key for OrderId",
            "pub open spec fn spec_lt(self, other: OrderId) -> bool { self.0 < other.0 }",
            "pub open spec fn spec_le(self, other: OrderId) -> bool { self.0 <= other.0 }",
            "pub open spec fn spec_gt(self, other: OrderId) -> bool { self.0 > other.0 }",
            "pub open spec fn spec_ge(self, other: OrderId) -> bool { self.0 >= other.0 }",
            "#[cfg(verus_only)] impl ::vstd::std_specs::cmp::PartialOrdSpecImpl for OrderId { open spec fn obeys_partial_cmp_spec() -> bool { true }",
            "impl ::core::cmp::PartialOrd for OrderId { fn partial_cmp(&self, other: &OrderId) -> ::core::option::Option<::core::cmp::Ordering>",
        ],
    );
}

#[test]
fn value_objects_refuses_an_empty_choice_and_an_operation_without_self() {
    says(
        &refused(crate::expand_value_objects, "Payment {}"),
        &["at least one variant"],
    );
    says(
        &refused(
            crate::expand_value_objects,
            "Attempts(u8) { fn f(other: Attempts) -> bool { true } }",
        ),
        &["takes `self` first"],
    );
    says(
        &refused(crate::expand_value_objects, "Attempts(u8) { let x = 1; }"),
        &["`const NAME = 3;`"],
    );
}

const AGGREGATE: &str = r#"
    /// An order.
    Order {
        /// Open.
        Open { attempts: Attempts } invariant attempts.at_least_one() refuses { attempts: Attempts::NONE },
        /// Paid.
        Paid,
        /// Closed.
        Closed,
    }
    handles: RecordPayment,
    initial: Open { attempts: Attempts::THREE },
    terminal: Paid | Closed,
    steps left {
        Open(order) => order.attempts.count() + 1,
    }
    may become {
        Open(before) => itself(after): after.attempts.at_most(before.attempts),
        Open => Paid | Closed,
    }
"#;

#[test]
fn aggregate_writes_the_container_its_events_and_its_obligations() {
    let out = becomes(crate::expand_aggregate, AGGREGATE);
    holds(
        &out,
        &[
            "pub struct OpenOrder { pub attempts: Attempts }",
            "pub enum Order { Open(OpenOrder), Paid, Closed }",
            "pub enum OrderEvent { #[doc = \" An event of `RecordPayment`.\"] RecordPayment(RecordPaymentEvent) }",
            "impl ::trustbelt_domain::aggregate::Aggregate for Order",
            "Order::Open(OpenOrder { attempts }) => attempts.spec_at_least_one()",
            "Order::Open(before) => match *after_aggregate { Order::Open(after) => after.attempts.spec_at_most(before.attempts), Order::Paid { .. } => true, Order::Closed { .. } => true, }",
            "Order::Paid => *after_aggregate == *self",
            "OrderEvent::RecordPayment(event) => event.applied(self)",
            "pub enum OrderInvariant { Open }",
            "type Invariant = OrderInvariant;",
            "open spec fn of_state(&self, invariant: OrderInvariant) -> bool { match invariant { OrderInvariant::Open => (*self is Open), } }",
            "open spec fn keeps(&self, invariant: OrderInvariant) -> bool { match invariant { OrderInvariant::Open => match *self { Order::Open(OpenOrder { attempts }) => attempts.spec_at_least_one(), Order::Paid => true, Order::Closed => true, }, } }",
            "open spec fn refused_example(invariant: OrderInvariant) -> Option<Self> { match invariant { OrderInvariant::Open => Some(Order::Open(OpenOrder { attempts: Attempts::NONE })), } }",
            "proof fn consistent_is_every_invariant_kept(self) { if forall|invariant: OrderInvariant| #[trigger] <Order as ::trustbelt_domain::aggregate::Aggregate>::keeps(&self, invariant) { assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::keeps(&self, OrderInvariant::Open)); } }",
            "proof fn refused_example_is_refused(invariant: OrderInvariant) { match invariant { OrderInvariant::Open => { assert(!<Order as ::trustbelt_domain::aggregate::Aggregate>::keeps(&<Order as ::trustbelt_domain::aggregate::Aggregate>::refused_example(invariant)->Some_0, invariant,)); } } }",
            "Order::Open(order) => order.attempts.spec_count() + 1",
            "Order::Paid => true",
            "impl ::trustbelt_domain::process::Step for RecordPayment",
        ],
    );
}

/// A name written raw (`r#Order`) is the name it stands for: what the block writes of it is
/// named so (`OrderEvent`), and the block expands where it once panicked.
#[test]
fn aggregate_of_a_raw_name_writes_the_names_it_stands_for() {
    let out = becomes(
        crate::expand_aggregate,
        &AGGREGATE.replace("    Order {", "    r#Order {"),
    );
    holds(
        &out,
        &[
            "pub enum r#Order { Open(OpenOrder), Paid, Closed }",
            "pub enum OrderEvent {",
        ],
    );
}

/// An aggregate none of whose states states an invariant names the frame's `NoInvariant`, keeps
/// every value and refuses none.
#[test]
fn aggregate_without_an_invariant_refuses_no_value() {
    let out = becomes(
        crate::expand_aggregate,
        &AGGREGATE.replace(
            " invariant attempts.at_least_one() refuses { attempts: Attempts::NONE }",
            "",
        ),
    );
    holds(
        &out,
        &[
            "type Invariant = ::trustbelt_domain::aggregate::NoInvariant;",
            "open spec fn of_state(&self, invariant: ::trustbelt_domain::aggregate::NoInvariant) -> bool { false }",
            "open spec fn keeps(&self, invariant: ::trustbelt_domain::aggregate::NoInvariant) -> bool { true }",
            "open spec fn refused_example(invariant: ::trustbelt_domain::aggregate::NoInvariant) -> Option<Self> { None }",
        ],
    );
    assert!(!out.contains("OrderInvariant"), "{out}");
}

/// A state with an invariant gives the value it refuses, and only such a state gives one; a field
/// for the value of the whole aggregate, and the word `broken` in a state, are refused with the
/// form that replaced them.
#[test]
fn aggregate_refuses_an_invariant_without_a_value_it_refuses_and_a_value_without_an_invariant() {
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(" refuses { attempts: Attempts::NONE }", ""),
        ),
        &[
            "the state `Open` states an invariant and gives no value it refuses",
            "Quoted { member: MemberId, price: Money, due: Day } invariant price <= Money::LIMIT refuses { member: MemberId(1), price: Money(2000000), due: Day(1) },",
            "an invariant that refuses nothing of its state does not verify",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("        Paid,\n", "        Paid refuses,\n"),
        ),
        &[
            "`refuses` gives a value that the invariant of its state refuses, and `Paid` states no invariant",
            "delete `refuses ..`",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("refuses { attempts: Attempts::NONE }", "refuses"),
        ),
        &["write the fields of the value of `Open` the invariant refuses after `refuses`"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("refuses { attempts", "broken { attempts"),
        ),
        &["the value of `Open` its invariant refuses is written after the word `refuses`"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &format!("{AGGREGATE}    refuses: Open {{ attempts: Attempts::NONE }},\n"),
        ),
        &[
            "`aggregate!` has no field for the value an invariant refuses",
            "beside the invariant of its state",
            "a state without an invariant writes none",
        ],
    );
}

#[test]
fn aggregate_refuses_a_field_left_out_and_names_it_with_an_example() {
    let message = refused(
        crate::expand_aggregate,
        &AGGREGATE.replace("may become {", "keeps {"),
    );
    says(
        &message,
        &["has no `may become` here", "what no event changes"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("    handles: RecordPayment,\n", ""),
        ),
        &[
            "has no `handles` here",
            "handles: PlaceOrder, RecordPayment,",
        ],
    );
}

/// The head holds the name and the states; `handles` in the head, as it was written before, is
/// refused with the form that replaced it.
/// One way to end an entry: a `,`, the last of a list too, or the `;` of a command's head, a row
/// of `examples` and a command of `commands`; nothing after an entry that ends in braces. An entry
/// without its mark, or with the other one, is refused with the entry written with its mark.
#[test]
fn every_entry_ends_with_its_one_mark() {
    let cases: [(Expand, String, &str); 7] = [
        (
            crate::expand_aggregate,
            AGGREGATE.replace(
                "initial: Open { attempts: Attempts::THREE },",
                "initial: Open { attempts: Attempts::THREE }",
            ),
            "a `,` ends each entry, the last too: write `initial: Open { attempts: Attempts::THREE },`",
        ),
        (
            crate::expand_aggregate,
            AGGREGATE.replace("order.attempts.count() + 1,", "order.attempts.count() + 1"),
            "a `,` ends each entry, the last too: write `Open(order) => order.attempts.count() + 1,`",
        ),
        (
            crate::expand_aggregate,
            AGGREGATE.replace("handles: RecordPayment,", "handles: RecordPayment;"),
            "a `,` ends this entry, not a `;`: write `handles: RecordPayment,`",
        ),
        (
            crate::expand_command,
            COMMAND.replace("changes Order;", "changes Order,"),
            "a `;` ends this entry, not a `,`: write `RecordPayment { payment: Payment } changes Order;`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace("parcels: Parcel by OrderId,", "parcels: Parcel by OrderId"),
            "a `,` ends each entry, the last too: write `parcels: Parcel by OrderId,`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "        }\n        Parcel(id) {",
                "        },\n        Parcel(id) {",
            ),
            "an entry that ends in braces ends there, as `events { .. }` does: delete this mark",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "Ship(OrderId), answered by nothing;",
                "Ship(OrderId), answered by nothing,",
            ),
            "a `;` ends this entry, not a `,`: write `Ship(OrderId), answered by nothing;`",
        ),
    ];
    for (expand, text, message) in cases {
        says(&refused(expand, &text), &[message]);
    }
}

#[test]
fn aggregate_refuses_its_commands_in_its_head() {
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE
                .replace("    Order {", "    Order, handles RecordPayment {")
                .replace("    handles: RecordPayment,\n", ""),
        ),
        &[
            "the head of an aggregate holds its name and its states, `Order { .. }`, and `handles` is a field after them",
            "handles: Open, Settle,",
        ],
    );
}

/// The block writes the row of a terminal state: 0 steps left, and it may become only itself,
/// with every field kept. A row of the author's that names one is refused, and so is `steps
/// left` of an aggregate that is no process.
#[test]
fn aggregate_writes_the_rows_of_a_terminal_state_and_refuses_one_written() {
    let out = becomes(crate::expand_aggregate, AGGREGATE);
    holds(
        &out,
        &[
            "Order::Paid => *after_aggregate == *self",
            "Order::Closed => *after_aggregate == *self",
            "open spec fn rank(&self) -> nat { match *self { Order::Open(order) => order.attempts.spec_count() + 1, Order::Paid => 0, Order::Closed => 0, } }",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(
                "        Open(order) => order.attempts.count() + 1,\n",
                "        Open(order) => order.attempts.count() + 1,\n        Paid => 0,\n",
            ),
        ),
        &[
            "`Paid` is `terminal`, where no step is left, and the block writes 0 for it: delete `Paid` from `steps left`",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(
                "        Open => Paid | Closed,\n",
                "        Open => Paid | Closed,\n        Paid | Closed => itself,\n",
            ),
        ),
        &[
            "`Paid` is `terminal`, so it may become only itself, with every field kept, and the block writes that row: delete `Paid` from this row",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("terminal: Paid | Closed", "terminal: none"),
        ),
        &[
            "`Order` has `terminal: none`: it is no process, which never ends, and has no `steps left`; delete it",
        ],
    );
}

/// Staying is `itself`, in a row of one state as of several; a state of the left named on the
/// right is refused with the form that says it.
#[test]
fn aggregate_refuses_a_state_on_the_right_of_its_own_row() {
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(
                "Open(before) => itself(after):",
                "Open(before) => Open(after):",
            ),
        ),
        &[
            "`Open` stands on the left of this row, and staying as it is is written `itself` on the right: write `itself(after)`, as in `Open => itself(after)`",
        ],
    );
    let out = becomes(crate::expand_aggregate, AGGREGATE);
    holds(
        &out,
        &["Order::Open(before) => match *after_aggregate { Order::Open(after) =>"],
    );
}

#[test]
fn aggregate_refuses_a_state_left_out_of_rank_or_transitions_and_an_unknown_state() {
    says(
        &refused(
            crate::expand_aggregate,
            &without(AGGREGATE, "Open(order) => order.attempts.count() + 1"),
        ),
        &[
            "`steps left` of `Order` says nothing of the state `Open`: every state that is not terminal is named",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &without(
                without(AGGREGATE, "Open => Paid").as_str(),
                "Open(before) => itself",
            ),
        ),
        &["`may become` of `Order` says nothing of the state `Open`"],
    );
    // The states of `terminal` joined by `,`, which ends the field.
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("terminal: Paid | Closed,", "terminal: Paid, Closed,"),
        ),
        &[
            "`aggregate!` for `Order`, in `terminal`: the states of `terminal` are joined by `|`, \
           not `,`, which ends the field; write `terminal: Paid | Closed,`",
        ],
    );
    // The fields of a week before, `rank` and `transitions`, and a name of a field misspelt after
    // `terminal`: refused by their new names, not read as one more terminal state.
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("steps left {", "rank {"),
        ),
        &["`rank` is now written `steps left`, with the same rows, as in"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("may become {", "transitions {"),
        ),
        &["`transitions` is now written `may become`, as in"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("steps left {", "steps_left {"),
        ),
        &["`aggregate!` for `Order` has no `steps left` here"],
    );
    // Two ways without a condition, one after the other, where the first state does not lead to
    // the last: refused before Verus, naming the state to add.
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE
                .replace("terminal: Paid | Closed,", "terminal: Closed,")
                .replace(
                    "        Open(order) => order.attempts.count() + 1,\n",
                    "        Open(order) => order.attempts.count() + 2,\n        Paid => 1,\n",
                )
                .replace(
                    "        Open => Paid | Closed,\n",
                    "        Open => Paid,\n        Paid => itself | Closed,\n",
                ),
        ),
        &[
            "`may become` is not transitive from `Open`: `Open` leads to `Paid`, and `Paid` on to \
           `Closed`, but `Open` does not lead to `Closed`, so the rule could be stepped around in \
           two moves; add `Closed` to a row of `Open`, as in `Open => Paid | Closed,`",
        ],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace("Open(order) => order", "Shipped(order) => order"),
        ),
        &["`Shipped` is not a state of `Order`"],
    );
}

const COMMAND: &str = r#"
    /// The payment provider's answer.
    RecordPayment { payment: Payment } changes Order;
    events {
        /// Paid.
        Paid: Open => Paid,
        /// Failed with attempts left.
        FailedWithAttemptsLeft: Open(order) => Open { attempts: order.attempts.one_fewer() },
        /// Closed on last attempt.
        ClosedOnLastAttempt: Open => Closed,
    }
    errors: none,
    decide {
        Open(order) =>
            if command.payment == Payment::Succeeded { Paid }
            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }
            else { ClosedOnLastAttempt },
        Paid | Closed => nothing,
    }
    examples {
        Paid: given Open { attempts: Attempts::THREE }, when RecordPayment { payment: Payment::Succeeded };
        FailedWithAttemptsLeft: given Open { attempts: Attempts::THREE }, when RecordPayment { payment: Payment::Failed };
        ClosedOnLastAttempt: given Open { attempts: Attempts::ONE }, when RecordPayment { payment: Payment::Failed };
    }
"#;

#[test]
fn command_writes_the_decision_once_as_formula_and_as_code() {
    let out = becomes(crate::expand_command, COMMAND);
    holds(
        &out,
        &[
            "pub enum RecordPaymentEvent { Paid, FailedWithAttemptsLeft, ClosedOnLastAttempt }",
            "type Error = ::trustbelt_domain::decider::NoError;",
            // The formula
            "if let Order::Open(order) = *aggregate { if command.payment == Payment::Succeeded { Ok(Some(RecordPaymentEvent::Paid)) } else { if order.attempts.spec_more_than_one()",
            // and the code: the same text, with the operation's code in place of its formula.
            "if let Order::Open(order) = *aggregate { if command.payment == Payment::Succeeded { Ok(Some(RecordPaymentEvent::Paid)) } else { if order.attempts.more_than_one()",
            // The rows in order, and what a state they leave out gives, nothing: the initial one
            // of a command that changes, which the frame never reads (the rule `known` holds
            // which state that is).
            "if let Order::Paid { .. } | Order::Closed { .. } = *aggregate { Ok(None) } else { Ok(None) }",
            "RecordPaymentEvent::FailedWithAttemptsLeft => if let Order::Open(order) = aggregate { Order::Open(OpenOrder { attempts: order.attempts.spec_one_fewer() }) } else { aggregate }",
            "RecordPaymentArrow::Paid => (before is Open) && (after is Paid)",
            "RecordPaymentArrow::ClosedOnLastAttempt => (Order::Open(OpenOrder { attempts: Attempts::ONE }), RecordPayment { payment: Payment::Failed })",
            "OrderEvent::RecordPayment(event)",
        ],
    );
    // `..order` in an arrow, as a scenario writes `..before`: told that an arrow writes every
    // field, not sent to `..before`, which an arrow refuses too.
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace(
                "Open { attempts: order.attempts.one_fewer() }",
                "Open { attempts: order.attempts.one_fewer(), ..order }",
            ),
        ),
        &[
            "`..order`: a state is written here with every field it holds, `field: value` for each \
           field of `Open`",
        ],
    );
}

#[test]
fn command_refuses_an_event_without_an_example_and_a_leaf_that_is_no_event() {
    says(
        &refused(
            crate::expand_command,
            &without(COMMAND, "ClosedOnLastAttempt: given Open { attempts"),
        ),
        &["the arrow of `ClosedOnLastAttempt` has no example"],
    );
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace("{ FailedWithAttemptsLeft }", "{ Failed }"),
        ),
        &[
            "`Failed` is not an event of `RecordPayment`",
            "`Paid`, `FailedWithAttemptsLeft`, `ClosedOnLastAttempt`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace("{ Paid }", "{ reject Late }"),
        ),
        &["`Late` is not an error of `RecordPayment`; it has `errors: none`"],
    );
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace("else if order.attempts.more_than_one() { FailedWithAttemptsLeft }\n            else { ClosedOnLastAttempt }", ""),
        ),
        &["this `if` has no `else`"],
    );
    says(
        &refused(crate::expand_command, &without(COMMAND, "errors: none")),
        &[
            "`command!` for `RecordPayment` has no `errors` here",
            "errors: none,",
        ],
    );
}

const CONTEXT: &str = r#"
    /// The shop.
    Shop {
        orders: Order by OrderId,
        parcels: Parcel by OrderId,
    }
    actors {
        /// Payment provider.
        PaymentProvider,
        /// Shop.
        Shop,
    }
    commands {
        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
            proved by lemma_paying,
            shown by a_paid_order;
        internal Pack(id) creates parcels;
    }
    requests {
        /// Ask for a payment.
        AskPayment(OrderId), answered by RecordPayment;
        /// Ship.
        Ship(OrderId), answered by nothing;
    }
    waiting {
        Order(id) {
            /// Payment.
            Open => Payment(id: OrderId), asked by AskPayment(id);
        }
    }
    policies {
        Order(id) {
            RecordPayment::Paid => now Pack(id), outside Ship(id);
            RecordPayment::FailedWithAttemptsLeft => outside AskPayment(id);
            RecordPayment::ClosedOnLastAttempt => nothing;
        }
        Parcel(id) {
            Pack::Packed => nothing;
        }
    }
    invariants {
        /// Paid orders are packed.
        paid_orders_are_packed: forall |id: OrderId| parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)
            refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },
    }
"#;

#[test]
fn context_writes_the_commands_the_reaction_the_weights_and_the_invariants() {
    let out = becomes(crate::expand_bounded_context, CONTEXT);
    holds(
        &out,
        &[
            "pub enum External { RecordPayment(OrderId, RecordPayment) }",
            "pub enum Internal { Pack(OrderId, Pack) }",
            "pub enum DomainEvent { Order(OrderId, OrderEvent), Parcel(OrderId, ParcelEvent) }",
            "pub struct Shop { pub orders: Map<OrderId, Order>, pub parcels: Map<OrderId, Parcel> }",
            // An invariant is a formula of the tables it reads, and of the context, which reads
            // them out of it.
            "pub open spec fn paid_orders_are_packed(context: Shop) -> bool { Shop::paid_orders_are_packed(context.orders, context.parcels) }",
            "pub open spec fn paid_orders_are_packed(orders: Map<OrderId, Order>, parcels: Map<OrderId, Parcel>) -> bool { forall |id: OrderId| (parcels.contains_key(id)) <==> ((orders.contains_key(id)) && (orders[id]) is Paid) }",
            // The policies of each aggregate are a formula of their own, which a lemma of
            // `group_context` gives where the event is of that aggregate.
            "DomainEvent::Order(id, event) => Shop::reaction_of_order(id, event), DomainEvent::Parcel(_key, event) => Shop::reaction_of_parcel(_key, event),",
            "OrderEvent::RecordPayment(RecordPaymentEvent::Paid { .. }) => seq![trustbelt_domain::policy::Then::Now(Internal::Pack(id, Pack)), trustbelt_domain::policy::Then::Outside(Request::Ship(id))]",
            "pub open spec fn reaction_of_parcel(_key: OrderId, event: ParcelEvent) -> Seq<::trustbelt_domain::policy::Then<Internal, External, Request>> { match event { ParcelEvent::Pack(PackEvent::Packed { .. }) => seq![], } }",
            "pub broadcast proof fn lemma_reaction_of_parcel(_key: OrderId, event: ParcelEvent) ensures #[trigger] <Shop as ::trustbelt_domain::context::BoundedContext>::reaction(DomainEvent::Parcel(_key, event)) == Shop::reaction_of_parcel(_key, event), {}",
            "::trustbelt_domain::context::Routed::External(External::RecordPayment(_, _)) => 1",
            "::trustbelt_domain::context::Routed::Internal(Internal::Pack(_, _)) => 0",
            "External::RecordPayment(_, _) => *actor == Actor::PaymentProvider",
            "if let External::RecordPayment(id, command) = routed { lemma_paying(self, id, command);",
            // After the one written by hand, that it says nothing after the step rejects the
            // command, asserted at its name in the row.
            "assert(<Shop as ::trustbelt_domain::context::BoundedContext>::step(self, ::trustbelt_domain::context::Routed::<External, Internal>::External(External::RecordPayment(id, command))) is Ok ==> ::trustbelt_domain::context::carried(self, ::trustbelt_domain::context::Routed::<External, Internal>::External(External::RecordPayment(id, command))) is Ok); }",
            // `steady` joins the invariants of every table, and `sound` adds the context's own.
            "open spec fn steady(&self) -> bool { ::trustbelt_domain::context::each_consistent(self.orders) && ::trustbelt_domain::context::each_consistent(self.parcels) }",
            "open spec fn sound(&self) -> bool { self.steady() && paid_orders_are_packed(*self) }",
            // `awaited` is what the state of the aggregate a command is sent to waits for, in the
            // table `waiting`, and `asked_for` what the aggregate an event happened to waits for.
            "pub enum Awaited { Payment(OrderId) }",
            "open spec fn awaited(&self, routed: &External) -> Option<Awaited> { match *routed { External::RecordPayment(id, _) => if self.orders.contains_key(id) { let found = self.orders[id]; if found is Open { let id = id; Some(Awaited::Payment(id)) } else { None } } else { None },",
            "open spec fn asked_for(&self, happened: DomainEvent) -> Seq<Request> { match happened { DomainEvent::Order(id, _) => if self.orders.contains_key(id) { let found = self.orders[id]; if found is Open { let id = id; seq![Request::AskPayment(id)] } else { Seq::empty() } } else { Seq::empty() }, DomainEvent::Parcel(_, _) => Seq::empty(), } }",
            "fn awaiting(&mut self, routed: &External) -> (waiting: Option<Awaited>) { match *routed { External::RecordPayment(id, _) => match Self::read_order(&mut self.port, &self.orders, id) { Some(found) => { if let Order::Open { .. } = found { let id = id; Some(Awaited::Payment(id)) } else { None } } None => None, },",
            // `answers` is what `requests` says answers each request, a `match` with an arm for
            // each, and `answering` is its code.
            "open spec fn answers(request: Request, routed: External) -> bool { match request { Request::AskPayment(..) => (routed is RecordPayment), Request::Ship(..) => false, } }",
            "fn answering(request: &Request, routed: &External) -> (answers: bool) { match *request { Request::AskPayment(..) => matches!(*routed, External::RecordPayment(..)), Request::Ship(..) => false, } }",
            // The frame's obligation that every event that leaves an order open asks for a
            // payment, but one still open before a step of a command that does not answer it,
            // asserted at the row of each event.
            "reveal_with_fuel(::trustbelt_domain::context::sends, 3);",
            "proof fn waiting_is_asked_for(self, routed: ::trustbelt_domain::context::Routed<External, Internal>, at: int) { hide(<Shop as ::trustbelt_domain::context::BoundedContext>::step); match routed {",
            "=> { self.lemma_asked_in_orders(routed, at); }",
            "if let ::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command)) = routed { self.lemma_record_payment_asks_for_what_waits(id, command, at); }",
            "if happened matches DomainEvent::Order(_, OrderEvent::RecordPayment(RecordPaymentEvent::FailedWithAttemptsLeft { .. })) { assert(::trustbelt_domain::context::sends::<Shop>(<Shop as ::trustbelt_domain::context::BoundedContext>::reaction(happened), asked) || (before.contains(asked) && !(::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command)) matches ::trustbelt_domain::context::Routed::<External, Internal>::External(sent) && <Shop as ::trustbelt_domain::context::BoundedContext>::answers(asked, sent)))); }",
            "let before = <Shop as ::trustbelt_domain::context::BoundedContext>::asked_for(&self, happened); if at < before.len() && before[at] == asked { assert(before.contains(asked)); }",
            // One thing that happened is its event applied to the aggregate it names, and the
            // frame's obligation that each step is its events applied, with the lemma of each
            // command's table.
            "open spec fn applied(self, happened: DomainEvent) -> Self { match happened { DomainEvent::Order(id, event) => self.applied_to_orders(id, event), DomainEvent::Parcel(id, event) => self.applied_to_parcels(id, event), } }",
            "pub open spec fn applied_to_orders(self, id: OrderId, event: OrderEvent) -> Shop { Shop { orders: ::trustbelt_domain::context::applied_in(self.orders, id, event), ..self } }",
            // Each obligation over every command is proved one command at a time, in a lemma of
            // the context for each, with `step` hidden and `group_context` used, so that the
            // lemma reads the arm of its command alone.
            "proof fn step_is_what_happened(self, routed: ::trustbelt_domain::context::Routed<External, Internal>) { hide(<Shop as ::trustbelt_domain::context::BoundedContext>::step); match routed {",
            "::trustbelt_domain::context::Routed::Internal(Internal::Pack(..)) => { self.lemma_happened_in_parcels(routed); } } }",
            "if let ::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command)) = routed { self.lemma_record_payment_is_what_happened(id, command); }",
            "if let ::trustbelt_domain::context::Routed::Internal(Internal::Pack(id, command)) = routed { self.lemma_pack_is_what_happened(id, command); }",
            "proof fn lemma_record_payment_is_what_happened(self, id: OrderId, command: RecordPayment) ensures <Shop as ::trustbelt_domain::context::BoundedContext>::step(self, ::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command))) matches Ok(done) ==> done.0 == match done.1 { Some(happened) => <Shop as ::trustbelt_domain::context::BoundedContext>::applied(self, happened), None => self, }, { hide(<Shop as ::trustbelt_domain::context::BoundedContext>::step); broadcast use group_context; }",
            // `step` carries each command out on its table, the frame's one step on a table: a
            // command `on` it, and one that `creates` in it; and `step_keeps_steady` calls the
            // frame's lemma of each.
            "::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command)) => self.step_record_payment(id, command),",
            "::trustbelt_domain::context::Routed::Internal(Internal::Pack(id, command)) => self.step_pack(id, command),",
            "pub open spec fn step_record_payment(self, id: OrderId, command: RecordPayment) -> Result<(Shop, Option<DomainEvent>), Rejection> { match ::trustbelt_domain::context::handled_in::<OrderId, RecordPayment, DomainEvent>(self.orders, id, command) { Some((orders, happened)) => Ok((Shop { orders, ..self }, happened)), None => Err(match ::trustbelt_domain::context::refused_in::<OrderId, RecordPayment>(self.orders, id, command) { ::trustbelt_domain::table::NotHandled::Unknown => Rejection::NotFound, ::trustbelt_domain::table::NotHandled::Taken => Rejection::AlreadyExists, ::trustbelt_domain::table::NotHandled::Rejected(error) => Rejection::RecordPayment(error), }), } }",
            // The code gives the same reason the formula does, from what the table says.
            "match result { Ok(happened) => Ok(happened), Err(why) => Err(match why { ::trustbelt_domain::table::NotHandled::Unknown => Rejection::NotFound, ::trustbelt_domain::table::NotHandled::Taken => Rejection::AlreadyExists, ::trustbelt_domain::table::NotHandled::Rejected(error) => Rejection::RecordPayment(error), }), }",
            // A rejection says why: the frame's refusals, and the error of each external command.
            "pub enum Rejection { #[doc = r\" No aggregate stands under the key the command names.\"] NotFound, #[doc = r\" An aggregate stands already under the key of a command that creates one.\"] AlreadyExists,",
            "ChainRejected, #[doc = \" `RecordPayment` rejected by its own decision, with its error.\"] RecordPayment(<RecordPayment as ::trustbelt_domain::decider::Decider>::Error) }",
            "pub open spec fn step_pack(self, id: OrderId, command: Pack) -> Result<(Shop, Option<DomainEvent>), Rejection> { match ::trustbelt_domain::context::created_in::<OrderId, Pack, DomainEvent>(self.parcels, id, command) { Some((parcels, happened)) => Ok((Shop { parcels, ..self }, happened)), None => Err(Rejection::ChainRejected), } }",
            "pub broadcast proof fn lemma_step_record_payment(self, id: OrderId, command: RecordPayment) ensures #[trigger] <Shop as ::trustbelt_domain::context::BoundedContext>::step(self, ::trustbelt_domain::context::Routed::External(External::RecordPayment(id, command))) == self.step_record_payment(id, command), {}",
            "pub broadcast group group_context { Shop::lemma_step_record_payment, Shop::lemma_step_pack, Shop::lemma_reaction_of_order, Shop::lemma_reaction_of_parcel, Shop::lemma_applied_to_orders, Shop::lemma_applied_to_parcels }",
            "broadcast use group_context; ::trustbelt_domain::context::lemma_handled_in::<OrderId, RecordPayment, DomainEvent>(self.orders, id, command); }",
            "broadcast use group_context; ::trustbelt_domain::context::lemma_created_in::<OrderId, Pack, DomainEvent>(self.parcels, id, command); }",
            // The aggregate an external command meets is the one its arm of `step` decides on.
            "open spec fn meets(self, id: OrderId) -> Option<Order> { ::trustbelt_domain::context::held_in(self.orders, id) }",
            "ExternalKind::RecordPayment => (a_paid_order::history(), a_paid_order::actor(), a_paid_order::command())",
            "if let ExternalKind::RecordPayment = kind { Shop::lemma_record_payment_example_is_carried(); }",
            "{ a_paid_order::is_reached(); a_paid_order(); }",
            // The context's external commands name it, for a scenario that starts from a context
            // reached.
            "impl ::trustbelt_domain::context::Commands for External { type Context = Shop; }",
            "assert((example).orders.contains_key(OrderId(1)));",
            "assert(!(example).parcels.contains_key(OrderId(1)));",
            // The port: a read and a write for each table, each against what the store shows;
            // the working set over it, which reads what it did not write through it; and the
            // port that holds the shop in memory, the reference store's.
            "pub trait ShopPort { spec fn shows(&self) -> Shop;",
            "fn order(&mut self, key: OrderId) -> (found: Option<Order>) ensures found == ::trustbelt_domain::context::held_in(old(self).shows().orders, key), final(self).shows() == old(self).shows();",
            "fn put_order(&mut self, key: OrderId, order: Order) ensures final(self).shows() == (Shop { orders: old(self).shows().orders.insert(key, order), ..old(self).shows() });",
            "pub struct ShopWorking<R>",
            "None => <R as ShopPort>::order(port, key),",
            "open spec fn view(&self) -> Shop { Shop { orders: ::trustbelt_domain::table::over(self.port.shows().orders, self.orders@), parcels: ::trustbelt_domain::table::over(self.port.shows().parcels, self.parcels@) } }",
            "impl<R: ShopPort> ::trustbelt_domain::work::Over for ShopWorking<R>",
            // Each table's writes are given to the port by a function of its own, which
            // `written` calls, so that no proof reads the loops of every table at once.
            "fn write_order(port: &mut R, written: &::trustbelt_domain::table::Table<OrderId, Order>)",
            "<R as ShopPort>::put_order(port, key, aggregate);",
            "Self::write_order(&mut port, &written_orders); Self::write_parcel(&mut port, &written_parcels);",
            "impl ShopPort for ShopInMemory",
            // A whole context, which a store drives alone, over any port.
            "impl<R: ShopPort> ::trustbelt_domain::work::Whole for ShopWorking<R> {}",
            "impl ::trustbelt_domain::work::Held for ShopWorking<ShopInMemory>",
            // Each invariant is named, kept on its own, and refuses its own context, which every
            // aggregate of it keeps the invariant of its state in.
            "pub enum ShopInvariant { PaidOrdersArePacked }",
            "type Invariant = ShopInvariant;",
            "open spec fn keeps(&self, invariant: ShopInvariant) -> bool { match invariant { ShopInvariant::PaidOrdersArePacked => paid_orders_are_packed(*self), } }",
            "open spec fn unsound_example(invariant: ShopInvariant) -> Option<Self> { match invariant { ShopInvariant::PaidOrdersArePacked => Some(Shop { orders: map![OrderId(1) => Order::Paid], parcels: map![] }), } }",
            "proof fn sound_is_every_invariant_kept(self) { if <Shop as ::trustbelt_domain::context::BoundedContext>::steady(&self) && forall|invariant: ShopInvariant| #[trigger] <Shop as ::trustbelt_domain::context::Sound>::keeps(&self, invariant) { assert(<Shop as ::trustbelt_domain::context::Sound>::keeps(&self, ShopInvariant::PaidOrdersArePacked)); } }",
            "ShopInvariant::PaidOrdersArePacked => { let example = <Shop as ::trustbelt_domain::context::Sound>::unsound_example(invariant)->Some_0;",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Order::Paid)); assert(!paid_orders_are_packed(example)); }",
        ],
    );
}

/// A context with `invariants: none` names the frame's `NoInvariant` and refuses no context.
#[test]
fn context_without_an_invariant_refuses_no_context() {
    let start = CONTEXT
        .find("    invariants {")
        .expect("the sample has invariants");
    let text = format!("{}    invariants: none,\n", &CONTEXT[..start]);
    let out = becomes(crate::expand_bounded_context, &text);
    holds(
        &out,
        &[
            "type Invariant = ::trustbelt_domain::aggregate::NoInvariant;",
            "open spec fn keeps(&self, invariant: ::trustbelt_domain::aggregate::NoInvariant) -> bool { true }",
            "open spec fn unsound_example(invariant: ::trustbelt_domain::aggregate::NoInvariant) -> Option<Self> { None }",
            "open spec fn sound(&self) -> bool { self.steady() }",
        ],
    );
    assert!(!out.contains("ShopInvariant"), "{out}");
}

#[test]
fn context_refuses_more_commands_than_verify_and_says_to_split_it() {
    let row = "        internal Pack(id) creates parcels;\n";
    // The sample's two commands, and `more` besides.
    let with = |more: usize| {
        let rows: String = (1..=more)
            .map(|n| format!("        internal Pack{n}(id) creates parcels;\n"))
            .collect();
        CONTEXT.replacen(row, &format!("{row}{rows}"), 1)
    };
    let most = crate::bounded_context::MOST_COMMANDS;
    let accepted = crate::expand_bounded_context(tokens(&with(most - 2)))
        .expect("the largest context is written")
        .to_string();
    assert!(!accepted.contains("compile_error"), "{accepted}");
    // One more is written all the same, with its refusal beside it, so that the crate's other
    // blocks find every name of the context and the compiler says the refusal alone.
    let refused = crate::expand_bounded_context(tokens(&with(most - 1)))
        .expect("a context too large is written, with its refusal")
        .to_string();
    assert!(refused.contains("compile_error"), "{refused}");
    assert!(refused.contains("pub enum External"), "{refused}");
    says(
        &refused,
        &[
            "`Shop` holds 151 commands, and a bounded context holds at most 150",
            "a context of 150 commands needs some 5.4 GB and 9 minutes with one thread, or 8.9 GB and 4 min 37 s with four, and one of 200 some 8.7 GB and 17 minutes with one",
            "Split it in two bounded contexts",
            "a crate of `value_objects!` both depend on",
            "tie them and join them into one bounded context, each still proved alone",
        ],
    );
}

/// The context with the actors and the permit of `RecordPayment` replaced.
fn permitting(actors: &str, sent_by: &str) -> String {
    let start = CONTEXT.find("    actors {").expect("the sample has actors");
    let end = CONTEXT
        .find("    commands {")
        .expect("the sample has commands");
    format!(
        "{}    actors {{ {actors} }}\n{}",
        &CONTEXT[..start],
        &CONTEXT[end..]
    )
    .replace("sent by PaymentProvider,", &format!("sent by {sent_by},"))
}

/// An actor carries who it is, and `sent by` names the one the command names: as a formula and
/// as code, each operation of a value naming its formula in the first; `anyone` is every actor.
#[test]
fn context_writes_the_permit_from_who_an_actor_is() {
    let actors =
        "/// Buyer.\n Buyer(BuyerId), /// Payment provider.\n PaymentProvider, /// Shop.\n Shop,";
    let out = becomes(
        crate::expand_bounded_context,
        &permitting(actors, "Buyer(command.buyer.of(id)) | PaymentProvider"),
    );
    holds(
        &out,
        &[
            "pub enum Actor { Buyer(BuyerId), PaymentProvider, Shop }",
            "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::RecordPayment(id, command) => *actor == Actor::Buyer(command.buyer.spec_of(id)) || *actor == Actor::PaymentProvider, } }",
            "fn permits(actor: &Actor, routed: &External) -> (permitted: bool) { match *routed { External::RecordPayment(id, command) => *actor == Actor::Buyer(command.buyer.of(id)) || *actor == Actor::PaymentProvider, } }",
        ],
    );
    let anyone = becomes(crate::expand_bounded_context, &permitting(actors, "anyone"));
    holds(
        &anyone,
        &[
            "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::RecordPayment(_, _) => true, } }",
            "fn permits(actor: &Actor, routed: &External) -> (permitted: bool) { match *routed { External::RecordPayment(_, _) => true, } }",
        ],
    );
}

/// A context of one actor names it, and the permit stays that actor's alone when a second actor
/// is declared; `anyone` there is every actor, those declared later included.
#[test]
fn a_context_of_one_actor_names_it_and_anyone_stays_every_actor() {
    let one = "/// Payment provider.\n PaymentProvider,";
    let two = "/// Payment provider.\n PaymentProvider, /// Shop.\n Shop,";
    let named = becomes(
        crate::expand_bounded_context,
        &permitting(one, "PaymentProvider"),
    );
    holds(
        &named,
        &[
            "pub enum Actor { PaymentProvider }",
            "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::RecordPayment(_, _) => *actor == Actor::PaymentProvider, } }",
        ],
    );
    let widened = becomes(
        crate::expand_bounded_context,
        &permitting(two, "PaymentProvider"),
    );
    holds(
        &widened,
        &[
            "pub enum Actor { PaymentProvider, Shop }",
            "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::RecordPayment(_, _) => *actor == Actor::PaymentProvider, } }",
        ],
    );
    for actors in [one, two] {
        let anyone = becomes(crate::expand_bounded_context, &permitting(actors, "anyone"));
        holds(
            &anyone,
            &[
                "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::RecordPayment(_, _) => true, } }",
            ],
        );
    }
}

/// A permit that does not fit the actors, and an actor that is not one, are refused with what to
/// write.
#[test]
fn context_refuses_a_permit_of_every_actor_by_name_and_one_that_does_not_fit_the_actors() {
    let actors = "/// Buyer.\n Buyer(BuyerId), /// Payment provider.\n PaymentProvider,";
    for (actors, sent_by, parts) in [
        (
            "/// Payment provider.\n PaymentProvider, /// Shop.\n Shop,",
            "PaymentProvider | Shop",
            &[
                "`sent by` of `RecordPayment` names every actor of `Shop`, so every actor may send it",
                "write `sent by anyone`",
                "lets in an actor declared later too",
                "or leave out an actor who may not send it, `sent by PaymentProvider`",
            ][..],
        ),
        (
            "/// Payment provider.\n PaymentProvider, /// Shop.\n Shop, /// Clerk.\n Clerk,",
            "Shop | Clerk | PaymentProvider",
            &[
                "names every actor of `Shop`",
                "`sent by anyone`",
                "`sent by Shop`",
            ][..],
        ),
        (
            actors,
            "Clerk",
            &[
                "`Clerk` is not an actor of `Shop`",
                "name one of `Buyer`, `PaymentProvider`",
                "declare it in `actors` with a doc comment",
            ][..],
        ),
        (
            actors,
            "Buyer",
            &[
                "`Buyer` carries who it is (`Buyer(BuyerId)` in `actors`)",
                "write `sent by Buyer(command.by)`",
            ][..],
        ),
        (
            actors,
            "PaymentProvider(command.provider)",
            &[
                "`PaymentProvider` carries nothing",
                "write `sent by PaymentProvider`",
                "`PaymentProvider(ProviderId)`",
            ][..],
        ),
        (
            actors,
            "Buyer(orders.at(id).buyer)",
            &[
                "the permit of `RecordPayment` reads the command and its key, not the table `orders`",
                "an error of the decider",
            ][..],
        ),
        (
            actors,
            "anyone | Buyer(command.buyer)",
            &["`anyone` is every actor of the context, so it stands alone"][..],
        ),
        (
            actors,
            "Buyer(command.buyer) | anyone",
            &["`anyone` is every actor of the context, so it stands alone"][..],
        ),
        (
            actors,
            "Buyer(command.buyer, id)",
            &["an actor carries one value", "`Buyer(command.by)`"][..],
        ),
        (
            "/// Every actor.\n anyone,",
            "anyone",
            &[
                "`anyone` is the word for every actor of the context",
                "Buyer(BuyerId),",
            ][..],
        ),
        (
            actors,
            "r#anyone",
            &[
                "`r#anyone` spells the word `anyone`",
                "write `sent by anyone` for `RecordPayment`",
            ][..],
        ),
        (
            "/// Every actor.\n r#anyone,",
            "anyone",
            &["`anyone` is the word for every actor of the context"][..],
        ),
        (
            "/// Buyer.\n Buyer(r#u64),",
            "Buyer(command.buyer)",
            &["`Buyer` carries a bare `r#u64`", "`BuyerId(u64);`"][..],
        ),
        (
            "/// Buyer.\n Buyer(u64),",
            "Buyer(command.buyer)",
            &[
                "`Buyer` carries a bare `u64`",
                "declare a number in `value_objects!`, `BuyerId(u64);`; and write `Buyer(BuyerId)`",
            ][..],
        ),
        (
            "/// Buyer.\n Buyer(BuyerId, ShopId),",
            "Buyer(command.buyer)",
            &[
                "an actor carries one value of `value_objects!`",
                "`Buyer(BuyerId)`",
            ][..],
        ),
    ] {
        says(
            &refused(crate::expand_bounded_context, &permitting(actors, sent_by)),
            parts,
        );
    }
}

/// Each invariant gives the context it refuses after `refuses`, its tables in braces with no name
/// before them and no `;` before the word; the field `broken` of the whole context, and the old
/// fields `proofs` and `examples`, are refused with the form that replaced them; a trigger is
/// written at the binder.
#[test]
fn context_refuses_an_invariant_without_a_context_it_refuses() {
    let refuses = "\n            refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },";
    assert!(CONTEXT.contains(refuses), "the sample holds `{refuses}`");
    // The form each message shows.
    let shown = "refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },";
    says(
        &refused(crate::expand_bounded_context, &CONTEXT.replace(refuses, "")),
        &[
            "the invariant `paid_orders_are_packed` gives no context it refuses",
            shown,
            "an invariant that refuses nothing does not verify",
        ],
    );
    let written = "refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },";
    for (with, said) in [
        (
            "; refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
            "`paid_orders_are_packed` ends with `refuses { .. }` after its formula, with no `;` between them",
        ),
        (
            "; broken Shop { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
            "with no `;` between them",
        ),
        (
            "broken Shop { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
            "the context `paid_orders_are_packed` refuses is written after `refuses`, with no name before its braces",
        ),
        (
            "refuses Shop { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
            "write no name before the braces of the context `paid_orders_are_packed` refuses, as a state's `refuses` has none: `refuses { .. }`, not `refuses Shop { .. }`",
        ),
        (
            "refuses: { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
            "write the tables of the context refused in braces after `refuses`",
        ),
        (
            "refuses initial,",
            "write the tables of the context refused in braces after `refuses`",
        ),
        (
            "refuses { orders: {}, parcels: {} }, refuses { orders: {}, parcels: {} },",
            "the invariant `paid_orders_are_packed` gives one context it refuses, and this is a second `refuses`",
        ),
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(written, with),
            ),
            &[said, shown],
        );
    }
    says(
        &refused(
            crate::expand_bounded_context,
            &format!(
                "{CONTEXT}    broken: Shop {{ orders: {{ OrderId(1) => Order::Paid }}, parcels: {{}} }},\n"
            ),
        ),
        &[
            "`bounded_context!` has no field `broken`",
            "each invariant gives the context it refuses after its formula",
            "a context with `invariants: none` writes none",
        ],
    );
    for field in [
        "proofs { RecordPayment by lemma_paying, }",
        "examples: none,",
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &format!("{CONTEXT}    {field}\n"),
            ),
            &[
                "`bounded_context!` has no field `proofs` or `examples`",
                "after `proved by`",
                "after `shown by`",
                "shown by an_order_is_placed_and_its_payment_asked_for;",
            ],
        );
    }
    // A trigger is written at the binder, the one form.
    let formula = "forall |id: OrderId| parcels.has(id) <==>";
    assert!(CONTEXT.contains(formula), "the sample holds `{formula}`");
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                formula,
                "forall |id: OrderId| #[trigger] parcels.has(id) <==>",
            ),
        ),
        &[
            "a trigger of an invariant is written at its binder, the one form: `forall |id: OrderId| #![trigger parcels.has(id)] ..`",
        ],
    );
    let out = becomes(
        crate::expand_bounded_context,
        &CONTEXT.replace(
            formula,
            "forall |id: OrderId| #![trigger parcels.has(id)] parcels.has(id) <==>",
        ),
    );
    holds(&out, &["#![trigger (parcels.contains_key(id))]"]);
}

/// In a `match` of an invariant over what a table holds, a state is written as in a fact, bare,
/// and the block writes its aggregate's path; a state written with the path is refused with the
/// bare form.
#[test]
fn an_invariant_writes_a_state_bare_in_a_match_over_what_a_table_holds() {
    let formula = "parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)";
    assert!(CONTEXT.contains(formula), "the sample holds `{formula}`");
    let matched = "parcels.has(id) <==> (orders.has(id) && match orders.at(id) { Paid => true, Open(open) => open.attempts.none_left(), Closed => false })";
    let out = becomes(
        crate::expand_bounded_context,
        &CONTEXT.replace(formula, matched),
    );
    holds(
        &out,
        &[
            "Order::Paid { .. } => { true }",
            "Order::Open(open) => { open.attempts.spec_none_left() }",
            "Order::Closed { .. } => { false }",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(formula, &matched.replace("Open(open)", "Order::Open(open)")),
        ),
        &[
            "in a `match` over a state of `Order` in an invariant, a state is written as in a fact, bare, with a name where what it holds is read: `Open(open) => ..`; the block writes `Order::`",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                formula,
                &matched.replace(
                    "Open(open) => open.attempts.none_left()",
                    "Open(open) => true",
                ),
            ),
        ),
        &["`open`"],
    );
}

#[test]
fn context_refuses_a_cycle_a_missing_scenario_and_a_field_left_out() {
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace("Pack::Packed => nothing;", "Pack::Packed => now Pack(id);"),
        ),
        &[
            "the reactions form a cycle: RecordPayment -> Pack -> Pack; a command carried out at once may not lead back to itself, so put one of them off (`later .. because ..`)",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(",\n            shown by a_paid_order;", ";"),
        ),
        &[
            "the external command `RecordPayment` names the scenario in which a permitted actor sends it and its whole chain is carried out, last in its row: `, shown by a_scenario`",
        ],
    );
    let waiting = "    waiting {\n        Order(id) {\n            /// Payment.\n            Open => Payment(id: OrderId), asked by AskPayment(id);\n        }\n    }\n";
    assert!(CONTEXT.contains(waiting), "the sample holds its `waiting`");
    says(
        &refused(crate::expand_bounded_context, &CONTEXT.replace(waiting, "")),
        &[
            "`bounded_context!` for `Shop` has no `waiting` here",
            "waiting { Order(id) { Open => Payment(id: OrderId), asked by AskPayment(id); } }",
        ],
    );
}

const SCENARIO: &str = r#"
    /// The payment succeeds.
    a_paid_order {
        given:    supposing Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } }, rest: empty },
        when:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },
        events:   [Order(OrderId(7)): RecordPayment::Paid, Parcel(OrderId(7)): Pack::Packed],
        outside:  [Ship(OrderId(7))],
        reply:    Done,
    }
"#;

#[test]
fn scenario_writes_the_lemma_with_its_walk_and_its_extensional_equalities() {
    let out = becomes(crate::expand_scenario, SCENARIO);
    holds(
        &out,
        &[
            "pub open spec fn given() -> Shop { Shop { orders: map![OrderId(7) => Order::Open(OpenOrder { attempts: Attempts::THREE })], ..<Shop as ::trustbelt_domain::context::BoundedContext>::initial() } }",
            "a_paid_order::actor().may_send(a_paid_order::command())",
            "done.happened == seq![DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid)), DomainEvent::Parcel(OrderId(7), ParcelEvent::Pack(PackEvent::Packed))]",
            "done.outbox == seq![Request::Ship(OrderId(7))]",
            // Each part walks the chain with the frame's lemmas of that part alone.
            "::trustbelt_domain::context::lemma_one_command_follows_context::<Shop>(context_0, command_0,",
            "::trustbelt_domain::context::lemma_one_command_follows_outbox::<Shop>(context_0, command_0,",
            "assert(done.context.orders =~= a_paid_order::then().orders);",
        ],
    );
    let unauthorized = becomes(
        crate::expand_scenario,
        "#[doc = \"The shop may not record a payment.\"] turned_away { when: Shop sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded }, unauthorized, }",
    );
    holds(
        &unauthorized,
        &["ensures !turned_away::actor().may_send(turned_away::command()),"],
    );
    // An actor that carries who it is is written with its value, as data of a formula.
    let another = becomes(
        crate::expand_scenario,
        "#[doc = \"Another buyer may not place this order.\"] another_buyer { when: Buyer(BuyerId(2).next()) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1) }, unauthorized, }",
    );
    holds(
        &another,
        &[
            "pub open spec fn actor() -> Actor { Actor::Buyer(BuyerId(2).spec_next()) }",
            "ensures !another_buyer::actor().may_send(another_buyer::command()),",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            "#[doc = \"Two values.\"] two { when: Buyer(BuyerId(1), BuyerId(2)) sends PlaceOrder(OrderId(7)) { buyer: BuyerId(1) }, unauthorized, }",
        ),
        &["an actor carries one value: `Buyer(BuyerId(1)) sends ..`"],
    );
    // An actor turned away is turned away in no context: one way to write it.
    says(
        &refused(
            crate::expand_scenario,
            "#[doc = \"From a context.\"] given_too { given: initial, when: Shop sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded }, unauthorized, }",
        ),
        &[
            "`scenario!` for `given_too` ends `unauthorized`, and writes a `given`: whether an actor \
           may send a command is decided by `sent by` on the actor and the command alone, in no \
           context, so a scenario that turns an actor away writes none; delete `given: ..,`, and \
           start with `when:`",
        ],
    );
}

#[test]
fn scenario_refuses_a_missing_given_a_state_without_its_aggregate_and_an_unknown_reply() {
    says(
        &refused(crate::expand_scenario, &without(SCENARIO, "given:")),
        &["`scenario!` for `a_paid_order` has no `given` here"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace("Order::Paid }", "Paid }"),
        ),
        &["write the aggregate in front of the state here, as in `Order::Paid`"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace("Done", "Finished"),
        ),
        &["`Done` or `Waiting(..)`"],
    );
}

/// A scenario that starts from the initial context: its history is empty, its context is the
/// initial one of the context its commands name, and it is proved reached.
const PLACING: &str = r#"
    /// A buyer places an order.
    an_order_is_placed {
        given:    initial,
        when:     Buyer sends PlaceOrder(OrderId(7)),
        then:     Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } } },
        events:   [Order(OrderId(7)): PlaceOrder::Placed],
        outside:  [AskPayment(OrderId(7))],
        reply:    Waiting(Payment(OrderId(7))),
    }
"#;

/// A scenario that starts where another ends.
const AFTER_PLACING: &str = r#"
    /// The payment succeeds.
    a_paid_order {
        given:    after an_order_is_placed,
        when:     PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },
        events:   [Order(OrderId(7)): RecordPayment::Paid, Parcel(OrderId(7)): Pack::Packed],
        outside:  [Ship(OrderId(7))],
        reply:    Done,
    }
"#;

#[test]
fn scenario_starts_from_the_initial_context_or_where_another_ends_and_is_proved_reached() {
    let context = "<External as ::trustbelt_domain::context::Commands>::Context";
    let initial = becomes(crate::expand_scenario, PLACING);
    holds(
        &initial,
        &[
            "pub open spec fn history() -> ::vstd::prelude::Seq<External> { ::vstd::prelude::Seq::<External>::empty() }",
            &format!(
                "pub proof fn is_reached() ensures ::trustbelt_domain::context::reached::<{context}>(an_order_is_placed::history()) == Some(an_order_is_placed::given()), {{ }}"
            ),
            &format!(
                "pub open spec fn given() -> {context} {{ <{context} as ::trustbelt_domain::context::BoundedContext>::initial() }}"
            ),
            // Where another starts: what Verus is told to read the context this one ends in.
            "pub open spec fn then_reads(context: Shop) -> bool { (context).orders.contains_key(OrderId(7)) }",
            "pub proof fn then_is_read() ensures an_order_is_placed::then_reads(an_order_is_placed::then()), { }",
        ],
    );
    // A context reached is not written out: nothing is asserted of its aggregates or its keys.
    assert!(!initial.contains("given_is_steady"), "{initial}");
    let after = becomes(crate::expand_scenario, AFTER_PLACING);
    holds(
        &after,
        &[
            "pub open spec fn history() -> ::vstd::prelude::Seq<External> { an_order_is_placed::history().push(an_order_is_placed::command()) }",
            &format!(
                "pub proof fn is_reached() ensures ::trustbelt_domain::context::reached::<{context}>(a_paid_order::history()) == Some(a_paid_order::given()), {{ an_order_is_placed::is_reached(); an_order_is_placed(); ::trustbelt_domain::context::lemma_reached_one_more::<{context}>(an_order_is_placed::history(), an_order_is_placed::command()); }}"
            ),
            &format!("pub open spec fn given() -> {context} {{ an_order_is_placed::then() }}"),
            // The facts of its command are read from the ending of the one before.
            &format!(
                "pub proof fn facts_hold() ensures <{context} as ::trustbelt_domain::context::BoundedContext>::truthful(&a_paid_order::given(), &a_paid_order::command()), {{ an_order_is_placed::then_is_read(); assert(<{context} as ::trustbelt_domain::context::BoundedContext>::truthful(&a_paid_order::given(), &a_paid_order::command())); }}"
            ),
        ],
    );
    assert!(!after.contains("given_is_steady"), "{after}");
    // A context supposed is written out and proved steady, and has no history.
    let supposed = becomes(crate::expand_scenario, SCENARIO);
    assert!(supposed.contains("fngiven_is_steady"), "{supposed}");
    assert!(!supposed.contains("a_paid_order::history"), "{supposed}");
}

/// A scenario is one name to whoever imports it: its lemma at the top of the module, and beside
/// it a module of the same name, in Rust's other namespace, that holds everything else it writes
/// and reads every name of the scenario's file. The module holds formulas and proofs alone, so it
/// stands where Verus builds the crate alone; the lemma names what it holds through it.
#[test]
fn a_scenario_writes_its_lemma_and_beside_it_a_module_of_its_name() {
    let out = becomes(crate::expand_scenario, AFTER_PLACING);
    holds(
        &out,
        &[
            "pub proof fn a_paid_order() ensures a_paid_order::actor().may_send(a_paid_order::command()),",
            "#[cfg(verus_only)] pub mod a_paid_order { pub use super::actor_of_a_paid_order as actor;",
        ],
    );
    // Each item beside the lemma, under its name and the scenario's, given back its own name by
    // the module, which holds nothing else: no module of Verus of its own.
    let written = without_docs(
        &crate::expand_scenario(tokens(AFTER_PLACING))
            .expect("the scenario expands")
            .to_string()
            .replace(' ', ""),
    );
    let (beside, module) = written
        .split_once("pubmoda_paid_order{")
        .expect("the module of the scenario");
    for item in [
        "actor",
        "command",
        "history",
        "is_reached",
        "given",
        "facts_hold",
        "then",
    ] {
        assert!(
            beside.contains(&format!("fn{item}_of_a_paid_order(")),
            "{item}: {beside}"
        );
        assert!(
            module.contains(
                &format!("pubusesuper::{item}_of_a_paid_order as {item};").replace(' ', "")
            ),
            "{item}: {module}"
        );
    }
    assert!(!module.contains("fn"), "{module}");
    let taken = crate::taken("scenario", tokens(AFTER_PLACING)).expect("the scenario parses");
    let names: Vec<String> = taken.iter().map(|t| t.name.to_string()).collect();
    // Its own name, and the name of each item it writes beside its lemma.
    assert_eq!(names[0], "a_paid_order");
    for item in ["actor", "given", "then", "then_holds"] {
        assert!(
            names.contains(&format!("{item}_of_a_paid_order")),
            "{item}: {names:?}"
        );
    }
}

#[test]
fn scenario_refuses_a_context_written_out_without_saying_it_is_supposed_and_an_after_of_nothing() {
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace("given:    supposing Shop {", "given:    Shop {"),
        ),
        &[
            "a context written out is supposed, not reached by any command: say so, `given: supposing Shop { .., rest: empty },`",
            "`given: initial,` (the context before anything happened)",
            "`given: after <scenario>,` (the context that scenario ends in)",
            "A scenario an example of the bounded context names starts from `initial` or `after` another",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace("after an_order_is_placed", "after"),
        ),
        &[
            "name the scenario whose ending this one starts from: `given: after a_paid_order_is_packed_in_the_same_unit_of_work,`",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace("after an_order_is_placed", "after a_paid_order"),
        ),
        &["`a_paid_order` cannot start where it ends itself"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &PLACING.replace("given:    initial,", "given:    everything,"),
        ),
        &["`given` is one of `given: initial,`"],
    );
}

/// `then` says what changed: the context the scenario starts from with the rows it names put in,
/// a closed term, so that the whole context is still stated; each table it names compared at its
/// line and every field at `then`; and, in a lemma of its own, that each row, each field written
/// beside `..before`, each list and each aggregate alone differs from what `given` held.
#[test]
fn then_says_what_changed_and_the_rest_is_as_it_was() {
    let out = becomes(crate::expand_scenario, AFTER_PLACING);
    holds(
        &out,
        &[
            "pub open spec fn then() -> Shop { Shop { orders: (a_paid_order::given()).orders.insert(OrderId(7), Order::Paid), parcels: (a_paid_order::given()).parcels.insert(OrderId(7), Parcel::Packed), ..(a_paid_order::given()) } }",
            "assert(done.context.orders =~= a_paid_order::then().orders);",
            "assert(done.context.same_fields(a_paid_order::then()));",
            "matches Ok(done) && done.context == a_paid_order::then(),",
            // Each row differs from what `given` held under its key.
            "pub proof fn then_names_what_changed() {",
            "assert(!((a_paid_order::given()).orders.contains_key(OrderId(7)) && (a_paid_order::given()).orders[OrderId(7)] == Order::Paid));",
            // Where another starts, Verus reads the keys it names, and the rest as it read them
            // in the ending of the scenario before, with the tables this one names put back.
            "pub open spec fn then_reads(context: Shop) -> bool { (context).orders.contains_key(OrderId(7)) && (context).parcels.contains_key(OrderId(7)) && an_order_is_placed::then_reads(Shop { orders: (an_order_is_placed::then()).orders, parcels: (an_order_is_placed::then()).parcels, ..context }) }",
            "pub proof fn then_is_read() ensures a_paid_order::then_reads(a_paid_order::then()), { an_order_is_placed::then_is_read(); assert(Shop { orders: (an_order_is_placed::then()).orders, parcels: (an_order_is_placed::then()).parcels, ..a_paid_order::then() } == an_order_is_placed::then()); }",
        ],
    );
    // An aggregate that stays in its state writes what changed and `..before` for the rest: the
    // rest is read from what `given` held, which stood in that state, and each field written
    // differs.
    let kept = AFTER_PLACING.replace(
        "then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },",
        "then:     Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
    );
    assert_ne!(kept, AFTER_PLACING);
    holds(
        &becomes(crate::expand_scenario, &kept),
        &[
            "orders: (a_paid_order::given()).orders.insert(OrderId(7), Order::Open(OpenOrder { attempts: Attempts::TWO, ..(((a_paid_order::given()).orders[OrderId(7)])->Open_0) })), ..(a_paid_order::given())",
            "assert((a_paid_order::given()).orders.contains_key(OrderId(7)) && ((a_paid_order::given()).orders[OrderId(7)] is Open));",
            "assert(((a_paid_order::given()).orders[OrderId(7)])->Open_0.attempts != Attempts::TWO);",
        ],
    );
    // A command that changes nothing ends `then: nothing`: the context it started from.
    let unchanged = AFTER_PLACING.replace(
        "then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },",
        "then:     nothing,",
    );
    let nothing = becomes(crate::expand_scenario, &unchanged);
    holds(
        &nothing,
        &[
            "pub open spec fn then() -> <External as ::trustbelt_domain::context::Commands>::Context { a_paid_order::given() }",
            "assert(done.context.same_fields(a_paid_order::then()));",
            "pub open spec fn then_reads(context: <External as ::trustbelt_domain::context::Commands>::Context) -> bool { an_order_is_placed::then_reads(context) }",
        ],
    );
    assert!(!nothing.contains("then_names_what_changed"), "{nothing}");
    // A context supposed is written out from nothing, `rest: empty`, or after a scenario, `rest:
    // after`: that scenario's ending with the rows it names put in, steady because it is reached.
    let after = SCENARIO.replace(
        "supposing Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } }, rest: empty },",
        "supposing Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed },",
    );
    assert_ne!(after, SCENARIO);
    holds(
        &becomes(crate::expand_scenario, &after),
        &[
            "pub open spec fn given() -> Shop { Shop { parcels: (an_order_is_placed::then()).parcels.insert(OrderId(7), Parcel::Packed), ..(an_order_is_placed::then()) } }",
            "an_order_is_placed::is_reached(); an_order_is_placed(); an_order_is_placed::then_is_read();",
            "::trustbelt_domain::context::lemma_reached_is_sound::<Shop>(an_order_is_placed::history().push(an_order_is_placed::command()));",
            "an_order_is_placed::then_reads(Shop { orders: (an_order_is_placed::then()).orders, parcels: (an_order_is_placed::then()).parcels, ..context })",
        ],
    );
    // What the rule `named` reads of it: the scenario the context supposed starts after.
    let Ok(Some(crate::Shape::Scenario(shape))) = crate::shape("scenario", tokens(&after)) else {
        panic!("a scenario's shape");
    };
    assert_eq!(
        shape.supposed_after.map(|s| s.to_string()),
        Some("an_order_is_placed".to_string())
    );
    // An invariant's context is written out from nothing too, and the block knows the tables:
    // each `rest: empty` covers is written empty, as the author wrote it before, and read so.
    let context = CONTEXT.replace(
        "refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },",
        "refuses { orders: { OrderId(1) => Order::Paid }, rest: empty },",
    );
    assert_ne!(context, CONTEXT);
    let out = becomes(crate::expand_bounded_context, &context);
    holds(
        &out,
        &[
            "ShopInvariant::PaidOrdersArePacked => Some(Shop { orders: map![OrderId(1) => Order::Paid], parcels: map![] })",
            "assert((example).parcels =~= Map::empty());",
            "assert(!(example).parcels.contains_key(OrderId(1)));",
            "pub open spec fn same_fields(self, other: Self) -> bool { self.orders =~= other.orders && self.parcels =~= other.parcels }",
        ],
    );
    // And what it becomes is what the context written whole becomes.
    let whole = becomes(crate::expand_bounded_context, CONTEXT);
    assert_eq!(out, whole);
}

#[test]
fn a_context_written_out_refuses_a_rest_out_of_place_or_that_covers_nothing_and_a_table_left_out() {
    let refuses = "refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },";
    assert!(CONTEXT.contains(refuses));
    // The context an invariant refuses, written after `refuses` with no name.
    let context = |written: &str| {
        refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                refuses,
                &format!("refuses {},", written.trim_start_matches("Shop ")),
            ),
        )
    };
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid } }"),
        &[
            "`Shop` written out does not name `parcels`, and nothing is by default: name it, `parcels: { .. }`",
            "or end the context with `rest: empty,`, which says that every table not named holds nothing",
        ],
    );
    says(
        &context(
            "Shop { orders: { OrderId(1) => Order::Paid }, parcels: { OrderId(1) => Parcel::Packed }, rest: empty }",
        ),
        &["`Shop` written out names every field, so `rest` covers nothing: delete it"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, rest: as before }"),
        &["`rest: as before` is gone", "`rest: empty,`"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, rest: after a_paid_order }"),
        &["`rest` says what the fields the context does not name hold: `rest: empty,`"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, boxes: {}, parcels: {} }"),
        &["`boxes` is no field of `Shop`, whose fields are `orders`, `parcels`"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, parcels: {}, rest: empty }"),
        &["`parcels` is written empty beside `rest: empty`, which says so already: delete it"],
    );
    says(
        &context("Shop { rest: empty, orders: { OrderId(1) => Order::Paid } }"),
        &[
            "`rest` is written last in `Shop`, after every table the context names: `refuses { orders: { .. }, rest: empty }`",
        ],
    );
    says(
        &context("Shop { rest: empty }"),
        &["`refuses { rest: empty }` names nothing, so it is the context before anything happened"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, rest: sometimes }"),
        &["`rest` says what the fields the context does not name hold: `rest: empty,`"],
    );
    says(
        &context("Shop { orders: { OrderId(1) => Order::Paid }, rest }"),
        &["`rest` says what the fields the context does not name hold"],
    );
    says(
        &context(
            "Shop { orders: { OrderId(1) => Order::Open { attempts: Attempts::TWO, ..before } }, parcels: {} }",
        ),
        &["`..before` stands only in `then` of a scenario"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace("parcels: Parcel by OrderId,", "rest: Parcel by OrderId,"),
        ),
        &[
            "`rest` is the word a context written out ends with (`rest: empty`, `rest: after <scenario>`), and no field of a context",
        ],
    );
    let supposed = "supposing Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } }, rest: empty },";
    assert!(SCENARIO.contains(supposed));
    let scenario = |given: &str| {
        refused(
            crate::expand_scenario,
            &SCENARIO.replace(supposed, &format!("supposing {given},")),
        )
    };
    says(
        &scenario(
            "Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } }, rest: as before }",
        ),
        &["`rest: as before` is gone", "`rest: after <scenario>,`"],
    );
    says(
        &scenario(
            "Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } }, parcels: {} }",
        ),
        &[
            "a context supposed ends in `rest`",
            "`rest: after <scenario>,` (the context that scenario ends in, with the rows named put in)",
        ],
    );
    says(
        &scenario("Shop { rest: empty }"),
        &["`Shop { rest: empty }` names nothing", "`given: initial,`"],
    );
    says(
        &scenario("Shop { rest: after an_order_is_placed }"),
        &[
            "`Shop { rest: after an_order_is_placed }` names nothing",
            "`given: after an_order_is_placed,`",
        ],
    );
    says(
        &scenario("Shop { orders: { OrderId(7) => Order::Paid }, rest: after a_paid_order }"),
        &["`a_paid_order` cannot start where it ends itself"],
    );
    says(
        &scenario("Shop { parcels: {}, rest: after an_order_is_placed }"),
        &["`parcels: {}` puts nothing in"],
    );
    let then = "then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },";
    assert!(AFTER_PLACING.contains(then));
    let ending = |written: &str| {
        refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace(then, &format!("then:     {written},")),
        )
    };
    says(
        &ending("Shop { orders: { OrderId(7) => Order::Paid }, rest: as before }"),
        &[
            "everything it does not name is as it was in `given`: that is what `rest: as before` said, so delete it",
        ],
    );
    says(
        &ending("Shop { orders: { OrderId(7) => Order::Paid }, rest: empty }"),
        &["`then` says what the command changed", "delete `rest`"],
    );
    says(
        &ending("Shop {}"),
        &["`Shop {}` names nothing: a command that changes nothing ends `then: nothing,`"],
    );
    says(
        &ending("Shop { orders: { OrderId(7) => Order::Paid }, parcels: {} }"),
        &["`parcels: {}` lists no aggregate"],
    );
    says(
        &ending(
            "Shop { orders: { OrderId(7) => Order::Open { ..before, attempts: Attempts::TWO } } }",
        ),
        &["`..before` is written last, after the fields that changed"],
    );
    says(
        &ending(
            "Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..after } } }",
        ),
        &[
            "`..after`: a state written in a scenario keeps the fields it does not write with `..before`",
        ],
    );
}

/// `let` at the top of a scenario names a value two places of it or more write, read in place of
/// its name; a field written alone is the field of that name with that value. A scenario does not
/// see another scenario's names.
#[test]
fn scenario_names_values_with_let_and_writes_a_field_alone() {
    let named = AFTER_PLACING
        .replace(
            "given:    after an_order_is_placed,",
            "let seven = OrderId(7);\n        given:    after an_order_is_placed,",
        )
        .replace("outside:  [Ship(OrderId(7))],", "outside:  [Ship(seven)],")
        .replace(
            "events:   [Order(OrderId(7)): RecordPayment::Paid,",
            "events:   [Order(seven): RecordPayment::Paid,",
        );
    assert_ne!(named, AFTER_PLACING);
    assert_eq!(
        becomes(crate::expand_scenario, &named),
        becomes(crate::expand_scenario, AFTER_PLACING)
    );
    // A field written alone.
    let alone = PLACING
        .replace(
            "given:    initial,",
            "let attempts = Attempts::THREE;\n        given:    initial,",
        )
        .replace(
            "Order::Open { attempts: Attempts::THREE } } },",
            "Order::Open { attempts } } },",
        )
        .replace(
            "events:   [Order(OrderId(7)): PlaceOrder::Placed],",
            "events:   [Order(OrderId(7)): PlaceOrder::Placed { attempts }],",
        );
    assert_ne!(alone, PLACING);
    holds(
        &becomes(crate::expand_scenario, &alone),
        &[
            "Order::Open(OpenOrder { attempts: Attempts::THREE })",
            "PlaceOrderEvent::Placed { attempts: Attempts::THREE }",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &PLACING.replace(
                "given:    initial,",
                "let seven = OrderId(7);\n        given:    initial,",
            ),
        ),
        &["the value `let seven` names is never used: delete it"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &PLACING
                .replace(
                    "given:    initial,",
                    "let seven = OrderId(7);\n        given:    initial,",
                )
                .replace(
                    "outside:  [AskPayment(OrderId(7))],",
                    "outside:  [AskPayment(seven)],",
                ),
        ),
        &["the value `let seven` names is used once: write the value where it is used"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &PLACING.replace(
                "given:    initial,",
                "let before = OrderId(7);\n        given:    initial,",
            ),
        ),
        &["`let before`: `before` is a word of the block"],
    );
}

/// `later` is written only where the chain puts a command off; `outside` and `events` are written
/// in every scenario carried out, `[]` where nothing is.
#[test]
fn scenario_writes_later_only_where_a_command_is_put_off() {
    let out = becomes(crate::expand_scenario, AFTER_PLACING);
    holds(
        &out,
        &[
            "pub proof fn later_holds() ensures ::trustbelt_domain::context::carried(a_paid_order::given(), ::trustbelt_domain::context::Routed::External(a_paid_order::command())) matches Ok(done) && done.later == seq![],",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace(
                "outside:  [Ship(OrderId(7))],",
                "outside:  [Ship(OrderId(7))],\n        later:    [],",
            ),
        ),
        &[
            "`later: []` says that nothing is put off, which a scenario says by writing no `later`: delete it",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace(
                "outside:  [Ship(OrderId(7))],",
                "sent:     [Ship(OrderId(7))],",
            ),
        ),
        &["the requests the policies send out are written `outside: [..]`"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &AFTER_PLACING.replace("outside:  [Ship(OrderId(7))],\n", ""),
        ),
        &["`scenario!` for `a_paid_order` has no `outside` here"],
    );
}

/// An ending states values: an operation called in it is refused, so that the scenario checks
/// the operation rather than computing it again. A constant is a value.
#[test]
fn an_ending_states_values_and_calls_no_operation() {
    for (field, from, to) in [
        (
            "then",
            "Shop { orders: { OrderId(7) => Order::Paid }",
            "Shop { orders: { OrderId(7).next() => Order::Paid }",
        ),
        (
            "events",
            "[Order(OrderId(7)): RecordPayment::Paid,",
            "[Order(OrderId(7)): RecordPayment::Paid { due: Day(100).later_by(Days(7)) },",
        ),
        ("outside", "[Ship(OrderId(7))]", "[Ship(first_order())]"),
        (
            "reply",
            "reply:    Done,",
            "reply:    Waiting(Payment(OrderId(6).next())),",
        ),
    ] {
        let written = AFTER_PLACING.replace(from, to);
        assert_ne!(written, AFTER_PLACING, "{field}");
        says(
            &refused(crate::expand_scenario, &written),
            &[
                &format!("is an operation, and `{field}` states the value the scenario expects"),
                "write the value, as `due: Day(107)`",
            ],
        );
    }
    let constant = AFTER_PLACING.replace("[Ship(OrderId(7))]", "[Ship(OrderId::SEVEN)]");
    holds(
        &becomes(crate::expand_scenario, &constant),
        &["done.outbox == seq![Request::Ship(OrderId::SEVEN)]"],
    );
}

const CARRYING: &str = r#"
    /// A member asks for a tool.
    Ask { member: MemberId, today: Day, membership: Membership } changes Booking;
    events {
        /// Requested.
        Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },
    }
    errors {
        /// Not a member.
        NotAMember,
    }
    decide {
        NotRequested =>
            if command.membership == Membership::NotMember { reject NotAMember }
            else { Requested { member: command.member, due: command.today.week_later() } },
        Requested => nothing,
    }
    examples {
        Requested: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::Member };
        reject NotAMember: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember };
    }
"#;

#[test]
fn command_writes_an_event_with_its_fields_its_kind_and_the_values_the_decision_gives() {
    let out = becomes(crate::expand_command, CARRYING);
    holds(
        &out,
        &[
            "pub enum AskEvent { Requested { member: MemberId, due: Day } }",
            "pub enum AskKind { Requested }",
            "pub enum AskArrow { #[doc = \" `Requested` from `NotRequested`.\"] Requested }",
            "AskEvent::Requested { member: _, due: _ } => AskKind::Requested",
            "AskEvent::Requested { member, due } => if let Booking::NotRequested { .. } = aggregate { Booking::Requested(RequestedBooking { member, due }) } else { aggregate }",
            "Ok(Some(AskEvent::Requested { member: command.member, due: command.today.spec_week_later() }))",
            "Ok(Some(AskEvent::Requested { member: command.member, due: command.today.week_later() }))",
            "AskArrow::Requested => (before is NotRequested) && (after is Requested)",
            "AskArrow::Requested => AskKind::Requested",
        ],
    );
}

/// A command whose errors carry data: one given a value read from the command, one read from
/// the state it is decided in, and one that carries nothing.
const ERRORS_CARRYING: &str = r#"
    /// A member asks for a tool.
    Ask { member: MemberId, today: Day, membership: Membership } changes Booking;
    events {
        /// Requested.
        Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },
    }
    errors {
        /// Not a member.
        NotAMember,
        /// The shop is closed today, and says when it opens.
        Closed { opens: Day },
        /// Already requested, and due on its day.
        AlreadyRequested { due: Day },
    }
    decide {
        NotRequested =>
            if command.membership == Membership::NotMember { reject NotAMember }
            else if command.today.is_closed() { reject Closed { opens: command.today.next_open() } }
            else { Requested { member: command.member, due: command.today.week_later() } },
        Requested(booking) => reject AlreadyRequested { due: booking.due },
    }
    examples {
        Requested: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::Member };
        reject NotAMember: given NotRequested, when Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember };
        reject Closed { opens: Day(8) }: given NotRequested, when Ask { member: MemberId(1), today: Day(7), membership: Membership::Member };
        reject AlreadyRequested { due: Day(8) }: given Requested { member: MemberId(1), due: Day(8) }, when Ask { member: MemberId(1), today: Day(1), membership: Membership::Member };
    }
"#;

/// An error that carries data: the enum of errors with their fields, the enum of their kinds
/// without, `error_kind` by name, the values the decision gives as formula and as code (a value
/// read from the state binds the state), and one example for each kind that states the exact
/// error it expects.
#[test]
fn command_writes_an_error_with_its_fields_its_kind_and_the_values_the_decision_gives() {
    let out = becomes(crate::expand_command, ERRORS_CARRYING);
    holds(
        &out,
        &[
            "pub enum AskError { NotAMember, Closed { opens: Day }, AlreadyRequested { due: Day } }",
            "pub enum AskErrorKind { NotAMember, Closed, AlreadyRequested }",
            "type ErrorKind = AskErrorKind;",
            "open spec fn error_kind(error: AskError) -> AskErrorKind { match error { AskError::NotAMember => AskErrorKind::NotAMember, AskError::Closed { .. } => AskErrorKind::Closed, AskError::AlreadyRequested { .. } => AskErrorKind::AlreadyRequested, } }",
            "Err(AskError::Closed { opens: command.today.spec_next_open() })",
            "Err(AskError::Closed { opens: command.today.next_open() })",
            "if let Booking::Requested(booking) = *aggregate { Err(AskError::AlreadyRequested { due: booking.due }) }",
            "open spec fn error_example(kind: AskErrorKind) -> Option<(Booking, Ask, AskError)>",
            "AskErrorKind::NotAMember => Some((Booking::NotRequested, Ask { member: MemberId(1), today: Day(1), membership: Membership::NotMember }, AskError::NotAMember)),",
            "AskErrorKind::Closed => Some((Booking::NotRequested, Ask { member: MemberId(1), today: Day(7), membership: Membership::Member }, AskError::Closed { opens: Day(8) })),",
            "proof fn example_gives_its_error(kind: AskErrorKind) { match kind {",
            "== Err::<Option<AskEvent>, AskError>(AskError::AlreadyRequested { due: Day(8) }));",
        ],
    );
    // A command that rejects nothing has the frame's `NoError` as its error and its kind.
    let none = becomes(crate::expand_command, COMMAND);
    holds(
        &none,
        &[
            "type ErrorKind = ::trustbelt_domain::decider::NoError;",
            "open spec fn error_kind(error: ::trustbelt_domain::decider::NoError) -> ::trustbelt_domain::decider::NoError { error }",
            "open spec fn error_example(kind: ::trustbelt_domain::decider::NoError) -> Option<(",
        ],
    );
}

/// Each way to get an error's data wrong is refused at the author's text, with what to write.
#[test]
fn command_refuses_an_error_given_too_little_too_much_or_a_bare_type() {
    let cases: [(&str, &str, &[&str]); 10] = [
        // A rejection that does not give what the error carries.
        (
            "Requested(booking) => reject AlreadyRequested { due: booking.due }",
            "Requested => reject AlreadyRequested",
            &[
                "the error `AlreadyRequested` carries `due`, which this rejection does not give: nothing is by default, so write `AlreadyRequested { due: <value> }`",
            ],
        ),
        // A rejection that gives a field the error does not carry.
        (
            "{ reject NotAMember }",
            "{ reject NotAMember { why: command.today } }",
            &[
                "the error `NotAMember` of `Ask` carries no field `why`; it carries nothing: write `NotAMember`",
            ],
        ),
        (
            "reject Closed { opens: command.today.next_open() }",
            "reject Closed { opens: command.today, opens: command.today }",
            &["the field `opens` of `Closed` is given twice"],
        ),
        (
            "reject Closed { opens: command.today.next_open() }",
            "reject Closed { opens command.today }",
            &["write the value of each field the error carries: `opens: <value>`"],
        ),
        // A field written alone, as Rust's shorthand: the block says how to give a bound value.
        (
            "reject Closed { opens: command.today.next_open() }",
            "reject Closed { opens }",
            &[
                "write the value of each field the error carries: `opens: <value>`; a value a pattern binds as `opens` is bound under a name of its own, `opens: found` in the pattern and `opens: found` here, since Clippy refuses `opens: opens`",
            ],
        ),
        // An example that does not state the exact error it expects.
        (
            "reject Closed { opens: Day(8) }:",
            "reject Closed:",
            &[
                "the error `Closed` carries `opens`, which this example does not give: nothing is by default, so write `Closed { opens: <value> }`",
            ],
        ),
        (
            "reject NotAMember:",
            "reject NotAMember { opens: Day(8) }:",
            &["the error `NotAMember` of `Ask` carries no field `opens`; it carries nothing"],
        ),
        // An error's field of a bare type, or of none.
        (
            "Closed { opens: Day },",
            "Closed { opens: u8 },",
            &["the field `opens` of the error `Closed` is of the bare type `u8`"],
        ),
        (
            "Closed { opens: Day },",
            "Closed { opens },",
            &["an error declares the type of each field it carries: `owed: Paise`"],
        ),
        // An example of an event that writes the event's value.
        (
            "Requested: given NotRequested,",
            "Requested { member: MemberId(1) }: given NotRequested,",
            &[
                "an example of an event names the event, `Requested: given <state>, when <command>;`",
            ],
        ),
    ];
    for (from, to, said) in cases {
        assert!(ERRORS_CARRYING.contains(from), "{from}");
        says(
            &refused(
                crate::expand_command,
                &ERRORS_CARRYING.replacen(from, to, 1),
            ),
            said,
        );
    }
    says(
        &refused(
            crate::expand_command,
            &ERRORS_CARRYING.replace(
                "Closed { opens: Day },",
                "Closed { opens: Day, opens: Day },",
            ),
        ),
        &["the fields of `Closed`"],
    );
    // An error left without an example is shown with the value of each field it carries.
    let without: String = ERRORS_CARRYING
        .lines()
        .filter(|line| !line.contains("reject Closed { opens: Day(8) }:"))
        .collect::<Vec<_>>()
        .join("\n");
    says(
        &refused(crate::expand_command, &without),
        &[
            "the error `Closed` has no example",
            "`reject Closed { opens: <value> }: given <state>, when Ask { .. };`",
        ],
    );
}

#[test]
fn command_refuses_a_field_not_given_a_field_not_carried_and_an_arrow_that_reads_what_it_may_not() {
    says(
        &refused(
            crate::expand_command,
            &CARRYING.replace(
                "Requested { member: command.member, due: command.today.week_later() }",
                "Requested { member: command.member }",
            ),
        ),
        &[
            "the event `Requested` carries `due`, which this decision does not give",
            "`Requested { member: <value>, due: <value> }`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &CARRYING.replace(
                "due: command.today.week_later() }",
                "due: command.today, price: command.today }",
            ),
        ),
        &["the event `Requested` of `Ask` carries no field `price`; it carries `member`, `due`"],
    );
    says(
        &refused(
            crate::expand_command,
            &CARRYING.replace(
                "Requested { member, due },",
                "Requested { member: command.member, due },",
            ),
        ),
        &[
            "the arrow of `Requested` reads `command`",
            "the event carries `member`, `due`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &CARRYING.replace(
                "Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },",
                "Requested { member: MemberId, due: Day }: NotRequested => Requested { member, due },\n Requested { member: MemberId }: Requested => Requested { member, due: Day(1) },",
            ),
        ),
        &["each arrow of `Requested` declares what the event carries, the same on every line"],
    );
}

const FROM_FOUR_STATES: &str = r#"
    /// The clock.
    Expire { today: Day } changes Booking;
    events {
        /// Expired.
        Expired: Requested(booking) => Expired { member: booking.member },
        Expired: Quoted(booking) => Expired { member: booking.member },
    }
    errors: none,
    decide {
        Requested(booking) => if command.today.after(booking.due) { Expired } else { nothing },
        Quoted(booking) => if command.today.after(booking.due) { Expired } else { nothing },
        Expired => nothing,
    }
    examples {
        Expired: given Requested { member: MemberId(1), due: Day(8) }, when Expire { today: Day(9) };
        Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when Expire { today: Day(9) };
    }
"#;

#[test]
fn command_names_each_arrow_of_an_event_from_several_states_and_takes_an_example_for_each() {
    let out = becomes(crate::expand_command, FROM_FOUR_STATES);
    holds(
        &out,
        &[
            "pub enum ExpireArrow { #[doc = \" `Expired` from `Requested`.\"] ExpiredFromRequested, #[doc = \" `Expired` from `Quoted`.\"] ExpiredFromQuoted }",
            "ExpireArrow::ExpiredFromQuoted => (before is Quoted) && (after is Expired)",
            "ExpireArrow::ExpiredFromRequested => ExpireKind::Expired",
            "ExpireArrow::ExpiredFromQuoted => (Booking::Quoted(QuotedBooking { member: MemberId(1), price: Money(5), due: Day(8) }), Expire { today: Day(9) })",
            "assert(Self::along(ExpireArrow::ExpiredFromQuoted, &aggregate,",
        ],
    );
}

#[test]
fn command_refuses_an_arrow_without_its_example_and_an_example_that_does_not_name_its_arrow() {
    says(
        &refused(
            crate::expand_command,
            &without(FROM_FOUR_STATES, "Expired: given Quoted"),
        ),
        &[
            "the arrow of `Expired` from `Quoted` has no example",
            "`Expired: given <a value of Quoted>, when Expire { .. };`",
        ],
    );
    // The state after `given` says which arrow an example walks: `from` is refused.
    says(
        &refused(
            crate::expand_command,
            &FROM_FOUR_STATES.replace(
                "Expired: given Requested",
                "Expired from Requested: given Requested",
            ),
        ),
        &[
            "`Expired from ..`: the state after `given` says which arrow of `Expired` the example walks",
            "`Expired: given <state>, when <command>;`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &FROM_FOUR_STATES.replace(
                "Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }",
                "Expired: given Referred { member: MemberId(1), due: Day(8) }",
            ),
        ),
        &[
            "the example of `Expired` starts from `Referred`, and `Expired` has no arrow from \
           `Referred`: its arrows start from `Requested` and `Quoted`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &FROM_FOUR_STATES.replace(
                "Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }",
                "Expired: given Requested { member: MemberId(2), due: Day(8) }",
            ),
        ),
        &["the arrow of `Expired` from `Requested` has two examples"],
    );
    // The old form, without `given` and `when`, is refused with the new one.
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace(
                "Paid: given Open { attempts: Attempts::THREE }, when RecordPayment",
                "Paid: Open { attempts: Attempts::THREE }, RecordPayment",
            ),
        ),
        &["write `given` and the aggregate the example starts from, then `when` and the command"],
    );
}

const ONE_STATE: &str = r#"
    /// A till.
    Till of one state { takings: Money }
        invariant takings.at_most(Money::LIMIT) refuses { takings: Money(2000000) },
    handles: Settle,
    initial: Till { takings: Money::ZERO },
    terminal: none,
    may become {
        Till(before) => itself(after): before.takings.at_most(after.takings),
    }
"#;

#[test]
fn aggregate_of_one_state_is_a_struct_whose_state_is_written_with_its_name() {
    let out = becomes(crate::expand_aggregate, ONE_STATE);
    holds(
        &out,
        &[
            "pub struct Till { pub takings: Money }",
            "Till { takings } => takings.spec_at_most(Money::LIMIT)",
            "before @ Till { .. } => match *after_aggregate { after @ Till { .. } => before.takings.spec_at_most(after.takings), }",
            "open spec fn initial() -> Self { Till { takings: Money::ZERO } }",
            "TillInvariant::Till => Some(Till { takings: Money(2000000) })",
            "TillInvariant::Till => true",
        ],
    );
    assert!(
        !out.contains("pubenumTill{"),
        "an aggregate of one state is no enum"
    );
    assert!(
        !out.contains("{before=>") && !out.contains("{after=>"),
        "an aggregate of one state is matched by the struct's own pattern, never by a bare name: {out}"
    );
    let command = becomes(
        crate::expand_command,
        r#"
        /// Settle.
        Settle { amount: Money } changes Till;
        events {
            /// Settled.
            Settled { amount: Money }: Till(till) => Till { takings: till.takings.plus(amount) },
        }
        errors: none,
        decide { Till => Settled { amount: command.amount }, }
        examples { Settled: given Till { takings: Money::ZERO }, when Settle { amount: Money(5) }; }
        "#,
    );
    holds(
        &command,
        &[
            "SettleEvent::Settled { amount } => match aggregate { till @ Till { .. } => Till { takings: till.takings.spec_plus(amount) }, }",
            "SettleArrow::Settled => true",
            "match *aggregate { Till { .. } => { Ok(Some(SettleEvent::Settled { amount: command.amount })) } }",
            "(Till { takings: Money::ZERO }, Settle { amount: Money(5) })",
        ],
    );
    assert!(
        !command.contains("{till=>"),
        "an aggregate of one state is matched by the struct's own pattern, never by a bare name: {command}"
    );
}

#[test]
fn aggregate_refuses_one_state_written_otherwise() {
    says(
        &refused(
            crate::expand_aggregate,
            &ONE_STATE.replace("of one state", "of one"),
        ),
        &["an aggregate of one state is written `Till of one state { takings: Money }"],
    );
}

/// The fact of `Ask` in `HIRE`, which the tests of a fact replace.
const ASK_FACT: &str =
    "facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) => true,
                Some(NotJoined) | None => false,
            },";

const HIRE: &str = r#"
    /// The hire shop.
    Hire {
        members: Member by MemberId,
        bookings: Booking by BookingId,
        payments: Payment by BookingId,
        tills: Till by TillId,
    }
    actors {
        /// Customer.
        Customer,
        /// Staff.
        Staff,
        /// System.
        System,
    }
    commands {
        /// Join.
        external Join(id) creates members, sent by Staff,
            facts: (command.card_use == CardUse::Taken) == members.any(|member| match member {
                Joined(joined) => joined.card == command.card,
                NotJoined => false,
            }),
            proved by lemma_j,
            shown by j;
        /// Ask.
        external Ask(id) creates bookings, sent by Customer,
            facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) => true,
                Some(NotJoined) | None => false,
            },
            proved by lemma_a,
            shown by a;
        external Collect(id) on bookings, sent by Staff, facts: none, proved by lemma_c, shown by c;
        external Settle(id) on tills, sent by System, facts: none, proved by lemma_s, shown by s;
        internal Take(id) creates payments;
        internal Reward(id) on members;
    }
    requests {
        /// Hand over.
        HandOver(BookingId), answered by nothing;
    }
    waiting: none,
    policies {
        Member(id) {
            Join::Joined => nothing;
            Reward::Rewarded => nothing;
        }
        Booking(id) {
            Ask::Requested => nothing;
            Collect::Collected { member, price } =>
                now Take(id) { amount: price },
                attempt Reward(member),
                later Settle(TillId(1)) { amount: price } because HotAggregate,
                outside HandOver(id);
        }
        Payment(id) { Take::Taken => nothing; }
        Till(id) { Settle::Settled => nothing; }
    }
    invariants: none,
"#;

#[test]
fn context_writes_a_fact_as_truthful_and_as_checks_and_runs_attempt_and_later() {
    let out = becomes(crate::expand_bounded_context, HIRE);
    holds(
        &out,
        &[
            // A fact that walks a table: a formula, and the frame's walk with the condition twice.
            "External::Join(_key, command) => (((command.card_use) == (CardUse::Taken))) == ((exists |stored_key: MemberId| #[trigger] self.members.contains_key(stored_key) && (match self.members[stored_key] { Member::Joined(joined) => { (joined.card) == (command.card) } Member::NotJoined { .. } => { false } })))",
            "self.members.any(|member: &Member| -> (found: bool) ensures found == (match *member { Member::Joined(joined) => { (joined.card) == (command.card) } Member::NotJoined { .. } => { false } }), { match *member { Member::Joined(joined) => { (joined.card) == (command.card) } Member::NotJoined { .. } => { false } } }, Ghost(|member: Member| match member {",
            // A fact that reads one aggregate by its key.
            "(match (if self.members.contains_key(command.member) { Some(self.members[command.member]) } else { None }) { Some(Member::Joined { .. }) => { true } Some(Member::NotJoined { .. }) | None => { false } })",
            "(match (self.port.member(command.member)) {",
            "External::Collect(_, _) => true",
            // Each fact is checked in a function of its own, against what the store showed,
            // through the port: the walk is the question the port answers.
            "External::Join(_key, command) => self.checks_join(_key, command)",
            "fn checks_join(&mut self, _key: MemberId, command: Join) -> (truthful: bool) ensures truthful == <Hire as ::trustbelt_domain::context::BoundedContext>::truthful(&<Self as ::trustbelt_domain::work::Working>::opened_on(old(self)), &External::Join(_key, command),),",
            "(((command.card_use) == (CardUse::Taken))) == (self.port.join_any_member(command))",
            "fn join_any_member(&mut self, command: Join) -> (found: bool) ensures found == (exists |stored_key: MemberId| #[trigger] old(self).shows().members.contains_key(stored_key) && (match old(self).shows().members[stored_key] { Member::Joined(joined) => { (joined.card) == (command.card) } Member::NotJoined { .. } => { false } })), final(self).shows() == old(self).shows();",
            // The policy of a collection, each read from the event's fields.
            "BookingEvent::Collect(CollectEvent::Collected { member, price, .. }) => seq![trustbelt_domain::policy::Then::Now(Internal::Take(id, Take { amount: price })), trustbelt_domain::policy::Then::Attempt(Internal::Reward(member, Reward)), trustbelt_domain::policy::Then::Later(External::Settle(TillId(1), Settle { amount: price }), trustbelt_domain::policy::Deferral::HotAggregate), trustbelt_domain::policy::Then::Outside(Request::HandOver(id))]",
            // What a scenario walks one at a time: the four things a collection issues; nothing
            // of a policy that issues nothing at once.
            "impl DomainEvent {",
            "pub open spec fn issued_one_by_one(self) -> nat { match self {",
            "DomainEvent::Booking(_, BookingEvent::Collect(CollectEvent::Collected { .. })) => 4",
            "DomainEvent::Payment(_, PaymentEvent::Take(TakeEvent::Taken { .. })) => 0",
        ],
    );
}

/// `HIRE` with a row that issues a command for each element of a list its event carries: the
/// till settled certifies each member the event names.
fn hire_each(row: &str) -> String {
    HIRE.replace(
        "internal Reward(id) on members;",
        "internal Reward(id) on members;\n        internal Certify(id) on members;",
    )
    .replace(
        "Reward::Rewarded => nothing;",
        "Reward::Rewarded => nothing;\n            Certify::Certified => nothing;",
    )
    .replace(
        "Till(id) { Settle::Settled => nothing; }",
        &format!("Till(id) {{ {row} }}"),
    )
}

/// A row that issues a command for each element of a list: its reaction is the list's
/// `spec_each`, its code the list's `each` with the closure as code and as its formula, the
/// command it issues weighs less, and a scenario walks it as many links as a list holds.
#[test]
fn a_row_issues_a_command_for_each_element_of_a_list_its_event_carries() {
    let out = becomes(
        crate::expand_bounded_context,
        &hire_each(
            "Settle::Settled { members } => each members, |member: MemberId| now Certify(member);",
        ),
    );
    holds(
        &out,
        &[
            "TillEvent::Settle(SettleEvent::Settled { members, .. }) => members.spec_each(|member: MemberId| trustbelt_domain::policy::Then::Now(Internal::Certify(member, Certify)))",
            "TillEvent::Settle(SettleEvent::Settled { members, .. }) => members.each(|member: MemberId| -> (found: ::trustbelt_domain::policy::Then<Internal, External, Request>) ensures found == (trustbelt_domain::policy::Then::Now(Internal::Certify(member, Certify))), { trustbelt_domain::policy::Then::Now(Internal::Certify(member, Certify)) }, Ghost(|member: MemberId| trustbelt_domain::policy::Then::Now(Internal::Certify(member, Certify))),)",
            "DomainEvent::Till(_, TillEvent::Settle(SettleEvent::Settled { .. })) => 32",
            "::trustbelt_domain::context::Routed::External(External::Settle(_, _)) => 1",
            "::trustbelt_domain::context::Routed::Internal(Internal::Certify(_, _)) => 0",
        ],
    );
}

/// A row is composed: fixed things and things for each element of a list, in any order and of
/// any kind. Its reaction is the fixed things of each stretch in `seq!` and each list's
/// `spec_each`, joined with `+` in the row's order, and its code the same joined with
/// `policy::in_turn`; a scenario walks the fixed things and as many links as each list holds; a
/// command issued for each element may lead on at once, and weighs what it leads to.
#[test]
fn a_row_joins_fixed_things_and_things_for_each_element() {
    let out = becomes(
        crate::expand_bounded_context,
        &hire_each(
            "Settle::Settled { members } => each members, |member: MemberId| now Certify(member), outside HandOver(BookingId(1)), each members, |member: MemberId| attempt Reward(member);",
        )
        .replace(
            "Certify::Certified => nothing;",
            "Certify::Certified => now Take(BookingId(1)) { amount: Money(1) };",
        ),
    );
    holds(
        &out,
        &[
            "TillEvent::Settle(SettleEvent::Settled { members, .. }) => members.spec_each(|member: MemberId| trustbelt_domain::policy::Then::Now(Internal::Certify(member, Certify))) + ::vstd::prelude::seq![trustbelt_domain::policy::Then::Outside(Request::HandOver(BookingId(1)))] + members.spec_each(|member: MemberId| trustbelt_domain::policy::Then::Attempt(Internal::Reward(member, Reward)))",
            "TillEvent::Settle(SettleEvent::Settled { members, .. }) => ::trustbelt_domain::policy::in_turn(::trustbelt_domain::policy::in_turn(members.each(",
            "DomainEvent::Till(_, TillEvent::Settle(SettleEvent::Settled { .. })) => 65",
            "::trustbelt_domain::context::Routed::Internal(Internal::Certify(_, _)) => 1",
            "::trustbelt_domain::context::Routed::External(External::Settle(_, _)) => 2",
        ],
    );
    // Each of the four kinds for each element, put off and sent out too.
    let kinds = becomes(
        crate::expand_bounded_context,
        &hire_each(
            "Settle::Settled { members } => outside HandOver(BookingId(1)), each members, |member: MemberId| outside HandOver(BookingId(2)), each members, |member: MemberId| later Settle(TillId(2)) { amount: Money(1) } because HotAggregate;",
        ),
    );
    holds(
        &kinds,
        &[
            "TillEvent::Settle(SettleEvent::Settled { members, .. }) => ::vstd::prelude::seq![trustbelt_domain::policy::Then::Outside(Request::HandOver(BookingId(1)))] + members.spec_each(|member: MemberId| trustbelt_domain::policy::Then::Outside(Request::HandOver(BookingId(2)))) + members.spec_each(|member: MemberId| trustbelt_domain::policy::Then::Later(External::Settle(TillId(2), Settle { amount: Money(1) }), trustbelt_domain::policy::Deferral::HotAggregate))",
        ],
    );
    // A row that fans out and sends what the state its event leaves waits for: the request is
    // read in its stretch.
    let waiting = |row: &str| {
        hire_each(row)
            .replace(
                "HandOver(BookingId), answered by nothing;",
                "HandOver(BookingId), answered by nothing;\n        /// Count the till.\n        Count(TillId), answered by Settle;",
            )
            .replace("waiting: none,", "waiting { Till(id) { /// Counted.\n Counted => Count(id: TillId), asked by Count(id); } }")
    };
    let asks = becomes(
        crate::expand_bounded_context,
        &waiting(
            "Settle::Settled { members } => each members, |member: MemberId| now Certify(member), outside Count(id);",
        ),
    );
    holds(
        &asks,
        &["broadcast use ::trustbelt_domain::context::lemma_sends_joined;"],
    );
    // A row that sends no request beside its `each` sends nothing a state that waits is asked
    // by: said at the row, and a request for each element does not count.
    let waits = told(
        crate::expand_bounded_context,
        &waiting(
            "Settle::Settled { members } => each members, |member: MemberId| outside Count(id);",
        ),
    );
    holds(
        &waits,
        &[
            "the row `Settle::Settled` of `policies` does not send what `waiting` asks: its event leaves `Till` in a state that waits (`Counted` is asked by `Count(id)`)",
            "A request the row sends for each element of a list (`each .., |..| outside ..`) does not count, since the list may be empty: send it beside the `each`",
            "does not count, since the list may be empty: send it beside the `each`",
        ],
    );
}

/// A thing for each element is written `each`, a field of the event the row names and a closure
/// that names the type it binds and gives one thing with its word, never an `each`; each other
/// way of writing it is refused at the author's word.
#[test]
fn a_command_for_each_element_is_refused_where_it_is_written_otherwise() {
    let refusal = |row: &str| refused(crate::expand_bounded_context, &hire_each(row));
    for word in ["now", "attempt", "later", "outside"] {
        says(
            &refusal(&format!(
                "Settle::Settled {{ members }} => {word} each members, |member: MemberId| Certify(member);"
            )),
            &[
                &format!("`{word} each` is not a form"),
                "a row issues something for each element of a list with `each` first, the list and a closure, and what it issues for an element after the closure, with its word",
                "=> each attendees, |attendee: MemberId|",
            ],
        );
    }
    says(
        &refusal(
            "Settle::Settled { members } => now each members, |member: MemberId| Certify(member);",
        ),
        &["`now each` is not a form"],
    );
    says(
        &refusal("Settle::Settled => each members, |member: MemberId| now Certify(member);"),
        &[
            "`each members` walks a list the event carries",
            "names none of its fields",
            "`Settle::Settled { members } => each members, |..| ..;`",
        ],
    );
    says(
        &refusal("Settle::Settled { members } => each members, |member| now Certify(member);"),
        &["`|member|` names no type", "as `all`, `any` and `sum` do"],
    );
    says(
        &refusal(
            "Settle::Settled { members } => each members, |member: MemberId| Certify(member);",
        ),
        &[
            "the closure of `each` gives one thing for each element with its word",
            "now Certify(member)",
        ],
    );
    says(
        &refusal(
            "Settle::Settled { members } => each members, |member: MemberId| each members, |other: MemberId| now Certify(other);",
        ),
        &[
            "no `each` of its own",
            "a list inside each element of `members` is not walked",
        ],
    );
    says(
        &refusal("Settle::Settled { members } => each members, |id: MemberId| now Certify(id);"),
        &["`id`"],
    );
    says(
        &refusal(
            "Settle::Settled { members } => each members, |member: MemberId| now Settle(TillId(1)) { amount: member };",
        ),
        &[
            "`Settle` is an external command",
            "`later Settle(..) { .. } because HotAggregate`",
        ],
    );
    says(
        &refusal(
            "Settle::Settled { members } => each members, |member: MemberId| later Certify(member) because HotAggregate;",
        ),
        &["`later Certify` puts off `Certify`, and `Certify` is an internal command"],
    );
}

/// Each walk of a whole table a fact makes is a question the context's port names after the
/// command and the table, numbered where the fact walks the same table again, and takes what the
/// walk reads: a walk inside the arm of a read by key is asked with that read's key, and its
/// `ensures` reads the aggregate again under the key, holding nothing where it is in no state of
/// the arm. The port that holds the context in memory walks every aggregate for it.
#[test]
fn a_walk_of_a_whole_table_is_a_question_of_the_port() {
    let fact = "facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined(joined)) => bookings.any(|booking| match booking {
                    Requested(held) => held.card == joined.card,
                    Collected => false,
                }),
                Some(NotJoined) | None =>
                    payments.any(|payment| match payment { Taken(taken) => taken.member == command.member })
                    && payments.any(|payment| match payment { Taken(taken) => taken.id == id }),
            },";
    let out = becomes(
        crate::expand_bounded_context,
        &HIRE.replace(
            "facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) => true,
                Some(NotJoined) | None => false,
            },",
            fact,
        ),
    );
    holds(
        &out,
        &[
            "fn ask_any_booking(&mut self, command: Ask) -> (found: bool) ensures if let Some(Member::Joined(joined)) = (if old(self).shows().members.contains_key(command.member) { Some(old(self).shows().members[command.member]) } else { None }) { found == (exists |stored_key: BookingId| #[trigger] old(self).shows().bookings.contains_key(stored_key) && (match old(self).shows().bookings[stored_key] { Booking::Requested(held) => { (held.card) == (joined.card) } Booking::Collected { .. } => { false } })) } else { true }, final(self).shows() == old(self).shows();",
            "fn ask_any_payment(&mut self, command: Ask) -> (found: bool)",
            "fn ask_any_payment_2(&mut self, id: BookingId, command: Ask) -> (found: bool)",
            "Some(Member::Joined(joined)) => { self.port.ask_any_booking(command) }",
            "(self.port.ask_any_payment(command)) && (self.port.ask_any_payment_2(id, command))",
            "let read = match self.members.get(&command.member) { Some(found) => Some(*found), None => None }; if let Some(Member::Joined(joined)) = read { self.bookings.any(",
        ],
    );
}

#[test]
fn context_refuses_a_fact_that_reads_a_table_otherwise_and_a_command_put_off_with_a_fact() {
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "members.get(command.member)",
                "members.find(command.member)",
            ),
        ),
        &["a `match` in a fact reads one aggregate by its key"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace("== members.any(", "== members.all("),
        ),
        &["a fact reads a table in one of three ways"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "NotJoined => false,\n            }),",
                "NotJoined if true => false,\n            }),",
            ),
        ),
        &["an arm of a fact takes no `if`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "external Settle(id) on tills, sent by System, facts: none, proved by lemma_s, shown by s;",
                "/// A fact.\n        external Settle(id) on tills, sent by System, facts: tills.any(|till| match till { Till => true }), proved by lemma_s, shown by s;",
            ),
        ),
        &["`Settle` carries a fact, and a command put off carries none: a fact enters only with a command an actor or the outside sends, and is checked when it is sent; put off a command of `facts: none`, or ask the outside with a request that whoever answers sends `Settle`, as in `outside AskPayment(id)`"],
    );
}

/// A fact that reads a table by key for each element of a list the command carries is a question
/// of the port, as a walk of a whole table is: its `ensures` is the walk as written over what the
/// store shows, the port that holds the context in memory walks the list with the frame's `all`,
/// reading the table through a local its closure captures, and `truthful`, `checks` and the
/// reading are what they are for any question.
#[test]
fn a_fact_over_each_element_of_a_list_is_a_question_of_the_port() {
    let out = becomes(
        crate::expand_bounded_context,
        &HIRE.replace(
            ASK_FACT,
            "facts: (command.membership == Membership::Member) == command.lines.all(|line: Line| match members.get(line.member) {
                Some(Joined(joined)) => joined.card == line.card,
                Some(NotJoined) | None => false,
            }),",
        ),
    );
    holds(
        &out,
        &[
            "External::Ask(_key, command) => (((command.membership) == (Membership::Member))) == ((command.lines.spec_all(|line: Line| (match (if self.members.contains_key(line.member) { Some(self.members[line.member]) } else { None })",
            "fn ask_all_lines(&mut self, command: Ask) -> (found: bool) ensures found == (command.lines.spec_all(|line: Line| (match (if old(self).shows().members.contains_key(line.member) { Some(old(self).shows().members[line.member]) } else { None }) { Some(Member::Joined(joined)) => { (joined.card) == (line.card) }",
            "self.port.ask_all_lines(command)",
            "let members = &self.members; command.lines.all(|line: Line| -> (found: bool) ensures found == ((match (if members@.contains_key(line.member) { Some(members@[line.member]) } else { None })",
            "{ (match (match members.get(&line.member) { Some(found) => Some(*found), None => None }) {",
        ],
    );
}

/// A fact that asks the store a question written by hand: a helper formula over the tables it
/// names and the command, whose code by hand the port that holds the context in memory calls.
#[test]
fn a_fact_that_names_a_question_written_by_hand_is_a_question_of_the_port() {
    let out = becomes(
        crate::expand_bounded_context,
        &HIRE.replace(
            ASK_FACT,
            "facts: (command.membership == Membership::Member) == spec_joined(members, command),",
        ),
    );
    holds(
        &out,
        &[
            "External::Ask(_key, command) => (((command.membership) == (Membership::Member))) == (spec_joined(self.members, command))",
            "fn ask_joined(&mut self, command: Ask) -> (found: bool) ensures found == spec_joined(old(self).shows().members, command), final(self).shows() == old(self).shows();",
            "fn ask_joined(&mut self, command: Ask) -> (found: bool) { joined(&self.members, command) }",
            "(((command.membership) == (Membership::Member))) == (self.port.ask_joined(command))",
        ],
    );
}

/// Each wrong spelling of a fact over a list, or of a question written by hand, is refused at the
/// author's word with the form it takes.
#[test]
fn a_fact_over_a_list_or_by_hand_written_otherwise_is_refused() {
    let with = |fact: &str| refused(crate::expand_bounded_context, &HIRE.replace(ASK_FACT, fact));
    says(
        &with(
            "facts: (command.membership == Membership::Member) == Lines::EMPTY.all(|line: Line| match members.get(line.member) { Some(Joined) => true, Some(NotJoined) | None => false }),",
        ),
        &[
            "a fact reads a table for each element of a list the command carries",
            "command.lines.all(|line: Line| match accounts.get(line.account)",
        ],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == command.lines.all(|line: Line, other: Line| match members.get(line.member) { Some(Joined) => true, Some(NotJoined) | None => false }),",
        ),
        &["`.all` over a list takes a closure of an element"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == command.lines.all(|line: Line| members.any(|member| match member { Joined => true, NotJoined => false })),",
        ),
        &["inside the closure of a list, a fact reads a table by its key alone"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == command.lines.all(|line: Line| command.others.any(|other: Line| match members.get(other.member) { Some(Joined) => true, Some(NotJoined) | None => false })),",
        ),
        &["walks no other list that reads a table"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == members.any(|member| match member { Joined => command.lines.all(|line: Line| match bookings.get(line.booking) { Some(Requested) => true, Some(Collected) | None => false }), NotJoined => false }),",
        ),
        &["inside the closure of a walk of a whole table, a fact walks no list that reads a table"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == (command.lines.sum(0, |total: u8, line: Line| match members.get(line.member) { Some(Joined) => total, Some(NotJoined) | None => total }) == 0),",
        ),
        &["with the frame's `all` or `any` alone"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == command.lines.all(|members: Line| match bookings.get(members.booking) { Some(Requested) => true, Some(Collected) | None => false }),",
        ),
        &["`members` is a table of the context, and this closure binds an element by its name"],
    );
    says(
        &with("facts: (command.membership == Membership::Member) == joined(members, command),"),
        &["calls a `spec fn` whose name begins with `spec_`"],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == spec_joined(members, command.member),",
        ),
        &[
            "takes each table it reads, each aggregate alone, `command` and the command's key, each by its name",
        ],
    );
    says(
        &with(
            "facts: (command.membership == Membership::Member) == command.lines.all(|line: Line| spec_joined(members, command)),",
        ),
        &["a formula written by hand that reads a table is a question of its own"],
    );
}

/// The working set reads each field a fact says what it equals, through the questions `checks`
/// asks: a case of a choice of two, or the other where the condition is false; a value, as the
/// fact gives it; in each arm of a read by key. A fact that says nothing of a field on some way
/// through it, says one twice, or says something no reading takes, is refused at the place.
#[test]
fn context_reads_each_field_a_fact_determines_and_refuses_one_it_leaves_free() {
    let out = becomes(crate::expand_bounded_context, HIRE);
    holds_in(
        &out,
        "impl<R: HirePort> ::trustbelt_domain::work::ReadsFacts<Join> for HireWorking<R> {",
        &[
            "fn read_facts(&mut self, given: &MemberId, command: Join) -> (read: Join) {",
            "let mut reading = command; reading.card_use = if self.port.join_any_member(command) { CardUse::Taken } else { ::trustbelt_domain::decider::ChoiceOfTwo::other(CardUse::Taken) }; reading",
        ],
    );
    holds_in(
        &out,
        "impl<R: HirePort> ::trustbelt_domain::work::ReadsFacts<Ask> for HireWorking<R> {",
        &[
            "reading.membership = if (match (self.port.member(command.member)) { Some(Member::Joined { .. }) => { true } Some(Member::NotJoined { .. }) | None => { false } }) { Membership::Member } else { ::trustbelt_domain::decider::ChoiceOfTwo::other(Membership::Member) };",
        ],
    );
    assert!(
        !out.contains("ReadsFacts<Collect>"),
        "a command of `facts: none` has nothing to read: {out}"
    );
    let ask =
        "facts: (command.membership == Membership::Member) == match members.get(command.member) {
                Some(Joined) => true,
                Some(NotJoined) | None => false,
            },";
    let valued = becomes(
        crate::expand_bounded_context,
        &HIRE.replace(
            ask,
            "facts: match members.get(command.member) {
                Some(Joined) => command.membership == Membership::Member,
                Some(NotJoined) | None => command.membership == Membership::NotMember,
            },",
        ),
    );
    holds_in(
        &valued,
        "impl<R: HirePort> ::trustbelt_domain::work::ReadsFacts<Ask> for HireWorking<R> {",
        &[
            "match (self.port.member(command.member)) { Some(Member::Joined { .. }) => { reading.membership = Membership::Member; } Some(Member::NotJoined { .. }) | None => { reading.membership = Membership::NotMember; } }",
        ],
    );
    for (written, told) in [
        (
            "facts: match members.get(command.member) {
                Some(Joined) => (command.membership == Membership::Member) == true,
                Some(NotJoined) | None => true,
            },",
            "`true` here says nothing of `command.membership`",
        ),
        (
            "facts: match members.get(command.member) {
                Some(Joined) => (command.membership == Membership::Member) == true,
                Some(NotJoined) | None => (command.card == Card::NONE) == true,
            },",
            "this arm says nothing of `command.card`, which the fact says in another",
        ),
        (
            "facts: ((command.membership == Membership::Member) == members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false }))
                && (command.membership == Membership::NotMember),",
            "the fact says what `command.membership` equals twice on one way through it",
        ),
        (
            "facts: command.membership == Membership::Member || members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false }),",
            "the unit of work reads each field `from facts` from what the fact says it equals, and this part says no field",
        ),
    ] {
        says(
            &refused(crate::expand_bounded_context, &HIRE.replace(ask, written)),
            &[told],
        );
    }
}

/// A choice of two variants that carry nothing gives the other of each, which a fact that says
/// when a field is one of them reads where the condition is false; a choice of three, or one whose
/// variant carries something, does not.
#[test]
fn a_choice_of_two_gives_the_other_variant() {
    let out = becomes(
        crate::expand_value_objects,
        "
        /// Whether a card is held.
        CardUse { Free, Taken }
        /// What the provider said.
        Kyc { Verified, Unreadable, Mismatch }
        /// A score, or none.
        Bureau { Scored { score: Score }, NoRecord }
        /// A score.
        Score(u16);
",
    );
    holds(
        &out,
        &[
            "impl ::trustbelt_domain::decider::ChoiceOfTwo for CardUse { fn other(self) -> (other: Self) { match self { CardUse::Free => CardUse::Taken, CardUse::Taken => CardUse::Free, } } }",
        ],
    );
    for name in ["Kyc", "Bureau", "Score"] {
        assert!(
            !out.contains(&format!("ChoiceOfTwo for {name}")),
            "{name}: {out}"
        );
    }
}

#[test]
fn scenario_states_its_facts_true_at_the_line_of_when_and_counts_what_follows_in_its_walk() {
    let out = becomes(
        crate::expand_scenario,
        r#"
        /// A collection.
        a_collection {
            given:    supposing Hire { members: { MemberId(1) => Member::Joined { card: Card(10) } }, bookings: { BookingId(1) => Booking::Accepted { member: MemberId(1), price: Money(5), due: Day(8) } }, rest: empty },
            when:     Staff sends Collect(BookingId(1)),
            then:     Hire { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1), price: Money(5) } }, payments: { BookingId(1) => Payment { amount: Money(5) } } },
            events:   [Booking(BookingId(1)): Collect::Collected { member: MemberId(1), price: Money(5) }, Payment(BookingId(1)): Take::Taken { amount: Money(5) }],
            outside:  [HandOver(BookingId(1))],
            later:    [Settle(TillId(1)) { amount: Money(5) } because HotAggregate],
            reply:    Done,
        }
        "#,
    );
    holds(
        &out,
        &[
            "pub proof fn facts_hold() ensures <Hire as ::trustbelt_domain::context::BoundedContext>::truthful(&a_collection::given(), &a_collection::command()),",
            // Keys are asked only of tables keyed like them.
            "assert((a_collection::given()).bookings.contains_key(BookingId(1)));",
            "DomainEvent::Booking(BookingId(1), BookingEvent::Collect(CollectEvent::Collected { member: MemberId(1), price: Money(5) }))",
            "(External::Settle(TillId(1), Settle { amount: Money(5) }), ::trustbelt_domain::policy::Deferral::HotAggregate)",
            // Each thing issued, and one more.
            "if 4 < (DomainEvent::Booking(BookingId(1), BookingEvent::Collect(CollectEvent::Collected { member: MemberId(1), price: Money(5) }))).issued_one_by_one() && 4 < thens.len() {",
        ],
    );
    assert!(
        !out.contains("members.contains_key(BookingId"),
        "a key of one type is not asked of a table keyed by another"
    );
}

// What the lender needed of the grammar.

const RECORDS: &str = r#"
    /// Paise.
    Paise(u64) { fn at_most(self, other: Paise) -> bool { self <= other } }
    /// A running total, wider than one amount.
    Total(u128) {
        fn plus(self, amount: Paise) -> Total { if amount <= 1000 - self { self + amount } else { self } }
    }
    /// Person id.
    PersonId(u64);
    /// What the lender offers.
    Terms { principal: Paise }
    /// Party.
    Party { Borrower { person: PersonId }, System }
"#;

#[test]
fn value_objects_writes_a_record_a_choice_that_carries_values_and_an_operation_on_another_number() {
    let out = becomes(crate::expand_value_objects, RECORDS);
    holds(
        &out,
        &[
            "pub struct Terms { pub principal: Paise }",
            "impl ::trustbelt_domain::table::Key for Terms",
            "pub enum Party { Borrower { person: PersonId }, System }",
            // A parameter that is another number of the block is read as its number, in the
            // formula as an integer and in the code taken into this number's integer.
            "Total((if (amount.0 as int) <= 1000 - (self.0 as int) { (self.0 as int) + (amount.0 as int) } else { (self.0 as int) }) as u128)",
            "Total(if (amount.0 as u128) <= 1000 - self.0 { { assert((u128::MIN as int) <= (self.0 + (amount.0 as u128)) && (self.0 + (amount.0 as u128)) <= (u128::MAX as int)); self.0 + (amount.0 as u128) } } else { self.0 })",
        ],
    );
}

#[test]
fn value_objects_refuses_a_variant_written_with_empty_braces_a_field_twice_and_an_unknown_form() {
    says(
        &refused(crate::expand_value_objects, "Party { Borrower {}, System }"),
        &["`Borrower` carries nothing: write it `Borrower`, without braces"],
    );
    says(
        &refused(
            crate::expand_value_objects,
            "Terms { principal: Paise, principal: Paise }",
        ),
        &["`Terms` names the field `principal` twice"],
    );
    says(
        &refused(crate::expand_value_objects, "Terms;"),
        &["a number, `Terms(u64);`, as a choice", "or as a record"],
    );
}

#[test]
fn command_takes_a_condition_in_an_arrow_and_binds_only_the_fields_it_reads() {
    let out = becomes(
        crate::expand_command,
        r#"
        /// Post.
        Post { debit: Account, amount: Money } changes Till;
        events {
            /// Posted.
            Posted { debit: Account, amount: Money }: Till(till) => Till {
                takings: if debit == Account::Cash { till.takings.plus(amount) } else { till.takings },
            },
        }
        errors: none,
        decide { Till => Posted { debit: command.debit, amount: command.amount }, }
        examples { Posted: given Till { takings: Money::ZERO }, when Post { debit: Account::Cash, amount: Money(5) }; }
        "#,
    );
    holds(
        &out,
        &[
            "PostEvent::Posted { debit, amount } => match aggregate { till @ Till { .. } => Till { takings: if debit == Account::Cash { till.takings.spec_plus(amount) } else { till.takings } },",
        ],
    );
}

const LEDGER: &str = r#"
    /// The lender.
    Lender {
        loans: Loan by LoanId, listed in opened,
        book: Book,
    }
    actors {
        /// Borrower.
        Borrower(PersonId),
    }
    commands {
        external Repay(id) on loans, sent by Borrower(command.by), facts: none,
            proved by lemma_repaying,
            shown by a_repayment;
        internal OpenLoan(id) creates loans;
        internal Post on book;
    }
    requests {
        /// Tell.
        Tell(LoanId), answered by Repay;
    }
    waiting {
        Loan(id) {
            /// Owing.
            Outstanding(loan) => Owing(id: LoanId, loan.outstanding: Paise), asked by Tell(id);
        }
    }
    policies {
        Loan(id) {
            OpenLoan::Opened { principal } => now Post { amount: principal }, outside Tell(id);
            Repay::Repaid { amount } => now Post { amount }, outside Tell(id);
        }
        Book {
            Post::Posted => nothing;
        }
    }
    invariants {
        /// Matches.
        matches: balance(book) == outstanding_of(loans, opened)
            refuses {
                loans: { LoanId { application: ApplicationId(1) } => Loan::NotOpened },
                opened: [LoanId { application: ApplicationId(1) }],
                book: Book { lent: Total(5) },
            },
    }
"#;

#[test]
fn context_holds_an_aggregate_alone_and_a_table_that_lists_its_keys() {
    let out = becomes(crate::expand_bounded_context, LEDGER);
    holds(
        &out,
        &[
            "pub struct Lender { pub loans: Map<LoanId, Loan>, #[doc = \" The keys of `loans`, each once, in the order their aggregates were created.\"] pub opened: Seq<LoanId>, pub book: Book }",
            "pub enum Internal { OpenLoan(LoanId, OpenLoan), Post(Post) }",
            "pub enum DomainEvent { Loan(LoanId, LoanEvent), Book(BookEvent) }",
            "impl ::trustbelt_domain::table::Happens<(), BookEvent> for DomainEvent { open spec fn of(_key: (), event: BookEvent) -> Self { DomainEvent::Book(event) }",
            // Creating a loan puts its key at the end of the list, in the formula and in the code.
            "Some((loans, happened)) => Ok((Lender { loans, opened: if loans.contains_key(id) { self.opened.push(id) } else { self.opened }, ..self }, happened)), None => Err(Rejection::ChainRejected), } }",
            "proof { ::trustbelt_domain::table::lemma_one_write_more(self.port.shows().opened, self.port.shows().loans, rows, (id, self.loans@[id]),); }",
            "fn put_loan(&mut self, key: LoanId, loan: Loan) { self.opened = Ghost(::trustbelt_domain::context::listed_after(self.opened@, self.loans@, key)); self.loans.put(key, loan); }",
            // An event of a loan is applied to the loan its key names, and the first one stored
            // puts the key at the end of the list; an event of the book is applied to the book.
            "DomainEvent::Loan(id, event) => self.applied_to_loans(id, event), DomainEvent::Book(event) => self.applied_to_book(event),",
            "pub open spec fn applied_to_loans(self, id: LoanId, event: LoanEvent) -> Lender { Lender { loans: ::trustbelt_domain::context::applied_in(self.loans, id, event), opened: ::trustbelt_domain::context::listed_after(self.opened, self.loans, id), ..self } }",
            "pub open spec fn applied_to_book(self, event: BookEvent) -> Lender { Lender { book: <Book as ::trustbelt_domain::aggregate::Aggregate>::evolved(self.book, event), ..self } }",
            "broadcast use group_context; ::trustbelt_domain::context::lemma_handled_alone::<Post, DomainEvent>(self.book, command); }",
            // A command on the aggregate alone is its decider on it.
            "::trustbelt_domain::context::Routed::Internal(Internal::Post(command)) => self.step_post(command),",
            "pub open spec fn step_post(self, command: Post) -> Result<(Lender, Option<DomainEvent>), Rejection> { match ::trustbelt_domain::context::handled_alone::<Post, DomainEvent>(self.book, command) { Some((book, happened)) => Ok((Lender { book, ..self }, happened)),",
            "let mut book = Self::read_book(&mut self.port, &self.book); match ::trustbelt_domain::table::handle_alone::<Post, DomainEvent>(&mut book, &command) { Ok(happened) => { if happened.is_some() { self.book = Some(book); } Ok(happened) }",
            "LoanEvent::Repay(RepayEvent::Repaid { amount, .. }) => seq![trustbelt_domain::policy::Then::Now(Internal::Post(Post { amount })), trustbelt_domain::policy::Then::Outside(Request::Tell(id))]",
            "BookEvent::Post(PostEvent::Posted { .. }) => seq![]",
            "DomainEvent::Book(event) => Lender::reaction_of_book(event)",
            "pub open spec fn matches(context: Lender) -> bool { Lender::matches(context.loans, context.opened, context.book) }",
            "pub open spec fn matches(loans: Map<LoanId, Loan>, opened: Seq<LoanId>, book: Book) -> bool { balance((book)) == outstanding_of((loans), (opened)) }",
            "pub struct LenderWorking<R>",
            "pub book: Option<Book>",
            "Lender { loans: ::trustbelt_domain::table::over(self.port.shows().loans, self.loans@), opened: ::trustbelt_domain::table::listed_through(self.port.shows().opened, self.port.shows().loans, self.loans.rows@), book: match self.book { Some(written) => written, None => self.port.shows().book } }",
            "pub struct LenderInMemory { pub loans: ::trustbelt_domain::table::Table<LoanId, Loan>, pub opened: Ghost<Seq<LoanId>>, pub book: Book }",
            "Lender { loans: self.loans@, opened: self.opened@, book: self.book }",
            "book: <Book as ::trustbelt_domain::aggregate::Aggregate>::initial()",
            "loans: map![LoanId { application: ApplicationId(1) } => Loan::NotOpened], opened: seq![LoanId { application: ApplicationId(1) }], book: Book { lent: Total(5) }",
            // The list holds every key of its table once, part of what the context keeps between
            // steps; a context written out is held to it at its list, which Verus reads by place.
            "open spec fn steady(&self) -> bool { ::trustbelt_domain::context::each_consistent(self.loans) && ::trustbelt_domain::context::listed_once(self.loans, self.opened) && <Book as ::trustbelt_domain::aggregate::Aggregate>::consistent(&self.book) }",
            "assert((example).opened[0] == LoanId { application: ApplicationId(1) });",
            "assert(::trustbelt_domain::context::listed_once((example).loans, (example).opened));",
            // What a state waits for reads the state, bound by its row, in the formula and in the
            // code; an aggregate alone waits for nothing.
            "if found is Outstanding { let id = id; let loan = found->Outstanding_0; Some(Awaited::Owing(id, loan.outstanding)) } else { None }",
            "if let Loan::Outstanding(loan) = found { let id = id; Some(Awaited::Owing(id, loan.outstanding)) } else { None }",
            "if found is Outstanding { let id = id; let loan = found->Outstanding_0; seq![Request::Tell(id)] } else { Seq::empty() }",
            "DomainEvent::Book(_) => Seq::empty()",
            // The aggregate a command meets, for a scenario to name its error, with the frame's
            // obligation that `step` decides the command on it.
            "impl ::trustbelt_domain::context::Meets<Repay> for Lender { type Key = LoanId; open spec fn routed(id: LoanId, command: Repay) -> External { External::Repay(id, command) } #[doc = r\" The aggregate this command decides on, under the key it is sent with:\"] #[doc = r\" `None` where the command is rejected before it is decided.\"] open spec fn meets(self, id: LoanId) -> Option<Loan> { ::trustbelt_domain::context::held_in(self.loans, id) } proof fn step_decides_on_what_it_meets(self, id: LoanId, command: Repay) { hide(<Lender as ::trustbelt_domain::context::BoundedContext>::step); broadcast use group_context; } }",
            // Each example starts from a context its history reaches.
            "ExternalKind::Repay => (a_repayment::history(), a_repayment::actor(), a_repayment::command())",
            // An actor carries who it is, and the permit names the one the command names.
            "pub enum Actor { Borrower(PersonId) }",
            "open spec fn permitted(actor: &Actor, routed: &External) -> bool { match *routed { External::Repay(_, command) => *actor == Actor::Borrower(command.by), } }",
            "fn permits(actor: &Actor, routed: &External) -> (permitted: bool) { match *routed { External::Repay(_, command) => *actor == Actor::Borrower(command.by), } }",
        ],
    );
}

#[test]
fn context_refuses_an_aggregate_alone_written_with_a_key_and_identifiers_written() {
    // The frame names a command: `identifiers`, a field of before, is refused with what to do.
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace(
                "    commands {",
                "    identifiers: CommandId(u128),\n    commands {",
            ),
        ),
        &[
            "`identifiers` is not written: the identifier of a command is no rule of the domain",
            "Delete `identifiers: ..,`; `commands` follows `actors`, for example:\n    commands { external RecordPayment(id) on orders",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace("internal Post on book", "internal Post(id) on book"),
        ),
        &["`book` is an aggregate alone, named by no key: write `Post on book`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace(
                "now Post { amount: principal }",
                "now Post(id) { amount: principal }",
            ),
        ),
        &["`Post` changes an aggregate alone, named by no key: write `Post { .. }`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace("Book {\n            Post", "Book(id) {\n            Post"),
        ),
        &["`Book` is an aggregate alone, named by no key: write `Book { .. }`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace("book: Book,", "book: Book, listed in posted,"),
        ),
        &["an aggregate alone has no keys to list"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace("external Repay(id) on loans", "external Repay on loans"),
        ),
        &[
            "`Repay` changes an aggregate of the table `loans`, and names the name its key is bound to: `Repay(id)`",
        ],
    );
}

/// The ledger with an external command on the aggregate alone: an accountant sends it, it carries
/// a fact, and its policy row is named by the aggregate alone.
fn ledger_with_adjust(command: &str) -> String {
    LEDGER
        .replace(
            "        /// Borrower.\n        Borrower(PersonId),",
            "        /// Borrower.\n        Borrower(PersonId),\n        /// Accountant.\n        Accountant(StaffId),",
        )
        .replace(
            "        internal Post on book;",
            &format!("        internal Post on book;\n        {command}"),
        )
        .replace(
            "            Post::Posted => nothing;",
            "            Post::Posted => nothing;\n            Adjust::Adjusted => nothing;",
        )
}

/// An actor may send a command to an aggregate alone: written without a key, with who sends it and
/// its fact, it becomes a variant that holds the command alone, its decider on the aggregate, a
/// permit and a fact over the command, a proof called with the command alone, and the `Meets` of
/// the aggregate alone, which it always meets, under `()`.
#[test]
fn an_actor_sends_a_command_to_an_aggregate_alone() {
    let out = becomes(
        crate::expand_bounded_context,
        &ledger_with_adjust(
            "/// Whether the accountant says a loan is open.\n        external Adjust on book, sent by Accountant(command.by), facts: (command.open == OpenLoans::HasOne) == loans.any(|loan| match loan { Outstanding => true, NotOpened => false }), proved by lemma_adjusting, shown by an_adjustment;",
        ),
    );
    holds(
        &out,
        &[
            "pub enum External { Repay(LoanId, Repay), Adjust(Adjust) }",
            "::trustbelt_domain::context::Routed::External(External::Adjust(command)) => self.step_adjust(command),",
            "pub open spec fn step_adjust(self, command: Adjust) -> Result<(Lender, Option<DomainEvent>), Rejection> { match ::trustbelt_domain::context::handled_alone::<Adjust, DomainEvent>(self.book, command) { Some((book, happened)) => Ok((Lender { book, ..self }, happened)), None => Err(Rejection::Adjust(::trustbelt_domain::context::refused_alone::<Adjust>(self.book, command))), } }",
            "Err(error) => Err(Rejection::Adjust(error)),",
            "::trustbelt_domain::table::handle_alone::<Adjust, DomainEvent>(&mut book, &command)",
            "External::Adjust(command) => *actor == Actor::Accountant(command.by)",
            "External::Adjust(command) => self.checks_adjust(command)",
            "fn checks_adjust(&mut self, command: Adjust) -> (truthful: bool) ensures truthful == <Lender as ::trustbelt_domain::context::BoundedContext>::truthful(&<Self as ::trustbelt_domain::work::Working>::opened_on(old(self)), &External::Adjust(command),),",
            "External::Adjust(_) => None",
            "if let External::Adjust(command) = routed { lemma_adjusting(self, command);",
            "impl ::trustbelt_domain::context::Meets<Adjust> for Lender { type Key = (); open spec fn routed(_key: (), command: Adjust) -> External { External::Adjust(command) } #[doc = r\" The aggregate this command decides on: the aggregate alone, which is\"] #[doc = r\" there from the start.\"] open spec fn meets(self, _key: ()) -> Option<Book> { Some(self.book) } proof fn step_decides_on_what_it_meets(self, _key: (), command: Adjust) { hide(<Lender as ::trustbelt_domain::context::BoundedContext>::step); broadcast use group_context; } }",
            "ExternalKind::Adjust => (an_adjustment::history(), an_adjustment::actor(), an_adjustment::command())",
            "BookEvent::Adjust(AdjustEvent::Adjusted { .. }) => seq![]",
        ],
    );
    // Without a fact, the fact is true and the permit reads nothing it does not need.
    let out = becomes(
        crate::expand_bounded_context,
        &ledger_with_adjust(
            "external Adjust on book, sent by Accountant(command.by), facts: none, proved by lemma_adjusting, shown by an_adjustment;",
        ),
    );
    holds(&out, &["External::Adjust(_) => true"]);
}

/// A fact reads an aggregate alone by its name, as an invariant does: from the context in the
/// formula, from the unit of work in the code, and a field of the same name after a `.` stays a
/// field. Nothing the fact binds hides it.
#[test]
fn a_fact_reads_an_aggregate_alone_by_its_name() {
    let room = "/// Whether the book has room.\n        external Repay(id) on loans, sent by Borrower(command.by),\n            facts: (command.room == BookRoom::HasRoom) == book.lent.can_add(command.book),";
    let out = becomes(
        crate::expand_bounded_context,
        &LEDGER.replace(
            "external Repay(id) on loans, sent by Borrower(command.by), facts: none,",
            room,
        ),
    );
    holds(
        &out,
        &[
            "External::Repay(_key, command) => (((command.room) == (BookRoom::HasRoom))) == (self.book.lent.spec_can_add(command.book))",
            "fn checks_repay(&mut self, _key: LoanId, command: Repay) -> (truthful: bool)",
            "{ let book = self.port.book(); (((command.room) == (BookRoom::HasRoom))) == (book.lent.can_add(command.book)) }",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace(
                "external Repay(id) on loans, sent by Borrower(command.by), facts: none,",
                "/// Whether a loan owes what the book lent.\n        external Repay(id) on loans, sent by Borrower(command.by),\n            facts: loans.any(|book| match book { Outstanding(open) => open.outstanding == command.amount, NotOpened => false }),",
            ),
        ),
        &["`book`", "is bound here a second time in this row"],
    );
}

/// An aggregate alone is there from the start: an external command creates it no more than an
/// internal one does, and a command to it names no key.
#[test]
fn an_aggregate_alone_is_not_created_by_an_external_command() {
    says(
        &refused(
            crate::expand_bounded_context,
            &ledger_with_adjust(
                "external Adjust creates book, sent by Accountant(command.by), facts: none, proved by lemma_adjusting, shown by an_adjustment;",
            ),
        ),
        &["`book` is an aggregate alone, there from the start: a command changes it (`on`)"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &ledger_with_adjust(
                "external Adjust(id) on book, sent by Accountant(command.by), facts: none, proved by lemma_adjusting, shown by an_adjustment;",
            ),
        ),
        &["`book` is an aggregate alone, named by no key: write `Adjust on book`"],
    );
}

/// A command is not named as a refusal of the frame, which `Rejection` names beside a case for
/// each external command.
#[test]
fn a_command_is_not_named_as_a_refusal_of_the_frame() {
    for (refusal, when) in crate::scenario::REFUSALS {
        let text = ledger_with_adjust(
            "external Adjust on book, sent by Accountant(command.by), facts: none, proved by lemma_adjusting, shown by an_adjustment;",
        )
        .replace("external Adjust on book", &format!("external {refusal} on book"));
        says(
            &refused(crate::expand_bounded_context, &text),
            &[&format!(
                "a command may not be named `{refusal}`: `Rejection` names by it the frame's refusal where {when}, beside a case for each external command"
            )],
        );
    }
}

const REJECTING: &str = r#"
    /// The second offer, accepted by a person with an open loan.
    rejected_for_an_open_loan {
        given: supposing Lender { applications: { ApplicationId(20) => Application::Declined { applicant: PersonId(1) } }, rest: empty },
        when: Borrower sends AcceptOffer(ApplicationId(20)) { open_loans: OpenLoans::HasOne },
        rejected: AcceptOffer::HasOpenLoan,
    }
"#;

#[test]
fn scenario_names_the_commands_own_error_and_states_an_untrue_fact() {
    let out = becomes(crate::expand_scenario, REJECTING);
    holds(
        &out,
        &[
            "pub proof fn error_holds() ensures <Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(rejected_for_an_open_loan::given(), ApplicationId(20)) matches Some(aggregate) && <AcceptOffer as ::trustbelt_domain::decider::Decider>::decided(&aggregate, &(AcceptOffer { open_loans: OpenLoans::HasOne })) == Err::<Option<<AcceptOffer as ::trustbelt_domain::decider::Decider>::Event>, AcceptOfferError>(AcceptOfferError::HasOpenLoan),",
            // The chain gives the command's own case of `Rejection`, with the error's value.
            "== Err::<::trustbelt_domain::context::Carried<Lender>, Rejection>(Rejection::AcceptOffer(AcceptOfferError::HasOpenLoan))",
        ],
    );
    let untrue = becomes(
        crate::expand_scenario,
        &REJECTING.replace("rejected: AcceptOffer::HasOpenLoan,", "untrue,"),
    );
    holds(
        &untrue,
        &[
            "ensures rejected_for_an_open_loan::actor().may_send(rejected_for_an_open_loan::command()), !<Lender as ::trustbelt_domain::context::BoundedContext>::truthful(&rejected_for_an_open_loan::given(), &rejected_for_an_open_loan::command()),",
        ],
    );
    assert!(
        !untrue.contains("_facts_hold"),
        "an untrue fact is not stated true"
    );
}

/// A command sent to an aggregate alone is written without a key, in `when` and in `later`: the
/// scenario sends the command alone, and reads its error in the aggregate alone, which `Meets`
/// names by `()`.
#[test]
fn scenario_sends_a_command_to_an_aggregate_alone_without_a_key() {
    let rejected = r#"
    /// A manual entry that would overflow the book.
    an_entry_too_large {
        given: supposing Lender { book: Book { lent: Total(5) }, rest: empty },
        when: Accountant(StaffId(3)) sends Adjust { by: StaffId(3), amount: Paise(1) },
        rejected: Adjust::TurnoverFull,
    }
"#;
    let out = becomes(crate::expand_scenario, rejected);
    holds(
        &out,
        &[
            "pub open spec fn command() -> External { External::Adjust(Adjust { by: StaffId(3), amount: Paise(1) }) }",
            "<Lender as ::trustbelt_domain::context::Meets<Adjust>>::meets(an_entry_too_large::given(), ()) matches Some(aggregate)",
        ],
    );
    let carried = r#"
    /// An entry, which puts off another.
    an_entry {
        given: initial,
        when: Accountant(StaffId(3)) sends Adjust { by: StaffId(3), amount: Paise(1) },
        then: Lender { book: Book { lent: Total(1) } },
        events: [Book: Adjust::Adjusted { amount: Paise(1) }],
        outside: [],
        later: [Adjust { by: StaffId(3), amount: Paise(1) } because HotAggregate],
        reply: Done,
    }
"#;
    let out = becomes(crate::expand_scenario, carried);
    holds(
        &out,
        &[
            "(External::Adjust(Adjust { by: StaffId(3), amount: Paise(1) }), ::trustbelt_domain::policy::Deferral::HotAggregate)",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &rejected.replace(
                "sends Adjust { by: StaffId(3), amount: Paise(1) }",
                "sends Adjust {}",
            ),
        ),
        &[
            "`Adjust {}` carries nothing: a command that carries nothing is written by its name alone",
        ],
    );
}

/// A scenario that names an error which carries data states the error's value: a value, and
/// never an operation, which the ending would compute again instead of checking it.
#[test]
fn scenario_states_the_value_of_an_error_that_carries_data() {
    let out = becomes(
        crate::expand_scenario,
        &REJECTING.replace(
            "rejected: AcceptOffer::HasOpenLoan,",
            "rejected: AcceptOffer::HasOpenLoan { loan: LoanId(7), due: Day(10) },",
        ),
    );
    holds(
        &out,
        &[
            "== Err::<Option<<AcceptOffer as ::trustbelt_domain::decider::Decider>::Event>, AcceptOfferError>(AcceptOfferError::HasOpenLoan { loan: LoanId(7), due: Day(10) }),",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &REJECTING.replace(
                "rejected: AcceptOffer::HasOpenLoan,",
                "rejected: AcceptOffer::HasOpenLoan { loan: LoanId(7), due: Day(3).week_later() },",
            ),
        ),
        &[
            "`week_later(..)` is an operation, and `rejected` states the value the scenario expects, so that it checks the operation rather than computing it again: write the value",
        ],
    );
}

#[test]
fn scenario_refuses_an_error_of_another_command_and_a_rejection_it_does_not_know() {
    says(
        &refused(
            crate::expand_scenario,
            &REJECTING.replace("AcceptOffer::HasOpenLoan", "Repay::NotOpen"),
        ),
        &[
            "the command is `AcceptOffer`: name one of its own errors, `rejected: AcceptOffer::NotOpen`",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &REJECTING.replace("AcceptOffer::HasOpenLoan", "HasOpenLoan"),
        ),
        &[
            "a rejection is one of the command's own errors, `rejected: AcceptOffer::HasOpenLoan`, or a refusal of the frame: `rejected: NotFound` (no aggregate stands under the key the command names), `rejected: AlreadyExists` (an aggregate stands already under the key of a command that creates one), `rejected: ChainRejected` (a command the chain issues at once is rejected, and the whole command with it)",
        ],
    );
    // The word of the release before is refused at the author's token, with what to write now.
    says(
        &refused(
            crate::expand_scenario,
            &REJECTING.replace("AcceptOffer::HasOpenLoan", "NotCarriedOut"),
        ),
        &[
            "`NotCarriedOut` is no longer a rejection: a rejection says why. Name the refusal you mean: `rejected: NotFound` (no aggregate stands under the key the command names), `rejected: AlreadyExists`",
        ],
    );
}

#[test]
fn scenario_walks_a_line_or_each_thing_issued_with_the_frames_lemmas() {
    let out = becomes(crate::expand_scenario, SCENARIO);
    holds(
        &out,
        &[
            "::trustbelt_domain::context::lemma_quiet_or_rejected_happened::<Shop>(context_1, command_1);",
            "::trustbelt_domain::context::lemma_one_command_follows_happened::<Shop>(context_0, command_0,",
            // Each part reads the arm of `step` of the commands of its chain alone.
            "pub proof fn events_holds() ensures",
            "{ hide(<Shop as ::trustbelt_domain::context::BoundedContext>::step); broadcast use group_context; let context_0 = a_paid_order::given();",
            "pub proof fn events_holds_one_by_one() requires ((DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid))).issued_one_by_one() > 0 && !(DomainEvent::Parcel(OrderId(7), ParcelEvent::Pack(PackEvent::Packed))).issues_at_once()),",
            "::trustbelt_domain::context::lemma_link::<Shop>(chain_0, thens, 0);",
            // Which walk the chain takes, read from the events `events:` writes: the things the
            // first event issues, a line, or depth first, each in a lemma of its own.
            "if ((DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid))).issued_one_by_one() > 0 && !(DomainEvent::Parcel(OrderId(7), ParcelEvent::Pack(PackEvent::Packed))).issues_at_once()) { a_paid_order::events_holds_one_by_one(); } else if (true && (DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid))).issued_one_by_one() == 0 && (DomainEvent::Parcel(OrderId(7), ParcelEvent::Pack(PackEvent::Packed))).issued_one_by_one() == 0) { a_paid_order::events_holds_in_line(); } else { a_paid_order::events_holds_depth_first(); }",
            "pub proof fn events_holds_depth_first() requires (!((DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid))).issued_one_by_one() > 0",
            "::trustbelt_domain::context::lemma_walk_begins::<Shop>(a_paid_order::given(), ::trustbelt_domain::context::Routed::External(a_paid_order::command()));",
            "::trustbelt_domain::context::lemma_walk_on::<Shop>(walk_6);",
            "a_paid_order::walk_ends();",
            "pub proof fn walk_ends() requires (!",
        ],
    );
    assert!(
        !out.contains("reveal_with_fuel(::trustbelt_domain::context::carried"),
        "no chain is unfolded with fuel"
    );
    assert!(!out.contains("rlimit"), "no part is given more resources");
}

/// A chain of another shape than a line or the things one event issues is walked depth first, in
/// lemmas the parts call where the events `events:` writes say so; past the depth the walk reaches
/// it is told too long at the scenario's name, with what to do, and not walked.
#[test]
fn scenario_walks_another_shape_depth_first_and_tells_one_too_long() {
    let events = |n: usize| {
        (0..n)
            .map(|_| "Parcel(OrderId(7)): Pack::Packed")
            .collect::<Vec<_>>()
            .join(", ")
    };
    let long = SCENARIO.replace(
        "events:   [Order(OrderId(7)): RecordPayment::Paid, Parcel(OrderId(7)): Pack::Packed],",
        &format!(
            "events:   [Order(OrderId(7)): RecordPayment::Paid, {}],",
            events(crate::scenario::DEPTH_FIRST_EVENTS)
        ),
    );
    let out = becomes(crate::expand_scenario, &long);
    holds(
        &out,
        &[
            "pub proof fn walk_ends() ensures !(!",
            "} else { a_paid_order::walk_ends(); }",
        ],
    );
    holds(
        &told(crate::expand_scenario, &long),
        &[
            "the chain of `RecordPayment` is too long for the walk of its shape",
            "is walked depth first as far as 7 events, and `events:` lists 8",
            "or prove the ending by hand and name the lemma after the ending, `proved by lemma_..,`",
        ],
    );
    assert!(
        !out.contains("events_holds_depth_first"),
        "a chain past the depth is not walked depth first"
    );
    holds(
        &becomes(crate::expand_scenario, SCENARIO),
        &["pub proof fn walk_ends() requires (!"],
    );
    holds(
        &told(crate::expand_scenario, SCENARIO),
        &[
            "the chain of `RecordPayment` is too long for the walk of its shape: it is neither a line nor the things its first event issues",
        ],
    );
}

/// A scenario names the lemma written by hand that proves its ending: the block states the ending
/// as one value, asserts each part from the lemma at the part's line, and walks nothing.
#[test]
fn scenario_proved_by_a_lemma_asserts_each_part_from_it() {
    let proved = SCENARIO.replace(
        "reply:    Done,",
        "reply:    Done,\n        proved by lemma_a_paid_order,",
    );
    let out = becomes(crate::expand_scenario, &proved);
    holds(
        &out,
        &[
            "pub open spec fn ended() -> ::trustbelt_domain::context::Carried<Shop> { ::trustbelt_domain::context::Carried { context: a_paid_order::then(), happened: seq![DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid)), DomainEvent::Parcel(OrderId(7), ParcelEvent::Pack(PackEvent::Packed))], outbox: seq![Request::Ship(OrderId(7))], later: seq![], } }",
        ],
    );
    for part in ["then", "events", "outside", "later"] {
        holds_in(
            &out,
            &format!("pub proof fn {part}_holds()"),
            &["lemma_a_paid_order();"],
        );
    }
    for walked in [
        "walk_ends",
        "_one_by_one",
        "_in_line",
        "_depth_first",
        "lemma_link",
    ] {
        assert!(
            !out.contains(walked),
            "a scenario proved by hand walks nothing: {walked}"
        );
    }
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace(
                "reply:    Done,",
                "reply:    Done,\n        proved lemma_a_paid_order,",
            ),
        ),
        &["a lemma that proves the ending is named after `proved by`"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace("reply:    Done,", "reply:    Done,\n        proved by,"),
        ),
        &["the lemma written by hand that proves the ending, after `proved by`"],
    );
}

/// The shapes the examples do not have and an author writes: a rejection among the things the
/// first event issues in any order (a request before the command), a chain of one event whose
/// policy attempts a command that is rejected, and a line whose ending leaves out the event of its
/// last command, which is walked a command further, each falling back to one that leads to
/// nothing at once.
#[test]
fn scenario_walks_each_thing_issued_in_a_rejection_and_after_one_event() {
    let rejected = becomes(crate::expand_scenario, REJECTING);
    holds(
        &rejected,
        &[
            "if (<Lender as ::trustbelt_domain::context::BoundedContext>::step(rejected_for_an_open_loan::given(), ::trustbelt_domain::context::Routed::External(rejected_for_an_open_loan::command()))->Ok_0.1->Some_0).issued_one_by_one() > 0 {",
            "::trustbelt_domain::context::lemma_link::<Lender>(chain_5, thens, 5);",
            "::trustbelt_domain::context::lemma_one_command_follows::<Lender>(context_0, command_0,",
        ],
    );
    let one = SCENARIO
        .replace(", parcels: { OrderId(7) => Parcel::Packed } },", " },")
        .replace(", Parcel(OrderId(7)): Pack::Packed]", "]");
    let out = becomes(crate::expand_scenario, &one);
    holds_in(
        &out,
        "pub proof fn events_holds()",
        &[
            "if (DomainEvent::Order(OrderId(7), OrderEvent::RecordPayment(RecordPaymentEvent::Paid))).issued_one_by_one() > 0 {",
            "::trustbelt_domain::context::lemma_link::<Shop>(chain_0, thens, 0);",
            "} else { ::trustbelt_domain::context::lemma_quiet_or_rejected_happened::<Shop>(context_0, command_0); }",
            "::trustbelt_domain::context::lemma_quiet_or_rejected_happened::<Shop>(context_1, command_1);",
        ],
    );
    assert!(
        !out.contains("a_paid_order::events_holds_one_by_one"),
        "a chain of one event is walked in the part's own lemma"
    );
    let line = becomes(crate::expand_scenario, SCENARIO);
    holds(
        &line,
        &[
            "::trustbelt_domain::context::lemma_quiet_or_rejected_happened::<Shop>(context_2, command_2);",
        ],
    );
}

#[test]
fn a_context_written_out_holds_each_key_once_and_proves_two_texts_are_two_keys() {
    let two = SCENARIO.replace(
        "orders: { OrderId(7) => Order::Paid }",
        "orders: { OrderId(7) => Order::Paid, OrderId::SEVEN => Order::Closed }",
    );
    let out = becomes(crate::expand_scenario, &two);
    holds(
        &out,
        &["pub proof fn writes_each_key_once() { assert(OrderId::SEVEN != OrderId(7)); }"],
    );
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace(
                "orders: { OrderId(7) => Order::Paid }",
                "orders: { OrderId(7) => Order::Closed, OrderId(7) => Order::Paid }",
            ),
        ),
        &[
            "the key `OrderId(7)` is written twice in `orders`: a table holds one aggregate under \
           a key, and the second row would replace the first; write each key once, and the \
           aggregate under it in one row",
        ],
    );
    says(
        &refused(
            crate::expand_scenario,
            &SCENARIO.replace(
                "parcels: { OrderId(7) => Parcel::Packed } }",
                "parcels: { OrderId(7) => Parcel::Packed }, parcels: { OrderId(7) => Parcel::Packed } }",
            ),
        ),
        &["`parcels` is written twice in `Shop`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                "refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} }",
                "refuses { orders: { OrderId(1) => Order::Paid }, parcels: {}, opened: [OrderId(1), OrderId(1)] }",
            ),
        ),
        &["the key `OrderId(1)` is written twice in `opened`: a list of keys holds each key once; \
           delete this one"],
    );
}

#[test]
fn a_row_that_binds_one_name_twice_is_refused_at_the_second() {
    let hidden = "is bound here a second time in this row";
    // `may become`: the state it comes from and the state it becomes.
    let message = refused(
        crate::expand_aggregate,
        &AGGREGATE.replace(
            "Open(before) => itself(after): after.attempts.at_most(before.attempts)",
            "Open(order) => itself(order): order.attempts.at_most(order.attempts)",
        ),
    );
    says(&message, &["`order`", hidden]);
    // An arrow: the fields of its event and the state it starts from.
    says(
        &refused(
            crate::expand_command,
            &CARRYING.replace(
                "NotRequested => Requested { member, due }",
                "NotRequested(member) => Requested { member, due }",
            ),
        ),
        &["`member`", hidden],
    );
    // A decision: `command`, the state, and what a `match` in it binds.
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace("Open(order) =>\n", "Open(command) =>\n"),
        ),
        &[
            "`command` is the name `decide` gives the command it decides",
            "Give it a name of its own, as in `Open(order) => if command.payment == \
             Payment::Succeeded { Paid } else { Failed },`",
        ],
    );
    // A row of `policies`: the key of the aggregate and the fields of the event.
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "Collect::Collected { member, price }",
                "Collect::Collected { member: id, price }",
            ),
        ),
        &["a row reads a field of its event by the field's own name: write `member`"],
    );
    // A fact: the command's key, `command`, the aggregate a walk binds and the state of each arm.
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "Joined(joined) => joined.card",
                "Joined(member) => member.card",
            ),
        ),
        &["`member`", hidden],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "members.any(|member| match member {",
                "members.any(|id| match id {",
            ),
        ),
        &["`id`", hidden],
    );
    // A row of `waiting`: the key and the state.
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                "            Open => Payment(id: OrderId)",
                "            Open(id) => Payment(id: OrderId)",
            ),
        ),
        &["`id`", hidden],
    );
}

#[test]
fn a_name_written_twice_in_a_list_is_refused_at_the_second() {
    let twice = "is written twice in";
    let cases: [(Expand, String, &str); 13] = [
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "        Shop,\n    }\n    commands",
                "        Shop,\n        /// Shop.\n        Shop,\n    }\n    commands",
            ),
            "`Shop` is written twice in `actors`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "        Ship(OrderId), answered by nothing;\n",
                "        Ship(OrderId), answered by nothing;\n        /// Ship.\n        Ship(OrderId), answered by nothing;\n",
            ),
            "`Ship` is written twice in `requests`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "            Open => Payment(id: OrderId)",
                "            Paid => Payment(id: OrderId), asked by AskPayment(id);\n            /// Payment.\n            Open => Payment(id: OrderId)",
            ),
            "`Payment` is written twice in `waiting`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "internal Pack(id) creates parcels;",
                "internal Pack(id) creates parcels; internal Pack(id) creates parcels;",
            ),
            "`Pack` is written twice in `commands`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "sent by PaymentProvider,",
                "sent by PaymentProvider | PaymentProvider,",
            ),
            "`PaymentProvider` is written twice in `sent by` of `RecordPayment`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "RecordPayment::ClosedOnLastAttempt => nothing;",
                "RecordPayment::ClosedOnLastAttempt => nothing; RecordPayment::Paid => nothing;",
            ),
            "`RecordPayment::Paid` is written twice in `policies` of `Order`",
        ),
        (
            crate::expand_bounded_context,
            CONTEXT.replace(
                "invariants {\n",
                "invariants {\n        /// Always true.\n        paid_orders_are_packed: true\n            refuses { orders: {}, parcels: {} },\n",
            ),
            "`paid_orders_are_packed` is written twice in `invariants`",
        ),
        (
            crate::expand_bounded_context,
            HIRE.replace(
                "Some(Joined) => true,",
                "Some(Joined) => true, Some(Joined) => false,",
            ),
            "`Joined` is written twice in the arms of this `match`",
        ),
        (
            crate::expand_aggregate,
            AGGREGATE.replace(
                "        Closed,\n    }",
                "        Closed,\n        /// Paid.\n        Paid,\n    }",
            ),
            "`Paid` is written twice in the states of `Order`",
        ),
        (
            crate::expand_aggregate,
            AGGREGATE.replace(
                "handles: RecordPayment,",
                "handles: RecordPayment, RecordPayment,",
            ),
            "`RecordPayment` is written twice in `handles` of `Order`",
        ),
        (
            crate::expand_command,
            COMMAND.replace(
                "errors: none,",
                "errors { #[doc = \"Late.\"] Late, #[doc = \"Late.\"] Late, }",
            ),
            "`Late` is written twice in `errors` of `RecordPayment`",
        ),
        (
            crate::expand_value_objects,
            VALUE_OBJECTS.replace("const THREE = 3;", "const THREE = 3; const THREE = 4;"),
            "`THREE` is written twice in the constants and operations of `Attempts`",
        ),
        (
            crate::expand_value_objects,
            VALUE_OBJECTS.replace(
                "Payment { Succeeded, Failed }",
                "Payment { Succeeded, Failed, Succeeded }",
            ),
            "`Succeeded` is written twice in the variants of `Payment`",
        ),
    ];
    for (expand, text, message) in cases {
        says(&refused(expand, &text), &[message, twice]);
    }
}

/// A request says what answers it, always: external commands of the context, joined by `|` and
/// each named once, or `nothing`; and a row of `waiting` is not asked by a request nothing
/// answers. Each is refused at the author's text, with what to write.
#[test]
fn a_request_says_which_external_commands_answer_it_or_nothing() {
    let asks = "AskPayment(OrderId), answered by RecordPayment;";
    assert!(
        CONTEXT.contains(asks),
        "the shop's context holds its request"
    );
    let decided = "It is a decision, so it is always written";
    let cases: [(&str, &[&str]); 9] = [
        (
            "AskPayment(OrderId),",
            &[
                "say what answers `AskPayment`, after the types it holds: `, answered by RecordPayment;`, or `, answered by nothing;`",
                decided,
                "TellClosed(OrderId), answered by nothing;",
            ],
        ),
        (
            "AskPayment(OrderId);",
            &["say what answers `AskPayment`", decided],
        ),
        (
            "AskPayment(OrderId), answered RecordPayment;",
            &["say what answers `AskPayment`"],
        ),
        (
            "AskPayment(OrderId), answered by;",
            &["name the external commands that answer `AskPayment` after `answered by`"],
        ),
        (
            "AskPayment(OrderId), answered by RecordPayment | RecordPayment;",
            &[
                "`RecordPayment` is named twice after `answered by` of `AskPayment`: name each command that answers it once",
            ],
        ),
        (
            "AskPayment(OrderId), answered by RecordPayment, Pack;",
            &[
                "the commands that answer `AskPayment` are joined by `|`, as `sent by` joins its actors: `answered by RecordPayment | ..;`",
            ],
        ),
        (
            "AskPayment(OrderId), answered by RecordRefund;",
            &[
                "`RecordRefund` is not a command of `Shop`: `answered by` names the external commands that may answer `AskPayment`",
                "its one external command is `RecordPayment`, or write `answered by nothing`",
            ],
        ),
        (
            "AskPayment(OrderId), answered by Pack;",
            &[
                "`Pack` is an internal command of `Shop`, which only a reaction issues: an answer to `AskPayment` comes back from the outside, as an external command",
                "its one external command is `RecordPayment`",
            ],
        ),
        (
            "AskPayment(OrderId), answered by nothing;",
            &[
                "`AskPayment` is answered by nothing, and the row of `Payment` in `waiting` is asked by it",
                "a state cannot wait for what a request brings when nothing answers the request",
            ],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(asks, written),
            ),
            said,
        );
    }
    // Several commands, joined by `|`: the formula holds for each kind, and the code matches each.
    let several = HIRE.replace(
        "HandOver(BookingId), answered by nothing;",
        "HandOver(BookingId), answered by Collect | Settle;",
    );
    holds(
        &becomes(crate::expand_bounded_context, &several),
        &[
            "Request::HandOver(..) => (routed is Collect) || (routed is Settle)",
            "Request::HandOver(..) => matches!(*routed, External::Collect(..) | External::Settle(..))",
        ],
    );
}

/// A row of `waiting` that does not fit its form or its context is refused at the author's text,
/// with what to write; and a command that still says what its actor waits for is told where that
/// is said now.
#[test]
fn a_row_of_waiting_that_does_not_fit_is_refused_with_what_to_write() {
    let row = "Open => Payment(id: OrderId), asked by AskPayment(id);";
    assert!(CONTEXT.contains(row), "the shop's context holds its row");
    let group = "        Order(id) {\n            /// Payment.\n            ";
    assert!(
        CONTEXT.contains(group),
        "the shop's context holds its group"
    );
    let form = "A row of `waiting` names a state of `Order` that waits";
    let cases: [(&str, &[&str]); 9] = [
        (
            "Open Payment(id: OrderId), asked by AskPayment(id);",
            &[
                "write `=>` after the state that waits, then what an actor is told",
                form,
            ],
        ),
        (
            "Open => Payment(id), asked by AskPayment(id);",
            &[
                "write the type of each value `Payment` carries after it, as in `Payment(id: OrderId)`",
                form,
            ],
        ),
        (
            "Open => Payment(id: OrderId);",
            &[
                "say which requests bring what `Payment` waits for",
                "a timer is a request to the clock",
            ],
        ),
        (
            "Open => Payment(id: OrderId), asked by AskPayment(id)",
            &["end the row of `Payment` with `;`"],
        ),
        (
            "Open => Payment(id: u64), asked by AskPayment(id);",
            &["a value of the thing awaited `Payment` is of the bare type `u64`"],
        ),
        (
            "Open => Payment(id: OrderId), asked by AskPayment(id);\n            /// Again.\n            Open => Again(id: OrderId), asked by AskPayment(id);",
            &[
                "`Open` of `Order` waits for `Payment` already",
                "write one row for it, asked by every request",
            ],
        ),
        (
            "Open => Payment(id: OrderId), asked by AskRefund(id);",
            &[
                "`AskRefund` is not a request of `Shop`",
                "declare it there with a doc comment",
            ],
        ),
        (
            "Open => Payment(id: OrderId), asked by AskPayment(parcels);",
            &["the row of `Payment` reads the key and the state it binds, not the table `parcels`"],
        ),
        (
            "Open(order) => Payment(id: OrderId), asked by AskPayment(id);",
            &["`order`"],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(row, written),
            ),
            said,
        );
    }
    // The group names the aggregate with its key, by its name alone, as `policies` does.
    for (head, said) in [
        (
            "        Order {\n",
            "the rows of `Order` in `waiting` name its key, as `policies` does: `Order(id) { .. }`",
        ),
        (
            "        Order(id: OrderId) {\n",
            "the key of `Order` is bound by its name alone, `Order(id)`, as `policies` binds `Order(id)`",
        ),
        (
            "        Orders(id) {\n",
            "no table of `Shop` holds `Orders`: the rows of `waiting` stand under an aggregate a table holds by key, one of `Order`, `Parcel`",
        ),
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(
                    "        Order(id) {\n            /// Payment.",
                    &format!("{head}            /// Payment."),
                ),
            ),
            &[said],
        );
    }
    // A row stands under an aggregate a table holds by key, not an aggregate alone.
    says(
        &refused(
            crate::expand_bounded_context,
            &LEDGER.replace(
                "        Loan(id) {\n            /// Owing.\n            Outstanding(loan)",
                "        Book(id) {\n            /// Owing.\n            Outstanding(loan)",
            ),
        ),
        &["`Book` is an aggregate alone (`book` of `Lender`), under no key, and waits for nothing"],
    );
    // What an actor waits for is no field of a command.
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                "proved by lemma_paying,",
                "waits: nothing, proved by lemma_paying,",
            ),
        ),
        &[
            "a command does not say what its actor waits for: that is said once for each state, in `waiting`",
            "the actor of `RecordPayment` is told what the state of the aggregate it was sent to waits for",
            row,
        ],
    );
}

/// A row of states that wait for nothing tells the frame what a state no row names tells it: the
/// context becomes the same code. A doc comment, a binding, a missing `;` and a state another row
/// names already are refused at the row, with what to write.
#[test]
fn a_row_that_waits_for_nothing_tells_the_frame_nothing_and_is_refused_where_it_does_not_fit() {
    let row = "Open => Payment(id: OrderId), asked by AskPayment(id);\n        }\n";
    assert!(CONTEXT.contains(row), "the shop's context holds its row");
    let idle = |rows: &str| {
        CONTEXT.replacen(
            row,
            &format!("{row}        Parcel(id) {{\n            {rows}\n        }}\n"),
            1,
        )
    };
    assert_eq!(
        becomes(crate::expand_bounded_context, CONTEXT),
        becomes(crate::expand_bounded_context, &idle("Packed => nothing;")),
    );
    becomes(
        crate::expand_bounded_context,
        &idle("Packed | Shipped => nothing;"),
    );
    let cases: [(&str, &[&str]); 4] = [
        (
            "/// Packed.\n            Packed => nothing;",
            &[
                "a row that waits for nothing has no doc comment",
                "`//` comment",
            ],
        ),
        (
            "Packed => nothing",
            &["end the row with `;` after `nothing`, `Draft => nothing;`"],
        ),
        (
            "Packed(parcel) => nothing;",
            &["`Packed(parcel)` binds `parcel`, and nothing here reads it"],
        ),
        (
            "Packed => nothing;\n            Shipped | Packed => nothing;",
            &[
                "`Packed` of `Parcel` is named twice in `waiting`",
                "another row says already that it waits for nothing",
            ],
        ),
    ];
    for (rows, said) in cases {
        says(&refused(crate::expand_bounded_context, &idle(rows)), said);
    }
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replacen(
                row,
                "Open => Payment(id: OrderId), asked by AskPayment(id);\n            Open => nothing;\n        }\n",
                1,
            ),
        ),
        &["a row says it waits for `Payment`, and this one that it waits for nothing"],
    );
}

#[test]
fn scenario_proves_each_aggregate_of_given_keeps_the_invariant_of_its_state() {
    let out = becomes(crate::expand_scenario, SCENARIO);
    holds(
        &out,
        &[
            "pub proof fn given_is_steady() ensures <Shop as ::trustbelt_domain::context::BoundedContext>::steady(&Shop {",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Order::Open(OpenOrder { attempts: Attempts::THREE })));",
        ],
    );
}

#[test]
fn an_event_decided_in_a_state_it_has_no_arrow_from_is_refused_at_the_event() {
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace(
                "Paid | Closed => nothing,",
                "Paid => nothing, Closed => if command.payment == Payment::Succeeded { Paid } else { nothing },",
            ),
        ),
        &["`Paid` is decided in the state `Closed`, and has no arrow from it"],
    );
}

#[test]
fn aggregate_asserts_the_rank_falls_at_each_row_of_rank_and_transitions_are_transitive_at_each_state()
 {
    let out = becomes(crate::expand_aggregate, AGGREGATE);
    holds(
        &out,
        &[
            "proof fn advances(aggregate: Order, command: RecordPayment, event: RecordPaymentEvent) { match aggregate { Order::Open(_) => { assert(<Order as ::trustbelt_domain::process::Process>::rank(&<Order as ::trustbelt_domain::aggregate::Aggregate>::evolved(aggregate, <RecordPayment as ::trustbelt_domain::decider::Decider>::aggregate_event(event),),) < <Order as ::trustbelt_domain::process::Process>::rank(&aggregate)); }",
            "proof fn transition_is_transitive(self, middle: Self, last: Self) { match self { Order::Open(_) => { assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::transition(&self, &last)); }",
        ],
    );
}

#[test]
fn a_read_by_key_inside_a_walk_reads_the_unit_of_works_view_in_the_code() {
    let nested = HIRE.replace(
        "Joined(joined) => joined.card == command.card,",
        "Joined(joined) => joined.card == command.card && match members.get(id) { Some(NotJoined) | None => true, Some(Joined) => false },",
    );
    let out = becomes(crate::expand_bounded_context, &nested);
    holds(
        &out,
        &[
            // In `truthful`, the context.
            "if self.members.contains_key(id) { Some(self.members[id]) } else { None }",
            // In the conditions of `checks`, the context the unit of work shows.
            "if self.members@.contains_key(id) { Some(self.members@[id]) } else { None }",
            // In the code, the table.
            "match self.members.get(&id)",
        ],
    );
}

#[test]
fn the_arguments_of_a_request_and_the_key_of_a_command_issued_are_written_as_formula_and_as_code() {
    let out = becomes(
        crate::expand_bounded_context,
        &HIRE
            .replace("attempt Reward(member),", "attempt Reward(member.same()),")
            .replace("outside HandOver(id);", "outside HandOver(id.same());"),
    );
    holds(
        &out,
        &[
            "Then::Attempt(Internal::Reward(member.spec_same(), Reward))",
            "Then::Outside(Request::HandOver(id.spec_same()))",
            "Then::Attempt(Internal::Reward(member.same(), Reward))",
            "Then::Outside(Request::HandOver(id.same()))",
        ],
    );
}

/// The text with one line, exactly as written, taken out.
fn without_line(text: &str, line: &str) -> String {
    let removed = text.replacen(&format!("{line}\n"), "", 1);
    assert_ne!(removed, text, "the sample has no line `{line}`");
    removed
}

/// Everything the document names has a doc comment, and each block refuses one left out: the
/// message names the thing, says what to write and shows an example.
#[test]
fn each_block_refuses_a_thing_the_document_names_without_a_doc_comment() {
    let cases: Vec<(Expand, String, &str, &str)> = vec![
        (
            crate::expand_aggregate,
            without_line(AGGREGATE, "    /// An order."),
            "`aggregate!`: the aggregate `Order` has no doc comment",
            "/// An order. It is paid within three attempts, or closed.",
        ),
        (
            crate::expand_aggregate,
            without_line(AGGREGATE, "        /// Open."),
            "`aggregate!`: the state `Open` has no doc comment",
            "/// Waits for the member to accept the price until its due day.",
        ),
        (
            crate::expand_command,
            without_line(COMMAND, "    /// The payment provider's answer."),
            "`command!`: the command `RecordPayment` has no doc comment",
            "/// The payment provider's answer to one attempt to pay.",
        ),
        (
            crate::expand_command,
            without_line(COMMAND, "        /// Paid."),
            "`command!`: the event `Paid` has no doc comment",
            "/// The payment succeeded.",
        ),
        (
            crate::expand_command,
            COMMAND.replace("errors: none,", "errors { Late, }"),
            "`command!`: the error `Late` has no doc comment",
            "/// An order holds at least one line, and each line at least one of its item.",
        ),
        (
            crate::expand_bounded_context,
            without_line(CONTEXT, "    /// The shop."),
            "`bounded_context!`: the bounded context `Shop` has no doc comment",
            "/// The shop: every order and every parcel.",
        ),
        (
            crate::expand_bounded_context,
            without_line(CONTEXT, "        /// Payment provider."),
            "`bounded_context!`: the actor `PaymentProvider` has no doc comment",
            "/// Records the answer to each attempt to pay.",
        ),
        (
            crate::expand_bounded_context,
            without_line(CONTEXT, "        /// Ship."),
            "`bounded_context!`: the request `Ship` has no doc comment",
            "/// Say that the order is closed, unpaid.",
        ),
        (
            crate::expand_bounded_context,
            without_line(CONTEXT, "            /// Payment."),
            "`bounded_context!`: what is waited for, `Payment` has no doc comment",
            "/// An open order waits for a payment, which the provider was asked for.",
        ),
        (
            crate::expand_bounded_context,
            without_line(CONTEXT, "        /// Paid orders are packed."),
            "`bounded_context!`: the invariant `paid_orders_are_packed` has no doc comment",
            "/// The shop packs what is paid for and nothing else.",
        ),
        (
            crate::expand_scenario,
            without_line(SCENARIO, "    /// The payment succeeds."),
            "`scenario!`: the scenario `a_paid_order` has no doc comment",
            "/// The payment fails with attempts left: another payment is asked for.",
        ),
        (
            crate::expand_value_objects,
            without_line(VALUE_OBJECTS, "    /// How many attempts to pay are left."),
            "`value_objects!`: the value type `Attempts` has no doc comment",
            "/// How many attempts to pay are left.",
        ),
    ];
    for (expand, text, names, example) in cases {
        says(
            &refused(expand, &text),
            &[
                names,
                "`trustbelt document`, `DOMAIN.md`",
                "write above it what it is or what it does",
                example,
                "Nothing is by default",
            ],
        );
    }
}

/// An event with arrows from several states carries its doc comment on its first line; one on
/// a later line would be lost, and is refused.
#[test]
fn a_doc_comment_on_a_later_line_of_an_event_is_refused() {
    let text = FROM_FOUR_STATES.replace(
        "        Expired: Quoted(booking)",
        "        /// Expired, again.\n        Expired: Quoted(booking)",
    );
    says(
        &refused(crate::expand_command, &text),
        &["the event `Expired` has its doc comment on its first line"],
    );
}

/// The shop's context of `CONTEXT`, declared in one block and written in two parts: what it does
/// with an order and with a parcel.
const DECLARING: &str = r#"
    /// The shop.
    Shop {
        orders: Order by OrderId,
        parcels: Parcel by OrderId,
    }
    parts: crate::order::orders, crate::parcel::parcels,
    actors {
        /// Payment provider.
        PaymentProvider,
        /// Shop.
        Shop,
    }
    requests {
        /// Ask for a payment.
        AskPayment(OrderId), answered by RecordPayment;
        /// Ship.
        Ship(OrderId), answered by nothing;
    }
    invariants {
        /// Paid orders are packed.
        paid_orders_are_packed: forall |id: OrderId| parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)
            refuses { orders: { OrderId(1) => Order::Paid }, parcels: {} },
    }
"#;

const ORDERS: &str = r#"
    /// What the shop does with an order.
    part orders of Shop;
    commands {
        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,
            proved by lemma_paying,
            shown by a_paid_order;
    }
    waiting {
        Order(id) {
            /// Payment.
            Open => Payment(id: OrderId), asked by AskPayment(id);
        }
    }
    policies {
        Order(id) {
            RecordPayment::Paid => now Pack(id), outside Ship(id);
            RecordPayment::FailedWithAttemptsLeft => outside AskPayment(id);
            RecordPayment::ClosedOnLastAttempt => nothing;
        }
    }
"#;

const PARCELS: &str = r#"
    /// What the shop does with a parcel.
    part parcels of Shop;
    commands {
        internal Pack(id) creates parcels;
    }
    policies {
        Parcel(id) {
            Pack::Packed => nothing;
        }
    }
"#;

/// Why the gathered context is refused.
fn gathered_refused(gathered: TokenStream) -> String {
    match crate::expand_bounded_context(gathered) {
        Ok(_) => panic!("the gathered context is accepted"),
        Err(error) => error.to_string(),
    }
}

/// The context gathered from a declaring block and its parts, as the blocks hand it on.
fn gathered(declaring: &str, parts: &[&str]) -> TokenStream {
    let parts: Vec<TokenStream> = parts.iter().map(|part| tokens(part)).collect();
    crate::gathered(&tokens(declaring), &parts)
}

#[test]
fn a_context_gathered_from_its_parts_expands_to_what_it_expands_to_in_one_block() {
    let one = crate::expand_bounded_context(tokens(CONTEXT)).expect("one block expands");
    let parts = crate::expand_bounded_context(gathered(DECLARING, &[ORDERS, PARCELS]))
        .expect("the parts expand");
    assert_eq!(parts.to_string(), one.to_string());
}

/// `CONTEXT` with a second external command, `PlaceOrder`, whose one event issues nothing at
/// once, its row with `proved` before `shown by`.
fn with_place_order(proved: &str) -> String {
    let text = CONTEXT
        .replace(
            "        external RecordPayment(id)",
            &format!(
                "        external PlaceOrder(id) creates orders, sent by PaymentProvider, facts: none,{proved}\n            shown by an_order_is_placed;\n        external RecordPayment(id)"
            ),
        )
        .replace(
            "            RecordPayment::Paid =>",
            "            PlaceOrder::Placed => outside AskPayment(id);\n            RecordPayment::Paid =>",
        );
    assert!(
        text.contains("PlaceOrder::Placed"),
        "the sample takes `PlaceOrder`"
    );
    text
}

#[test]
fn one_step_writes_the_lemma_and_asserts_each_invariant_at_the_words() {
    let out = becomes(crate::expand_bounded_context, &with_place_order(""));
    holds(
        &out,
        &[
            // The lemma the block writes for a row without `proved by`, a function of the context,
            // called for its command; the one written by hand, for the other.
            "if let External::PlaceOrder(id, command) = routed { self.lemma_place_order_in_one_step(id, command); }",
            "if let External::RecordPayment(id, command) = routed { lemma_paying(self, id, command);",
            "proof fn lemma_place_order_in_one_step(self, id: OrderId, command: PlaceOrder)",
            // It reads the arm of its own command alone.
            "{ hide(<Shop as ::trustbelt_domain::context::BoundedContext>::step); broadcast use group_context; let routed = ::trustbelt_domain::context::Routed::<External, Internal>::External(External::PlaceOrder(id, command));",
            "requires <Shop as ::trustbelt_domain::context::BoundedContext>::sound(&self), <Shop as ::trustbelt_domain::context::BoundedContext>::truthful(&self, &External::PlaceOrder(id, command)),",
            "ensures ::trustbelt_domain::context::carried(self, ::trustbelt_domain::context::Routed::External(External::PlaceOrder(id, command))) matches Ok(done) ==> <Shop as ::trustbelt_domain::context::BoundedContext>::sound(&done.context),",
            // And that nothing after its step rejects it.
            "<Shop as ::trustbelt_domain::context::BoundedContext>::step(self, ::trustbelt_domain::context::Routed::External(External::PlaceOrder(id, command))) is Ok ==> ::trustbelt_domain::context::carried(self, ::trustbelt_domain::context::Routed::External(External::PlaceOrder(id, command))) is Ok,",
            // The frame's lemma of its step, each invariant of the context it leaves, and the
            // frame's lemma that a quiet command is its one step.
            "::trustbelt_domain::context::lemma_created_in::<OrderId, PlaceOrder, DomainEvent>(self.orders, id, command);",
            "let after = <Shop as ::trustbelt_domain::context::BoundedContext>::step(self, routed)->Ok_0.0;",
            "assert(<Shop as ::trustbelt_domain::context::BoundedContext>::step(self, routed) is Ok ==> paid_orders_are_packed(after));",
            "::trustbelt_domain::context::lemma_quiet_command::<Shop>(self, routed); }",
        ],
    );
}

#[test]
fn one_step_is_refused_for_a_command_that_issues_something_at_once() {
    let proved = "            proved by lemma_paying,\n";
    assert!(
        CONTEXT.contains(proved),
        "the sample proves `RecordPayment` by hand"
    );
    says(
        &refused(crate::expand_bounded_context, &CONTEXT.replace(proved, "")),
        &[
            "`RecordPayment` names no lemma that proves it keeps the invariants, and the block proves only a command whose events issue nothing at once (`outside`, `later` or `nothing`): in `policies`, `RecordPayment::Paid` issues `now Pack(..)` at once",
            "name it in the row of `RecordPayment`, before `shown by`: `, proved by lemma_record_payment_keeps_the_invariants`",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &with_place_order("\n            proved by one step,"),
        ),
        &[
            "the block writes the proof of the one step of every external command that names no lemma: delete `, proved by ..` from `PlaceOrder`",
        ],
    );
}

/// A row of `commands` writes its clauses once each, in their order; a fact only where the command
/// carries one, with a doc comment that says what it is, and a doc comment nowhere else; and its
/// key by its name alone.
#[test]
fn a_row_of_commands_says_each_thing_once_in_its_place() {
    let row = "external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n            proved by lemma_paying,\n            shown by a_paid_order;";
    assert!(CONTEXT.contains(row), "the sample holds the row");
    let order = "The row of an external command says, after its table and in this order, who sends it (`sent by`), what it says of other aggregates (`facts:`, a condition or `none`), the lemma written by hand that proves it where the block does not (`proved by`), and the scenario that shows it carried out (`shown by`)";
    for (written, said) in [
        (
            "external RecordPayment(id) on orders, sent by PaymentProvider, facts: none, shown by a_paid_order, proved by lemma_paying;",
            vec![
                "`proved by` stands out of its place in the row of `RecordPayment`, or is written twice",
                order,
            ],
        ),
        (
            "external RecordPayment(id) on orders, shown by a_paid_order, sent by PaymentProvider, facts: none, proved by lemma_paying;",
            vec![
                "`sent by` stands out of its place in the row of `RecordPayment`",
                order,
            ],
        ),
        (
            "external RecordPayment(id) on orders, proved by lemma_paying, shown by a_paid_order;",
            vec![
                "the external command `RecordPayment` says who may send it after its table: `, sent by PaymentProvider`",
            ],
        ),
        (
            "external RecordPayment(id) on orders, sent by PaymentProvider, proved by lemma_paying, shown by a_paid_order;",
            vec![
                "the external command `RecordPayment` does not say what it says of other aggregates: after who sends it, write its fact, a condition over the command and the tables that the unit of work checks before any decision",
                "or `, facts: none` where it says nothing of them. Nothing else finds a fact left out: Verus finds one only where an invariant of the context states the rule",
                order,
            ],
        ),
        (
            "/// A fact.\n        external RecordPayment(id) on orders, sent by PaymentProvider, facts: orders.at(id) is Open, proved by lemma_paying, shown by a_paid_order;",
            vec![
                "a fact does not read a table with `has` and `at`, as an invariant does: a fact reads a table in one of three ways",
            ],
        ),
        (
            "external RecordPayment(id: OrderId) on orders, sent by PaymentProvider, proved by lemma_paying, shown by a_paid_order;",
            vec![
                "the key of `RecordPayment` is bound by its name alone, `RecordPayment(id)`, as `policies` binds `Order(id)`: its type stands in the table, `orders: Order by OrderId`, which says it once",
            ],
        ),
        (
            "/// Record a payment.\n        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none, proved by lemma_paying, shown by a_paid_order;",
            vec![
                "a row of `commands` has a doc comment only where it states a fact, and says what the fact is: the doc comment of `command!` for `RecordPayment` is the one text of the command",
            ],
        ),
        (
            "external RecordPayment(id) on orders, sent by PaymentProvider, facts: orders.any(|order| match order { Open => true, Paid | Closed => false }), proved by lemma_paying, shown by a_paid_order;",
            vec![
                "`RecordPayment` carries a fact, and its row has no doc comment: a reader needs a true sentence that says what the fact is, above the row",
            ],
        ),
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(row, written),
            ),
            &said,
        );
    }
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace(
                "internal Pack(id) creates parcels;",
                "internal Pack(id) creates parcels, shown by a_paid_order;",
            ),
        ),
        &[
            "`Pack` is an internal command: only a reaction issues it, so no actor sends it, it carries no fact, its proof is that of the command that leads to it, and no scenario starts with it",
        ],
    );
}

#[test]
fn a_part_becomes_the_macro_that_carries_it_and_the_declaring_block_calls_the_first() {
    let part = becomes(crate::expand_bounded_context, ORDERS);
    holds(
        &part,
        &[
            // With a part left to visit, the macro calls the next part's macro itself, one
            // expansion deeper; with none, the block.
            "#[doc(hidden)] macro_rules! __part_orders_of_shop { (@gathered [$next:path $(, $rest:path)*] $($gathered:tt)*) => { $next! { @gathered [$($rest),*] $($gathered)* { #[doc = \" What the shop does with an order.\"] part orders of Shop;",
            "($($gathered:tt)*) => { ::trustbelt_macros::bounded_context! { $($gathered)* { #[doc = \" What the shop does with an order.\"] part orders of Shop;",
            "#[doc(hidden)] pub(crate) use __part_orders_of_shop;",
        ],
    );
    let declaring = becomes(crate::expand_bounded_context, DECLARING);
    assert!(
        declaring.starts_with(
            "crate::order::__part_orders_of_shop!{@gathered[crate::parcel::__part_parcels_of_shop]{"
        ),
        "{declaring}"
    );
    // The macro of a part hands on what it was given and the part; the next part's is called.
    let visited = TokenStream::from_iter(
        tokens("@gathered [crate::parcel::__part_parcels_of_shop]")
            .into_iter()
            .chain(tokens(&format!("{{ {DECLARING} }} {{ {ORDERS} }}"))),
    );
    let next = crate::expand_bounded_context(visited)
        .expect("the next part is called")
        .to_string()
        .replace(' ', "");
    assert!(
        next.starts_with("crate::parcel::__part_parcels_of_shop!{@gathered[]{"),
        "{next}"
    );
}

#[test]
fn context_takes_none_for_each_field_it_holds_nothing_in() {
    let out = becomes(
        crate::expand_bounded_context,
        &CONTEXT.replace(
            "    requests {\n        /// Ask for a payment.\n        AskPayment(OrderId), answered by RecordPayment;\n        /// Ship.\n        Ship(OrderId), answered by nothing;\n    }\n",
            "    requests: none,\n",
        )
        .replace(
            "    waiting {\n        Order(id) {\n            /// Payment.\n            Open => Payment(id: OrderId), asked by AskPayment(id);\n        }\n    }\n",
            "    waiting: none,\n",
        )
        .replace(", outside Ship(id)", "")
        .replace("outside AskPayment(id)", "nothing"),
    );
    holds(&out, &["pub struct Request;", "pub struct Awaited;"]);
}

#[test]
fn a_declaring_block_with_parts_none_and_a_path_not_from_the_crate_are_refused() {
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace("    actors {", "    parts: none,\n    actors {"),
        ),
        &[
            "`parts: none` protects nothing: a context written in this block alone writes no `parts`, and a part that no `parts` names is refused; delete `parts: none,`",
        ],
    );
    for path in [
        "orders",
        "self::order::orders",
        "crate::orders::super::orders",
        "crate",
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &DECLARING.replace("crate::order::orders", path),
            ),
            &[
                &format!("`{path}` is not the path of a part"),
                "`crate::<module path>::<part name>`",
                "parts: crate::application::context::applications, crate::loan::context::loans,",
            ],
        );
    }
    says(
        &refused(
            crate::expand_bounded_context,
            &DECLARING.replace("parts: crate::order::orders,", "parts: 7,"),
        ),
        &["a part is named in `parts` by the path of the module that holds it"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &DECLARING.replace("crate::parcel::parcels", "crate::parcel::orders"),
        ),
        &["`orders` is written twice in `parts`"],
    );
}

/// A context is gathered from at most `MOST_PARTS` parts: one more is refused at its path in
/// `parts`, with what to write instead, before rustc meets its limit of expansions inside the
/// parts' macros; as many is gathered, the first part's macro called with the rest to visit.
#[test]
fn context_refuses_more_parts_than_rustc_gathers_and_says_to_join_them() {
    let most = crate::bounded_context::MOST_PARTS;
    let with = |count: usize| {
        let paths: Vec<String> = (1..=count)
            .map(|n| format!("crate::part{n}::piece{n}"))
            .collect();
        DECLARING.replace(
            "parts: crate::order::orders, crate::parcel::parcels,",
            &format!("parts: {},", paths.join(", ")),
        )
    };
    let gathering = crate::expand_bounded_context(tokens(&with(most)))
        .expect("as many parts as the context takes are gathered")
        .to_string();
    assert!(gathering.contains("__part_piece1_of_shop"), "{gathering}");
    let refusal = refused(crate::expand_bounded_context, &with(most + 1));
    says(
        &refusal,
        &[
            &format!(
                "`Shop` names {} parts, and a context is gathered from at most {most}",
                most + 1
            ),
            "stops 128 deep",
            "Write fewer parts: a part holds the rows of as many commands and aggregates as you put in it",
        ],
    );
}

/// A part, and the block that declares a context in parts, write only the fields they hold
/// something in; a field no block holds anything in is written `<field>: none` once, in the
/// declaring block, and a field left out everywhere is refused there with its name.
#[test]
fn a_context_in_parts_says_each_field_once() {
    says(
        &refused(
            crate::expand_bounded_context,
            &PARCELS.replace("    policies {", "    requests: none,\n    policies {"),
        ),
        &[
            "`requests: none` in the part `parcels` says nothing: a part writes only the fields it holds something in; delete it",
            "the block that declares `Shop` says so once, `requests: none,`",
        ],
    );
    let pack = "    commands {\n        internal Pack(id) creates parcels;\n    }\n";
    assert!(PARCELS.contains(pack), "the part holds its command");
    let swapped = PARCELS.replace(pack, "") + pack;
    says(
        &refused(crate::expand_bounded_context, &swapped),
        &[
            "`bounded_context!` for `part parcels of Shop` has nothing after its last field; the fields are, in this order: `commands`, `requests`, `waiting`, `policies`, `invariants`",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &PARCELS.replace("part parcels of Shop;", "part parcels of Shop"),
        ),
        &["write `;` after the head of a part: `part parcels of Shop;`"],
    );
    // In the declaring block: `none` where a part holds something, and a field nobody writes.
    let refused_gathered =
        |declaring: &str| gathered_refused(gathered(declaring, &[ORDERS, PARCELS]));
    says(
        &refused_gathered(
            &DECLARING.replace("    invariants {", "    waiting: none,\n    invariants {"),
        ),
        &[
            "`waiting: none` says that no block of `Shop` holds anything in `waiting`, and the part `orders` does: delete `waiting: none,`",
        ],
    );
    let invariants = &DECLARING[DECLARING
        .find("    invariants {")
        .expect("the sample has invariants")..];
    says(
        &refused_gathered(&DECLARING.replace(invariants, "")),
        &[
            "no block of `Shop` writes `invariants`, which holds the invariants that hold across the aggregates",
            "write `invariants: none,` here",
        ],
    );
    // Written once, `none` is accepted.
    let out = crate::expand_bounded_context(gathered(
        &DECLARING.replace(invariants, "    invariants: none,\n"),
        &[ORDERS, PARCELS],
    ))
    .expect("`invariants: none` in the declaring block");
    assert!(!out.to_string().contains("ShopInvariant"));
}

#[test]
fn a_part_with_a_field_only_the_declaring_block_has_is_refused() {
    says(
        &refused(
            crate::expand_bounded_context,
            &PARCELS.replace(
                "part parcels of Shop;",
                "part parcels of Shop { parcels: Parcel by OrderId, }",
            ),
        ),
        &[
            "the part `parcels` has no tables: the tables of `Shop` are written once, in the block that declares it",
            "part orders of Shop;",
            "each field the part holds something in",
        ],
    );
    for (field, written) in [
        ("parts", "    parts: crate::a::b,\n"),
        (
            "actors",
            "    actors {\n        /// Shop.\n        Shop,\n    }\n",
        ),
    ] {
        says(
            &refused(
                crate::expand_bounded_context,
                &PARCELS.replace("    commands {", &format!("{written}    commands {{")),
            ),
            &[
                &format!(
                    "`{field}` is written once, in the block that declares `Shop`, and not in a part"
                ),
                "the part `parcels` holds `commands`, `requests`, `waiting`, `policies` and `invariants`, in this order, each only where it holds something",
            ],
        );
    }
    says(
        &refused(
            crate::expand_bounded_context,
            &format!("{PARCELS}    broken: none,\n"),
        ),
        &[
            "`bounded_context!` has no field `broken`",
            "each invariant gives the context it refuses after its formula",
        ],
    );
}

#[test]
fn a_part_without_a_doc_comment_is_refused() {
    says(
        &refused(
            crate::expand_bounded_context,
            &without(PARCELS, "/// What the shop does with a parcel."),
        ),
        &[
            "`bounded_context!`: the part `parcels` has no doc comment",
            "part loans of Lender;",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &PARCELS.replace(
                "        internal Pack(id)",
                "        /// Pack.\n        internal Pack(id)",
            ),
        ),
        &["a row of `commands` has a doc comment only where it states a fact"],
    );
}

#[test]
fn a_part_gathered_into_a_context_it_is_not_of_or_out_of_its_place_is_refused() {
    let elsewhere = PARCELS.replace("part parcels of Shop;", "part parcels of Hire;");
    says(
        &gathered_refused(gathered(DECLARING, &[ORDERS, &elsewhere])),
        &[
            "the part `parcels` is `of Hire`, and it is gathered into `Shop`",
            "write `part parcels of Shop;`",
        ],
    );
    says(
        &gathered_refused(gathered(DECLARING, &[PARCELS, ORDERS])),
        &["the part gathered here is `parcels`, and `parts` of `Shop` names `orders` in its place"],
    );
    says(
        &gathered_refused(gathered(DECLARING, &[ORDERS])),
        &["`parts` of `Shop` names the part `parcels`, and it is not gathered here"],
    );
    says(
        &gathered_refused(gathered(CONTEXT, &[PARCELS])),
        &["the part `parcels` is gathered into `Shop`, and `parts` of `Shop` does not name it"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            "@gathered [crate::a::b] Shop",
        ),
        &["`@gathered [..] { .. }` is the form the blocks write"],
    );
}

/// Where the error points is held by the tool's test
/// `a_finding_in_a_part_is_reported_in_its_file_at_its_line`, which reads lines: this crate's
/// tests have no place of a token.
#[test]
fn a_name_written_twice_across_two_parts_is_refused() {
    let second = PARCELS.replace(
        "internal Pack(id) creates parcels;",
        "internal Pack(id) creates parcels;\n        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none, shown by a_paid_order;",
    );
    let error = crate::expand_bounded_context(gathered(DECLARING, &[ORDERS, &second]))
        .expect_err("a command written twice is refused");
    says(
        &error.to_string(),
        &["`RecordPayment` is written twice in `commands`"],
    );
}

#[test]
fn what_a_block_is_and_the_shape_of_a_part() {
    match crate::context_block(tokens(DECLARING)).expect("a declaring block") {
        crate::ContextBlock::Declaring { name, parts } => {
            assert_eq!(name, "Shop");
            let named: Vec<(Vec<String>, String)> = parts
                .iter()
                .map(|p| {
                    (
                        p.module.iter().map(|m| m.to_string()).collect(),
                        p.name.to_string(),
                    )
                })
                .collect();
            assert_eq!(
                named,
                [
                    (vec!["order".to_string()], "orders".to_string()),
                    (vec!["parcel".to_string()], "parcels".to_string()),
                ]
            );
        }
        crate::ContextBlock::Part { .. }
        | crate::ContextBlock::Gathered
        | crate::ContextBlock::Tie { .. }
        | crate::ContextBlock::Joins { .. } => {
            panic!("a declaring block")
        }
    }
    match crate::context_block(tokens(CONTEXT)).expect("a block in one place") {
        crate::ContextBlock::Declaring { parts, .. } => assert!(parts.is_empty()),
        crate::ContextBlock::Part { .. }
        | crate::ContextBlock::Gathered
        | crate::ContextBlock::Tie { .. }
        | crate::ContextBlock::Joins { .. } => {
            panic!("a declaring block")
        }
    }
    match crate::context_block(tokens(PARCELS)).expect("a part") {
        crate::ContextBlock::Part { name, of } => {
            assert_eq!(
                (name.to_string(), of.to_string()),
                ("parcels".into(), "Shop".into())
            )
        }
        crate::ContextBlock::Declaring { .. }
        | crate::ContextBlock::Gathered
        | crate::ContextBlock::Tie { .. }
        | crate::ContextBlock::Joins { .. } => panic!("a part"),
    }
    assert!(matches!(
        crate::context_block(gathered(DECLARING, &[ORDERS, PARCELS])),
        Ok(crate::ContextBlock::Gathered)
    ));
    says(
        &crate::context_block(tokens(
            &CONTEXT.replace("    actors {", "    parts: none,\n    actors {"),
        ))
        .err()
        .expect("refused")
        .to_string(),
        &["`parts: none` protects nothing"],
    );
    let names = |idents: &[proc_macro2::Ident]| -> Vec<String> {
        idents.iter().map(|i| i.to_string()).collect()
    };
    let Ok(Some(crate::Shape::BoundedContext(part))) =
        crate::shape("bounded_context", tokens(ORDERS))
    else {
        panic!("the shape of a part");
    };
    assert_eq!(part.name, "Shop");
    assert!(part.held.is_empty());
    assert_eq!(
        part.commands
            .iter()
            .map(|(c, internal)| (c.to_string(), *internal))
            .collect::<Vec<_>>(),
        [("RecordPayment".to_string(), false)]
    );
    assert_eq!(names(&part.issued), ["Pack"]);
    // Each row of `policies`, with the head of each thing it issues, none for `nothing`.
    assert_eq!(
        part.rows
            .iter()
            .map(|row| (
                format!(
                    "{}({}) {}::{}",
                    row.aggregate,
                    row.key
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_default(),
                    row.command,
                    row.event
                ),
                row.issues.clone()
            ))
            .collect::<Vec<_>>(),
        [
            (
                "Order(id) RecordPayment::Paid".to_string(),
                vec![
                    "now Pack(..) { .. }".to_string(),
                    "outside Ship(..)".to_string()
                ]
            ),
            (
                "Order(id) RecordPayment::FailedWithAttemptsLeft".to_string(),
                vec!["outside AskPayment(..)".to_string()]
            ),
            (
                "Order(id) RecordPayment::ClosedOnLastAttempt".to_string(),
                Vec::new()
            ),
        ]
    );
    let Ok(Some(crate::Shape::BoundedContext(whole))) =
        crate::shape("bounded_context", gathered(DECLARING, &[ORDERS, PARCELS]))
    else {
        panic!("the shape of the gathered context");
    };
    let Ok(Some(crate::Shape::BoundedContext(one))) =
        crate::shape("bounded_context", tokens(CONTEXT))
    else {
        panic!("the shape of the context in one block");
    };
    assert_eq!(names(&whole.held), names(&one.held));
    assert_eq!(
        whole
            .commands
            .iter()
            .map(|(c, _)| c.to_string())
            .collect::<Vec<_>>(),
        ["RecordPayment", "Pack"]
    );
    assert_eq!(names(&whole.issued), names(&one.issued));
}

/// The names a block writes beside the author's text are of two kinds. Those the author's text
/// reads (`command` in `decide` and in a fact, and what the author binds) are refused as the name
/// of a binding that would hide them. Those it does not read are the block's own, made at the
/// macro's site, which an author's name spelled the same neither reads nor hides: that is a matter
/// of the compiler's hygiene, which only a build shows, so the test
/// `the_names_a_block_writes_are_out_of_the_authors_reach` of the tool builds and proves a copy of
/// the shop that spells its names so. Here: the names the author's text may not take, each refused
/// at the author's token with what to write instead.
#[test]
fn a_name_the_block_reads_or_verus_compares_by_its_spelling_is_refused_as_the_authors() {
    // A walk of a fact that binds `command` would hide the command the fact reads.
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                "members.any(|member| match member {",
                "members.any(|command| match command {",
            ),
        ),
        &[
            "`command` is bound here where a `command` is already seen: in `decide` and in a \
             fact it is the name the block gives the command",
            "`members.any(|member| ..)`",
        ],
    );
    // The key of an external command: `command` would hide the command its fact reads, and Verus
    // refuses `truthful`, the name of what the code that checks the fact gives, as a parameter.
    for name in ["command", "truthful"] {
        says(
            &refused(
                crate::expand_bounded_context,
                &HIRE.replace("external Join(id)", &format!("external Join({name})")),
            ),
            &[
                &format!("the key of `Join` is named `{name}`"),
                "name the key for what it is",
                "`external Join(id) on orders, ..`",
            ],
        );
    }
    // A parameter of an operation named `out`, the name of what its code gives, which Verus
    // refuses as a parameter.
    says(
        &refused(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace(
                "fn up_to_three(self, other: Attempts) -> bool { other <= THREE - self }",
                "fn up_to_three(self, out: Attempts) -> bool { out <= THREE - self }",
            ),
        ),
        &[
            "a parameter of `up_to_three` is named `out`",
            "ensures out == self.spec_up_to_three(..)",
            "`fn up_to_three(self, other: Attempts) -> ..`",
        ],
    );
}

/// `self` and `Self` stand, in what a block writes, for what the block holds: the aggregate in an
/// invariant, the context in a fact, the command in `decide`. No block but `value_objects!`, whose
/// operations read `self` as their number, takes them from the author, in one block or in a part,
/// and each says what its text reads instead.
#[test]
fn self_is_refused_in_every_block_but_value_objects() {
    let cases: [(Expand, String, &str, &str); 5] = [
        (
            crate::expand_aggregate,
            AGGREGATE.replace(
                "invariant attempts.at_least_one()",
                "invariant self.attempts.at_least_one()",
            ),
            "self",
            "`aggregate!`",
        ),
        (
            crate::expand_command,
            COMMAND.replace(
                "else if order.attempts.more_than_one()",
                "else if Self::more_than_one(order)",
            ),
            "Self",
            "`command!`",
        ),
        (
            crate::expand_bounded_context,
            HIRE.replace(
                "Joined(joined) => joined.card == command.card",
                "Joined(joined) => joined.card == self.card",
            ),
            "self",
            "`bounded_context!`",
        ),
        (
            crate::expand_bounded_context,
            ORDERS.replace(
                "Open => Payment(id: OrderId)",
                "Open => Payment(self.id: OrderId)",
            ),
            "self",
            "`bounded_context!`",
        ),
        (
            crate::expand_scenario,
            SCENARIO.replace(
                "{ payment: Payment::Succeeded }",
                "{ payment: self.payment }",
            ),
            "self",
            "`scenario!`",
        ),
    ];
    for (expand, text, name, block) in cases {
        says(
            &refused(expand, &text),
            &[
                &format!("`{name}` names nothing of yours in {block}"),
                "the block writes the functions your text stands in",
            ],
        );
    }
    // A part named from the current module is a path, and is refused as a path.
    says(
        &refused(
            crate::expand_bounded_context,
            &DECLARING.replace("crate::order::orders,", "self::order::orders,"),
        ),
        &["is not the path of a part"],
    );
}

// What the author writes in each field stands in the function the field becomes, as formula and
// as code where the block writes both. Each sample below writes a text of its own in every place
// a block takes a condition, a value or a decision, named for that place (`invariant_of_open`,
// `Money::OWED_FOR_TOO_MUCH`), and each test asserts that the text stands in that function: a
// macro that wrote `true` there, nothing, or the text of another field fails it. A field that an
// earlier test holds in its function already is named in the test's doc comment and not asserted
// again.

/// The function of `out` whose signature starts with `signature`, from the signature to the end of
/// its body. The signature is written once in `out`; the body is the first block at the depth of
/// the signature, so a `requires` or an `ensures` before it is part of the function.
fn function<'a>(out: &'a str, signature: &str) -> &'a str {
    let signature = signature.replace(' ', "").replace("::vstd::prelude::", "");
    let starts: Vec<usize> = out.match_indices(&signature).map(|(at, _)| at).collect();
    let [start] = starts.as_slice() else {
        panic!(
            "`{signature}` is written {} times, not once, in: {out}",
            starts.len()
        );
    };
    let mut depth = 0usize;
    let mut body = false;
    for (offset, character) in out[*start..].char_indices() {
        match character {
            '{' if depth == 0 => {
                body = true;
                depth += 1;
            }
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth = depth
                    .checked_sub(1)
                    .unwrap_or_else(|| panic!("`{signature}` closes more than it opens: {out}"));
                if body && depth == 0 {
                    return &out[*start..*start + offset + 1];
                }
            }
            _ => {}
        }
    }
    panic!("`{signature}` has no body in: {out}");
}

/// Each part stands in the function of `out` whose signature starts with `signature`.
fn holds_in(out: &str, signature: &str, parts: &[&str]) {
    let written = function(out, signature);
    for part in parts {
        let part = without_docs(&part.replace(' ', "").replace("::vstd::prelude::", ""));
        assert!(
            written.contains(&part),
            "`{part}` is not in `{signature}`: {written}"
        );
    }
}

/// An operation that gives its own number, and one that reads another number of the block, each
/// in its formula and its code. `value_objects_writes_each_operation_as_a_formula_and_as_code_proved_equal`
/// holds a constant (`THREE`), an operation that gives `bool` in its formula and its code, and a
/// measure, which is a formula alone, each in its own item.
#[test]
fn value_objects_writes_the_body_of_each_operation_in_its_formula_and_its_code() {
    let out = becomes(
        crate::expand_value_objects,
        r#"
        /// A score.
        Score(u16) {
            fn lowered(self) -> Score { if self > 43 { self - 47 } else { self } }
            fn raised_by(self, step: Step) -> Score { if step <= 53 - self { self + step } else { self } }
        }
        /// A step.
        Step(u8);
        "#,
    );
    holds_in(
        &out,
        "pub open spec fn spec_lowered(self) -> Score",
        &[
            "Score((if (self.0 as int) > 43 { (self.0 as int) - 47 } else { (self.0 as int) }) as u16)",
        ],
    );
    holds_in(
        &out,
        "pub fn lowered(self) -> (out: Score)",
        &[
            "ensures out == self.spec_lowered(),",
            "Score(if self.0 > 43 { { assert((u16::MIN as int) <= (self.0 - 47) && (self.0 - 47) <= (u16::MAX as int)); self.0 - 47 } } else { self.0 })",
        ],
    );
    holds_in(
        &out,
        "pub open spec fn spec_raised_by(self, step: Step) -> Score",
        &[
            "Score((if (step.0 as int) <= 53 - (self.0 as int) { (self.0 as int) + (step.0 as int) } else { (self.0 as int) }) as u16)",
        ],
    );
    holds_in(
        &out,
        "pub fn raised_by(self, step: Step) -> (out: Score)",
        &[
            "ensures out == self.spec_raised_by(step),",
            "Score(if (step.0 as u16) <= 53 - self.0 { { assert((u16::MIN as int) <= (self.0 + (step.0 as u16)) && (self.0 + (step.0 as u16)) <= (u16::MAX as int)); self.0 + (step.0 as u16) } } else { self.0 })",
        ],
    );
}

/// The code of an operation asserts, at each `+`, `-` or `*` it gives directly, with a message of
/// its own, that the result stays inside the integer the number holds: the whole body, and the
/// result of a branch; arithmetic in a condition is left to Verus.
#[test]
fn value_objects_tells_where_an_operation_can_leave_its_integer() {
    let out = told(
        crate::expand_value_objects,
        r#"
        /// How many attempts to pay are left.
        Attempts(u8) {
            const ONE = 1;
            const MOST = 9;
            fn one_fewer(self) -> Attempts { self - ONE }
            fn times(self, other: Steps) -> Attempts { if other <= MOST - self { self * other } else { MOST } }
        }
        /// Steps.
        Steps(u16);
        "#,
    );
    told_before(
        &out,
        "pub fn one_fewer(self) -> (out: Attempts)",
        "`one_fewer` of `Attempts` can leave the `u8` it holds here: for some value it is given, `self - ONE` is a number a `u8` does not hold, and an operation's code counts in that integer; write the case at the edge, as the shop's `Attempts` does: `if self > NONE { self - ONE } else { self }`",
        "assert((u8::MIN as int) <= (self.0 - Attempts::ONE.0) && (self.0 - Attempts::ONE.0) <= (u8::MAX as int));",
    );
    told_before(
        &out,
        "pub fn times(self, other: Steps) -> (out: Attempts)",
        "`times` of `Attempts` can leave the `u8` it holds here: for some value it is given, `self * other` is a number a `u8` does not hold",
        "assert((u8::MIN as int) <= (self.0 * (other.0 as u8)) && (self.0 * (other.0 as u8)) <= (u8::MAX as int));",
    );
    let times = function(&out, "pub fn times(self, other: Steps) -> (out: Attempts)");
    assert_eq!(times.matches("assert(").count(), 1, "{times}");
}

/// An aggregate whose every place holds a text named for it.
const MARKED_AGGREGATE: &str = r#"
    /// A loan.
    Loan {
        /// Open.
        Open { owed: Money } invariant owed.invariant_of_open() refuses { owed: Money::BROKEN_OPEN },
        /// Settled.
        Settled { paid: Money } invariant paid.invariant_of_settled() refuses { paid: Money::BROKEN_SETTLED },
        /// Written off.
        WrittenOff,
    }
    handles: Repay,
    initial: Open { owed: Money::INITIAL.value_of_initial() },
    terminal: WrittenOff,
    steps left {
        Open(loan) => loan.owed.rank_of_open() + 7,
        Settled(settled) => settled.paid.rank_of_settled(),
    }
    may become {
        Open(before) => itself(after): after.owed.kept_from_open_to_open(before.owed),
        Open(before) => Settled(settled): settled.paid.kept_from_open_to_settled(before.owed),
        Open => WrittenOff,
        Settled(before) => itself(after): after.paid.kept_from_settled_to_settled(before.paid),
    }
"#;

/// The invariant of each state in `consistent`, `initial` as the formula `initial` and as the code
/// `new`, `terminal` in `terminal`, each row of `steps left` in `rank` (0 in a terminal state), the
/// condition of each row of `may become` in `transition` (a row without one is `true`, a way no row
/// names is `false`, and a terminal state becomes only itself, as it is),
/// the invariant of each state alone in `keeps` and its value in `refused_example`; and the same of an aggregate of one state, whose `initial`
/// `aggregate_of_one_state_is_a_struct_whose_state_is_written_with_its_name` holds in its formula.
#[test]
fn aggregate_writes_each_invariant_value_and_condition_in_the_function_it_belongs_to() {
    let out = becomes(crate::expand_aggregate, MARKED_AGGREGATE);
    holds_in(
        &out,
        "open spec fn consistent(&self) -> bool",
        &[
            "match *self { Loan::Open(OpenLoan { owed }) => owed.spec_invariant_of_open(), Loan::Settled(SettledLoan { paid }) => paid.spec_invariant_of_settled(), Loan::WrittenOff => true, }",
        ],
    );
    holds_in(
        &out,
        "open spec fn initial() -> Self",
        &["{ Loan::Open(OpenLoan { owed: Money::INITIAL.spec_value_of_initial() }) }"],
    );
    holds_in(
        &out,
        "fn new() -> (aggregate: Self)",
        &["{ Loan::Open(OpenLoan { owed: Money::INITIAL.value_of_initial() }) }"],
    );
    holds_in(
        &out,
        "open spec fn terminal(&self) -> bool",
        &[
            "match *self { Loan::Open(_) => false, Loan::Settled(_) => false, Loan::WrittenOff => true, }",
        ],
    );
    holds_in(
        &out,
        "open spec fn rank(&self) -> nat",
        &[
            "match *self { Loan::Open(loan) => loan.owed.spec_rank_of_open() + 7, Loan::Settled(settled) => settled.paid.spec_rank_of_settled(), Loan::WrittenOff => 0, }",
        ],
    );
    holds_in(
        &out,
        "open spec fn transition(&self, after_aggregate: &Self) -> bool",
        &[
            "Loan::Open(before) => match *after_aggregate { Loan::Open(after) => after.owed.spec_kept_from_open_to_open(before.owed), Loan::Settled(settled) => settled.paid.spec_kept_from_open_to_settled(before.owed), Loan::WrittenOff { .. } => true, },",
            "Loan::Settled(before) => match *after_aggregate { Loan::Open(_) => false, Loan::Settled(after) => after.paid.spec_kept_from_settled_to_settled(before.paid), Loan::WrittenOff => false, },",
            "Loan::WrittenOff => *after_aggregate == *self,",
        ],
    );
    holds_in(
        &out,
        "open spec fn keeps(&self, invariant: LoanInvariant) -> bool",
        &[
            "LoanInvariant::Open => match *self { Loan::Open(OpenLoan { owed }) => owed.spec_invariant_of_open(), Loan::Settled(_) => true, Loan::WrittenOff => true, },",
            "LoanInvariant::Settled => match *self { Loan::Open(_) => true, Loan::Settled(SettledLoan { paid }) => paid.spec_invariant_of_settled(), Loan::WrittenOff => true, },",
        ],
    );
    holds_in(
        &out,
        "open spec fn refused_example(invariant: LoanInvariant) -> Option<Self>",
        &[
            "LoanInvariant::Open => Some(Loan::Open(OpenLoan { owed: Money::BROKEN_OPEN })),",
            "LoanInvariant::Settled => Some(Loan::Settled(SettledLoan { paid: Money::BROKEN_SETTLED })),",
        ],
    );

    let one = becomes(crate::expand_aggregate, ONE_STATE);
    holds_in(
        &one,
        "open spec fn consistent(&self) -> bool",
        &["match *self { Till { takings } => takings.spec_at_most(Money::LIMIT), }"],
    );
    holds_in(
        &one,
        "fn new() -> (aggregate: Self)",
        &["{ Till { takings: Money::ZERO } }"],
    );
    holds_in(
        &one,
        "open spec fn transition(&self, after_aggregate: &Self) -> bool",
        &[
            "match *self { before @ Till { .. } => match *after_aggregate { after @ Till { .. } => before.takings.spec_at_most(after.takings), }, }",
        ],
    );
    holds_in(
        &one,
        "open spec fn refused_example(invariant: TillInvariant) -> Option<Self>",
        &["{ match invariant { TillInvariant::Till => Some(Till { takings: Money(2000000) }), } }"],
    );
}

/// A command whose every place holds a text named for it: an event with arrows from two states,
/// an `if`, an `else if` and a `match` in a decision, two errors, and states decided together.
const MARKED_COMMAND: &str = r#"
    /// A repayment.
    Repay { amount: Money } changes Loan;
    events {
        /// Repaid.
        Repaid { amount: Money }: Open => Settled { paid: amount.paid_by_repaid() },
        /// Reduced.
        Reduced: Open(loan) => Open { owed: loan.owed.owed_after_reduced() },
        /// Written off.
        WroteOff: Open => WrittenOff,
        /// Refunded.
        Refunded { amount: Money }: Open(loan) => Open { owed: loan.owed.owed_after_refund_from_open(amount) },
        Refunded { amount: Money }: Settled(settled) => Settled { paid: settled.paid.paid_after_refund_from_settled(amount) },
    }
    errors {
        /// Too much, by how much.
        TooMuch { by: Money },
        /// Already settled.
        AlreadySettled,
    }
    decide {
        Open(loan) =>
            if command.amount.condition_of_repaid(loan.owed) { Repaid { amount: command.amount.value_of_repaid() } }
            else if command.amount.condition_of_reduced() { Reduced }
            else {
                match command.amount.scrutinee_of_match() {
                    Size::Large => reject TooMuch { by: command.amount.excess_of_too_much(loan.owed) },
                    Size::Small => Refunded { amount: command.amount.value_of_refunded_from_open() },
                    Size::Nil => WroteOff,
                }
            },
        Settled(settled) =>
            if settled.paid.condition_of_refund(command.amount) { Refunded { amount: command.amount.value_of_refunded_from_settled() } }
            else { reject AlreadySettled },
        WrittenOff | Sold => nothing,
    }
    examples {
        Repaid: given Open { owed: Money::OWED_FOR_REPAID }, when Repay { amount: Money::PAID_FOR_REPAID };
        Reduced: given Open { owed: Money::OWED_FOR_REDUCED }, when Repay { amount: Money::PAID_FOR_REDUCED };
        WroteOff: given Open { owed: Money::OWED_FOR_WROTE_OFF }, when Repay { amount: Money::PAID_FOR_WROTE_OFF };
        Refunded: given Open { owed: Money::OWED_FOR_REFUNDED }, when Repay { amount: Money::PAID_FOR_REFUNDED };
        Refunded: given Settled { paid: Money::PAID_BEFORE_REFUND }, when Repay { amount: Money::REFUND_FROM_SETTLED };
        reject TooMuch { by: Money::EXCESS_OF_TOO_MUCH }: given Open { owed: Money::OWED_FOR_TOO_MUCH }, when Repay { amount: Money::PAID_FOR_TOO_MUCH };
        reject AlreadySettled: given Settled { paid: Money::PAID_FOR_ALREADY_SETTLED }, when Repay { amount: Money::REPAID_FOR_ALREADY_SETTLED };
    }
"#;

/// Each arrow of `events`, with the values it computes, in `applied` and `apply` under its event
/// and its state, and its two states in `along`; each branch, condition and `reject` of `decide`,
/// with the values it gives an event, in `decided` and `decide` under its state; each example in
/// `example` or `error_example` under its arrow or its error, and an error's example in
/// `example_gives_its_error`.
#[test]
fn command_writes_each_arrow_decision_and_example_in_the_function_it_belongs_to() {
    let out = becomes(crate::expand_command, MARKED_COMMAND);
    // The arrows, as formula and as code.
    holds_in(
        &out,
        "pub open spec fn applied(self, aggregate: Loan) -> Loan",
        &[
            "RepayEvent::Repaid { amount } => if let Loan::Open { .. } = aggregate { Loan::Settled(SettledLoan { paid: amount.spec_paid_by_repaid() }) } else { aggregate },",
            "RepayEvent::Reduced => if let Loan::Open(loan) = aggregate { Loan::Open(OpenLoan { owed: loan.owed.spec_owed_after_reduced() }) } else { aggregate },",
            "RepayEvent::WroteOff => if let Loan::Open { .. } = aggregate { Loan::WrittenOff } else { aggregate },",
            "RepayEvent::Refunded { amount } => if let Loan::Open(loan) = aggregate { Loan::Open(OpenLoan { owed: loan.owed.spec_owed_after_refund_from_open(amount) }) } else { if let Loan::Settled(settled) = aggregate { Loan::Settled(SettledLoan { paid: settled.paid.spec_paid_after_refund_from_settled(amount) }) } else { aggregate } },",
        ],
    );
    holds_in(
        &out,
        "pub fn apply(self, aggregate: Loan) -> (after: Loan)",
        &[
            "RepayEvent::Repaid { amount } => if let Loan::Open { .. } = aggregate { Loan::Settled(SettledLoan { paid: amount.paid_by_repaid() }) } else { aggregate },",
            "RepayEvent::Reduced => if let Loan::Open(loan) = aggregate { Loan::Open(OpenLoan { owed: loan.owed.owed_after_reduced() }) } else { aggregate },",
            "RepayEvent::WroteOff => if let Loan::Open { .. } = aggregate { Loan::WrittenOff } else { aggregate },",
            "RepayEvent::Refunded { amount } => if let Loan::Open(loan) = aggregate { Loan::Open(OpenLoan { owed: loan.owed.owed_after_refund_from_open(amount) }) } else { if let Loan::Settled(settled) = aggregate { Loan::Settled(SettledLoan { paid: settled.paid.paid_after_refund_from_settled(amount) }) } else { aggregate } },",
        ],
    );
    holds_in(
        &out,
        "open spec fn along(arrow: RepayArrow, before: &Loan, after: &Loan) -> bool",
        &[
            "match arrow { RepayArrow::Repaid => (before is Open) && (after is Settled), RepayArrow::Reduced => (before is Open) && (after is Open), RepayArrow::WroteOff => (before is Open) && (after is WrittenOff), RepayArrow::RefundedFromOpen => (before is Open) && (after is Open), RepayArrow::RefundedFromSettled => (before is Settled) && (after is Settled), }",
        ],
    );
    // The decision, as formula and as code: the same tree, the operations' formulas in the first.
    holds_in(
        &out,
        "open spec fn decided(aggregate: &Loan, command: &Repay)",
        &[
            "if let Loan::Open(loan) = *aggregate { if command.amount.spec_condition_of_repaid(loan.owed) { Ok(Some(RepayEvent::Repaid { amount: command.amount.spec_value_of_repaid() })) } else { if command.amount.spec_condition_of_reduced() { Ok(Some(RepayEvent::Reduced)) } else { match command.amount.spec_scrutinee_of_match() { Size::Large => { Err(RepayError::TooMuch { by: command.amount.spec_excess_of_too_much(loan.owed) }) } Size::Small => { Ok(Some(RepayEvent::Refunded { amount: command.amount.spec_value_of_refunded_from_open() })) } Size::Nil => { Ok(Some(RepayEvent::WroteOff)) } } } } }",
            "if let Loan::Settled(settled) = *aggregate { if settled.paid.spec_condition_of_refund(command.amount) { Ok(Some(RepayEvent::Refunded { amount: command.amount.spec_value_of_refunded_from_settled() })) } else { Err(RepayError::AlreadySettled) } }",
            "if let Loan::WrittenOff { .. } | Loan::Sold { .. } = *aggregate { Ok(None) }",
        ],
    );
    holds_in(
        &out,
        "fn decide(aggregate: &Loan, command: &Repay)",
        &[
            "if let Loan::Open(loan) = *aggregate { if command.amount.condition_of_repaid(loan.owed) { Ok(Some(RepayEvent::Repaid { amount: command.amount.value_of_repaid() })) } else { if command.amount.condition_of_reduced() { Ok(Some(RepayEvent::Reduced)) } else { match command.amount.scrutinee_of_match() { Size::Large => { Err(RepayError::TooMuch { by: command.amount.excess_of_too_much(loan.owed) }) } Size::Small => { Ok(Some(RepayEvent::Refunded { amount: command.amount.value_of_refunded_from_open() })) } Size::Nil => { Ok(Some(RepayEvent::WroteOff)) } } } } }",
            "if let Loan::Settled(settled) = *aggregate { if settled.paid.condition_of_refund(command.amount) { Ok(Some(RepayEvent::Refunded { amount: command.amount.value_of_refunded_from_settled() })) } else { Err(RepayError::AlreadySettled) } }",
            "if let Loan::WrittenOff { .. } | Loan::Sold { .. } = *aggregate { Ok(None) }",
        ],
    );
    // The examples, each under its arrow or its error.
    holds_in(
        &out,
        "open spec fn example(arrow: RepayArrow) -> (Loan, Repay)",
        &[
            "RepayArrow::Repaid => (Loan::Open(OpenLoan { owed: Money::OWED_FOR_REPAID }), Repay { amount: Money::PAID_FOR_REPAID }),",
            "RepayArrow::Reduced => (Loan::Open(OpenLoan { owed: Money::OWED_FOR_REDUCED }), Repay { amount: Money::PAID_FOR_REDUCED }),",
            "RepayArrow::WroteOff => (Loan::Open(OpenLoan { owed: Money::OWED_FOR_WROTE_OFF }), Repay { amount: Money::PAID_FOR_WROTE_OFF }),",
            "RepayArrow::RefundedFromOpen => (Loan::Open(OpenLoan { owed: Money::OWED_FOR_REFUNDED }), Repay { amount: Money::PAID_FOR_REFUNDED }),",
            "RepayArrow::RefundedFromSettled => (Loan::Settled(SettledLoan { paid: Money::PAID_BEFORE_REFUND }), Repay { amount: Money::REFUND_FROM_SETTLED }),",
        ],
    );
    holds_in(
        &out,
        "open spec fn error_example(kind: RepayErrorKind) -> Option<(Loan, Repay, RepayError)>",
        &[
            "RepayErrorKind::TooMuch => Some((Loan::Open(OpenLoan { owed: Money::OWED_FOR_TOO_MUCH }), Repay { amount: Money::PAID_FOR_TOO_MUCH }, RepayError::TooMuch { by: Money::EXCESS_OF_TOO_MUCH })),",
            "RepayErrorKind::AlreadySettled => Some((Loan::Settled(SettledLoan { paid: Money::PAID_FOR_ALREADY_SETTLED }), Repay { amount: Money::REPAID_FOR_ALREADY_SETTLED }, RepayError::AlreadySettled)),",
        ],
    );
    holds_in(
        &out,
        "proof fn example_gives_its_error(kind: RepayErrorKind)",
        &[
            "RepayErrorKind::TooMuch => { assert(<Loan as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Loan::Open(OpenLoan { owed: Money::OWED_FOR_TOO_MUCH }))); assert(Self::decided(&Loan::Open(OpenLoan { owed: Money::OWED_FOR_TOO_MUCH }), &Repay { amount: Money::PAID_FOR_TOO_MUCH }) == Err::<Option<RepayEvent>, RepayError>(RepayError::TooMuch { by: Money::EXCESS_OF_TOO_MUCH })); }",
            "RepayErrorKind::AlreadySettled => { assert(<Loan as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Loan::Settled(SettledLoan { paid: Money::PAID_FOR_ALREADY_SETTLED }))); assert(Self::decided(&Loan::Settled(SettledLoan { paid: Money::PAID_FOR_ALREADY_SETTLED }), &Repay { amount: Money::REPAID_FOR_ALREADY_SETTLED }) == Err::<Option<RepayEvent>, RepayError>(RepayError::AlreadySettled)); }",
        ],
    );
    // Each error with what it carries, its kind without, and the kind of each error by its name.
    assert!(
        without_docs(&out.replace(' ', "")).contains(
            &"pub enum RepayError { TooMuch { by: Money }, AlreadySettled }".replace(' ', "")
        ),
        "{out}"
    );
    assert!(
        without_docs(&out.replace(' ', ""))
            .contains(&"pub enum RepayErrorKind { TooMuch, AlreadySettled }".replace(' ', "")),
        "{out}"
    );
    holds_in(
        &out,
        "open spec fn error_kind(error: RepayError) -> RepayErrorKind",
        &[
            "match error { RepayError::TooMuch { .. } => RepayErrorKind::TooMuch, RepayError::AlreadySettled => RepayErrorKind::AlreadySettled, }",
        ],
    );
}

/// A bounded context whose every place holds a text named for it, in one block: `sent by` of one
/// actor and of two, a fact that reads one aggregate by its key and one that walks a table, what
/// an actor waits for, a row of `policies` that issues each kind of `then`, two invariants, and a
/// proof and an example for each external command.
const MARKED_CONTEXT: &str = r#"
    /// The hire shop.
    Hire {
        members: Member by MemberId,
        bookings: Booking by BookingId,
        tills: Till by TillId,
        book: Book,
    }
    actors {
        /// Customer.
        Customer(MemberId),
        /// Staff.
        Staff,
        /// System.
        System,
        /// Auditor.
        Auditor,
    }
    commands {
        /// Join.
        external Join(id) creates members, sent by Auditor,
            facts: (command.card_use == command.card.fact_before_walk()) == members.any(|member| match member {
                Joined(joined) => joined.card.fact_of_walk(command.card),
                NotJoined => command.card.fact_of_walk_otherwise(),
            }),
            proved by lemma_of_join,
            shown by example_of_join;
        internal Reward(id) on members;
        /// Ask.
        external Ask(id) creates bookings, sent by Customer(command.member.permit_of_ask()) | Staff,
            facts: (command.membership == command.member.fact_before_key()) == match members.get(command.member.key_of_fact()) {
                Some(Joined(joined)) => joined.card.fact_of_joined(),
                Some(NotJoined) | None => command.card.fact_of_none(),
            },
            proved by lemma_of_ask,
            shown by example_of_ask;
        external Collect(id) on bookings, sent by System, facts: none,
            proved by lemma_of_collect,
            shown by example_of_collect;
        external Settle(id) on tills, sent by Staff, facts: none,
            proved by lemma_of_settle,
            shown by example_of_settle;
        internal Take(id) on tills;
        internal Post on book;
    }
    requests {
        /// Hand over.
        HandOver(BookingId), answered by Collect;
    }
    waiting {
        Booking(id) {
            /// Quote.
            Requested(booking) => Quote(id: BookingId, booking.price.argument_of_waits(): Money), asked by HandOver(id.argument_of_asked());
        }
    }
    policies {
        Member(id) {
            Join::Joined => nothing;
            Reward::Rewarded => nothing;
        }
        Booking(id) {
            Ask::Requested => nothing;
            Collect::Collected { member, price } =>
                now Take(TillId::KEY_OF_NOW) { amount: price.field_of_now() },
                attempt Reward(member.key_of_attempt()) { points: price.field_of_attempt() },
                now Post { amount: price.field_of_alone() },
                later Settle(TillId::KEY_OF_LATER) { amount: price.field_of_later() } because HotAggregate,
                outside HandOver(id.argument_of_outside());
        }
        Till(id) {
            Settle::Settled => nothing;
            Take::Taken => nothing;
        }
        Book {
            Post::Posted => nothing;
        }
    }
    invariants {
        /// Bookings.
        bookings_are_marked: forall |id: BookingId| bookings.has(id) ==> bookings.at(id).invariant_of_bookings()
            refuses { members: {}, bookings: { BookingId::BROKEN => Booking::NotRequested }, tills: {}, book: Book { lent: Money::ZERO } },
        /// The book.
        book_is_marked: book.invariant_of_book()
            refuses { members: { MemberId::BROKEN => Member::NotJoined }, bookings: {}, tills: {}, book: Book { lent: Money::BROKEN_BOOK } },
    }
"#;

/// `MARKED_CONTEXT` declared in one block and written in two parts: the commands on members, and
/// those on bookings, tills and the book.
const MARKED_DECLARING: &str = r#"
    /// The hire shop.
    Hire {
        members: Member by MemberId,
        bookings: Booking by BookingId,
        tills: Till by TillId,
        book: Book,
    }
    parts: crate::member::members, crate::booking::bookings,
    actors {
        /// Customer.
        Customer(MemberId),
        /// Staff.
        Staff,
        /// System.
        System,
        /// Auditor.
        Auditor,
    }
    requests {
        /// Hand over.
        HandOver(BookingId), answered by Collect;
    }
    invariants {
        /// Bookings.
        bookings_are_marked: forall |id: BookingId| bookings.has(id) ==> bookings.at(id).invariant_of_bookings()
            refuses { members: {}, bookings: { BookingId::BROKEN => Booking::NotRequested }, tills: {}, book: Book { lent: Money::ZERO } },
    }
"#;

const MARKED_MEMBERS: &str = r#"
    /// What the shop does with a member.
    part members of Hire;
    commands {
        /// Join.
        external Join(id) creates members, sent by Auditor,
            facts: (command.card_use == command.card.fact_before_walk()) == members.any(|member| match member {
                Joined(joined) => joined.card.fact_of_walk(command.card),
                NotJoined => command.card.fact_of_walk_otherwise(),
            }),
            proved by lemma_of_join,
            shown by example_of_join;
        internal Reward(id) on members;
    }
    policies {
        Member(id) {
            Join::Joined => nothing;
            Reward::Rewarded => nothing;
        }
    }
"#;

const MARKED_BOOKINGS: &str = r#"
    /// What the shop does with a booking.
    part bookings of Hire;
    commands {
        /// Ask.
        external Ask(id) creates bookings, sent by Customer(command.member.permit_of_ask()) | Staff,
            facts: (command.membership == command.member.fact_before_key()) == match members.get(command.member.key_of_fact()) {
                Some(Joined(joined)) => joined.card.fact_of_joined(),
                Some(NotJoined) | None => command.card.fact_of_none(),
            },
            proved by lemma_of_ask,
            shown by example_of_ask;
        external Collect(id) on bookings, sent by System, facts: none,
            proved by lemma_of_collect,
            shown by example_of_collect;
        external Settle(id) on tills, sent by Staff, facts: none,
            proved by lemma_of_settle,
            shown by example_of_settle;
        internal Take(id) on tills;
        internal Post on book;
    }
    waiting {
        Booking(id) {
            /// Quote.
            Requested(booking) => Quote(id: BookingId, booking.price.argument_of_waits(): Money), asked by HandOver(id.argument_of_asked());
        }
    }
    policies {
        Booking(id) {
            Ask::Requested => nothing;
            Collect::Collected { member, price } =>
                now Take(TillId::KEY_OF_NOW) { amount: price.field_of_now() },
                attempt Reward(member.key_of_attempt()) { points: price.field_of_attempt() },
                now Post { amount: price.field_of_alone() },
                later Settle(TillId::KEY_OF_LATER) { amount: price.field_of_later() } because HotAggregate,
                outside HandOver(id.argument_of_outside());
        }
        Till(id) {
            Settle::Settled => nothing;
            Take::Taken => nothing;
        }
        Book {
            Post::Posted => nothing;
        }
    }
    invariants {
        /// The book.
        book_is_marked: book.invariant_of_book()
            refuses { members: { MemberId::BROKEN => Member::NotJoined }, bookings: {}, tills: {}, book: Book { lent: Money::BROKEN_BOOK } },
    }
"#;

/// Each text of `MARKED_CONTEXT` in the function it belongs to.
fn marked_context_holds(out: &str) {
    // `sent by`: who may send each external command, as formula and as code.
    // The value an actor must carry, in each.
    let senders = |permit_of_ask: &str| {
        [
            "External::Join(_, _) => *actor == Actor::Auditor".to_string(),
            format!(
                "External::Ask(_, command) => *actor == Actor::Customer(command.member.{permit_of_ask}()) || *actor == Actor::Staff"
            ),
            "External::Collect(_, _) => *actor == Actor::System".to_string(),
            "External::Settle(_, _) => *actor == Actor::Staff".to_string(),
        ]
    };
    holds_in(
        out,
        "open spec fn permitted(actor: &Actor, routed: &External) -> bool",
        &senders("spec_permit_of_ask").each_ref().map(String::as_str),
    );
    holds_in(
        out,
        "fn permits(actor: &Actor, routed: &External) -> (permitted: bool)",
        &senders("permit_of_ask").each_ref().map(String::as_str),
    );
    // `facts`: as the formula `truthful`, and as the code of each command's check.
    holds_in(
        out,
        "open spec fn truthful(&self, routed: &External) -> bool",
        &[
            "External::Join(_key, command) => (((command.card_use) == (command.card.spec_fact_before_walk()))) == ((exists |stored_key: MemberId| #[trigger] self.members.contains_key(stored_key) && (match self.members[stored_key] { Member::Joined(joined) => { joined.card.spec_fact_of_walk(command.card) } Member::NotJoined { .. } => { command.card.spec_fact_of_walk_otherwise() } }))),",
            "External::Ask(_key, command) => (((command.membership) == (command.member.spec_fact_before_key()))) == ((match (if self.members.contains_key(command.member.spec_key_of_fact()) { Some(self.members[command.member.spec_key_of_fact()]) } else { None }) { Some(Member::Joined(joined)) => { joined.card.spec_fact_of_joined() } Some(Member::NotJoined { .. }) | None => { command.card.spec_fact_of_none() } })),",
            "External::Collect(_, _) => true,",
            "External::Settle(_, _) => true,",
        ],
    );
    holds_in(
        out,
        "fn checks(&mut self, routed: &External) -> (truthful: bool)",
        &[
            "External::Join(_key, command) => self.checks_join(_key, command),",
            "External::Ask(_key, command) => self.checks_ask(_key, command),",
            "External::Collect(_, _) => true,",
            "External::Settle(_, _) => true,",
        ],
    );
    holds_in(
        out,
        "fn checks_join(&mut self, _key: MemberId, command: Join) -> (truthful: bool)",
        &[
            "(((command.card_use) == (command.card.fact_before_walk()))) == (self.port.join_any_member(command))",
        ],
    );
    holds_in(
        out,
        "fn join_any_member(&mut self, command: Join) -> (found: bool) {",
        &[
            "self.members.any(|member: &Member| -> (found: bool) ensures found == (match *member { Member::Joined(joined) => { joined.card.spec_fact_of_walk(command.card) } Member::NotJoined { .. } => { command.card.spec_fact_of_walk_otherwise() } }), { match *member { Member::Joined(joined) => { joined.card.fact_of_walk(command.card) } Member::NotJoined { .. } => { command.card.fact_of_walk_otherwise() } } },",
        ],
    );
    holds_in(
        out,
        "fn checks_ask(&mut self, _key: BookingId, command: Ask) -> (truthful: bool)",
        &[
            "(((command.membership) == (command.member.fact_before_key()))) == ((match (self.port.member(command.member.key_of_fact())) { Some(Member::Joined(joined)) => { joined.card.fact_of_joined() } Some(Member::NotJoined { .. }) | None => { command.card.fact_of_none() } }))",
        ],
    );
    // And as the reading of each command's fields `from facts`, through the same questions.
    holds_in(
        out,
        "impl<R: HirePort> ::trustbelt_domain::work::ReadsFacts<Join> for HireWorking<R> {",
        &[
            "fn read_facts(&mut self, given: &MemberId, command: Join) -> (read: Join) {",
            "let mut reading = command; reading.card_use = if self.port.join_any_member(command) { command.card.fact_before_walk() } else { ::trustbelt_domain::decider::ChoiceOfTwo::other(command.card.fact_before_walk()) }; reading",
        ],
    );
    holds_in(
        out,
        "impl<R: HirePort> ::trustbelt_domain::work::ReadsFacts<Ask> for HireWorking<R> {",
        &[
            "reading.membership = if (match (self.port.member(command.member.key_of_fact())) { Some(Member::Joined(joined)) => { joined.card.fact_of_joined() } Some(Member::NotJoined { .. }) | None => { command.card.fact_of_none() } }) { command.member.fact_before_key() } else { ::trustbelt_domain::decider::ChoiceOfTwo::other(command.member.fact_before_key()) };",
        ],
    );
    // `waiting`: what the actor of each external command is told, from the state of the
    // aggregate it was sent to, and what each event leaves owed, as formula and as code.
    holds_in(
        out,
        "open spec fn awaited(&self, routed: &External) -> Option<Awaited>",
        &[
            "External::Join(_, _) => None,",
            "External::Ask(id, _) => if self.bookings.contains_key(id) { let found = self.bookings[id]; if found is Requested { let id = id; let booking = found->Requested_0; Some(Awaited::Quote(id, booking.price.spec_argument_of_waits())) } else { None } } else { None },",
            "External::Settle(_, _) => None,",
        ],
    );
    holds_in(
        out,
        "fn awaiting(&mut self, routed: &External) -> (waiting: Option<Awaited>)",
        &[
            "External::Join(_, _) => None,",
            "External::Ask(id, _) => match Self::read_booking(&mut self.port, &self.bookings, id) { Some(found) => { if let Booking::Requested(booking) = found { let id = id; Some(Awaited::Quote(id, booking.price.argument_of_waits())) } else { None } } None => None, },",
            "External::Settle(_, _) => None,",
        ],
    );
    holds_in(
        out,
        "open spec fn asked_for(&self, happened: DomainEvent) -> Seq<Request>",
        &[
            "DomainEvent::Booking(id, _) => if self.bookings.contains_key(id) { let found = self.bookings[id]; if found is Requested { let id = id; let booking = found->Requested_0; seq![Request::HandOver(id.spec_argument_of_asked())] } else { Seq::empty() } } else { Seq::empty() },",
            "DomainEvent::Member(_, _) => Seq::empty(),",
            "DomainEvent::Book(_) => Seq::empty(),",
        ],
    );
    // `policies`: each `then` of a row with its arguments, as formula and as code.
    holds_in(
        out,
        "pub open spec fn reaction_of_booking(id: BookingId, event: BookingEvent)",
        &[
            "BookingEvent::Collect(CollectEvent::Collected { member, price, .. }) => seq![trustbelt_domain::policy::Then::Now(Internal::Take(TillId::KEY_OF_NOW, Take { amount: price.spec_field_of_now() })), trustbelt_domain::policy::Then::Attempt(Internal::Reward(member.spec_key_of_attempt(), Reward { points: price.spec_field_of_attempt() })), trustbelt_domain::policy::Then::Now(Internal::Post(Post { amount: price.spec_field_of_alone() })), trustbelt_domain::policy::Then::Later(External::Settle(TillId::KEY_OF_LATER, Settle { amount: price.spec_field_of_later() }), trustbelt_domain::policy::Deferral::HotAggregate), trustbelt_domain::policy::Then::Outside(Request::HandOver(id.spec_argument_of_outside()))],",
        ],
    );
    holds_in(
        out,
        "pub open spec fn reaction_of_member(_key: MemberId, event: MemberEvent)",
        &["MemberEvent::Join(JoinEvent::Joined { .. }) => seq![],"],
    );
    holds_in(
        out,
        "pub open spec fn reaction_of_book(event: BookEvent)",
        &["BookEvent::Post(PostEvent::Posted { .. }) => seq![],"],
    );
    holds_in(
        out,
        "fn react_booking(id: BookingId, event: BookingEvent)",
        &[
            "BookingEvent::Collect(CollectEvent::Collected { member, price, .. }) => vec![trustbelt_domain::policy::Then::Now(Internal::Take(TillId::KEY_OF_NOW, Take { amount: price.field_of_now() })), trustbelt_domain::policy::Then::Attempt(Internal::Reward(member.key_of_attempt(), Reward { points: price.field_of_attempt() })), trustbelt_domain::policy::Then::Now(Internal::Post(Post { amount: price.field_of_alone() })), trustbelt_domain::policy::Then::Later(External::Settle(TillId::KEY_OF_LATER, Settle { amount: price.field_of_later() }), trustbelt_domain::policy::Deferral::HotAggregate), trustbelt_domain::policy::Then::Outside(Request::HandOver(id.argument_of_outside()))],",
        ],
    );
    holds_in(
        out,
        "fn react_member(_key: MemberId, event: MemberEvent)",
        &["MemberEvent::Join(JoinEvent::Joined { .. }) => vec![],"],
    );
    holds_in(
        out,
        "fn react_book(event: BookEvent)",
        &["BookEvent::Post(PostEvent::Posted { .. }) => vec![],"],
    );
    // Each invariant in its own formula, and every one in `sound`.
    holds_in(
        out,
        "pub open spec fn bookings_are_marked(context: Hire) -> bool",
        &["{ Hire::bookings_are_marked(context.bookings) }"],
    );
    holds_in(
        out,
        "pub open spec fn bookings_are_marked(bookings: Map<BookingId, Booking>) -> bool",
        &[
            "{ forall |id: BookingId| (bookings.contains_key(id)) ==> (bookings[id]).spec_invariant_of_bookings() }",
        ],
    );
    holds_in(
        out,
        "pub open spec fn book_is_marked(context: Hire) -> bool",
        &["{ Hire::book_is_marked(context.book) }"],
    );
    holds_in(
        out,
        "pub open spec fn book_is_marked(book: Book) -> bool",
        &["{ (book).spec_invariant_of_book() }"],
    );
    holds_in(
        out,
        "open spec fn sound(&self) -> bool",
        &["{ self.steady() && bookings_are_marked(*self) && book_is_marked(*self) }"],
    );
    // Each invariant alone, and the context it refuses, with what Verus is told of it.
    holds_in(
        out,
        "open spec fn keeps(&self, invariant: HireInvariant) -> bool",
        &[
            "HireInvariant::BookingsAreMarked => bookings_are_marked(*self),",
            "HireInvariant::BookIsMarked => book_is_marked(*self),",
        ],
    );
    holds_in(
        out,
        "open spec fn unsound_example(invariant: HireInvariant) -> Option<Self>",
        &[
            "HireInvariant::BookingsAreMarked => Some(Hire { members: map![], bookings: map![BookingId::BROKEN => Booking::NotRequested], tills: map![], book: Book { lent: Money::ZERO } }),",
            "HireInvariant::BookIsMarked => Some(Hire { members: map![MemberId::BROKEN => Member::NotJoined], bookings: map![], tills: map![], book: Book { lent: Money::BROKEN_BOOK } }),",
        ],
    );
    holds_in(
        out,
        "proof fn unsound_example_is_unsound(invariant: HireInvariant)",
        &[
            "assert((example).bookings.contains_key(BookingId::BROKEN)); assert((example).tills =~= Map::empty());",
            "assert(!bookings_are_marked(example));",
            "assert((example).members.contains_key(MemberId::BROKEN));",
            "assert(!book_is_marked(example));",
        ],
    );
    // `proofs`: the lemma named for each external command, called for it in the lemma of the
    // piece of its table, which the obligation calls.
    holds_in(
        out,
        "proof fn command_keeps_sound(self, routed: External)",
        &[
            "External::Join(..) => { self.lemma_sound_in_members(routed); }",
            "External::Ask(..) | External::Collect(..) => { self.lemma_sound_in_bookings(routed); }",
            "External::Settle(..) => { self.lemma_sound_in_tills(routed); }",
        ],
    );
    holds_in(
        out,
        "proof fn lemma_sound_in_bookings(self, routed: External)",
        &[
            "(routed matches External::Ask(..)) || (routed matches External::Collect(..)),",
            "if let External::Ask(id, command) = routed { lemma_of_ask(self, id, command);",
            "if let External::Collect(id, command) = routed { lemma_of_collect(self, id, command);",
        ],
    );
    holds(
        out,
        &[
            "if let External::Join(id, command) = routed { lemma_of_join(self, id, command);",
            "if let External::Settle(id, command) = routed { lemma_of_settle(self, id, command);",
        ],
    );
    // `examples`: the scenario named for each external command, the history that reaches the
    // context it starts from, and the lemma that the history reaches it.
    holds_in(
        out,
        "open spec fn carried_example(kind: ExternalKind) -> (::vstd::prelude::Seq<External>, Actor, External)",
        &[
            "ExternalKind::Join => (example_of_join::history(), example_of_join::actor(), example_of_join::command()),",
            "ExternalKind::Ask => (example_of_ask::history(), example_of_ask::actor(), example_of_ask::command()),",
            "ExternalKind::Collect => (example_of_collect::history(), example_of_collect::actor(), example_of_collect::command()),",
            "ExternalKind::Settle => (example_of_settle::history(), example_of_settle::actor(), example_of_settle::command()),",
        ],
    );
    holds_in(
        out,
        "proof fn example_is_carried(kind: ExternalKind)",
        &[
            "ExternalKind::Join => { Hire::lemma_examples_in_members(kind); }",
            "ExternalKind::Settle => { Hire::lemma_examples_in_tills(kind); }",
        ],
    );
    holds(
        out,
        &[
            "if let ExternalKind::Join = kind { Hire::lemma_join_example_is_carried(); }",
            "if let ExternalKind::Settle = kind { Hire::lemma_settle_example_is_carried(); }",
        ],
    );
    // Each kind in a lemma of its own, which reads one scenario.
    for (kind, scenario) in [
        ("join", "example_of_join"),
        ("ask", "example_of_ask"),
        ("collect", "example_of_collect"),
        ("settle", "example_of_settle"),
    ] {
        holds_in(
            out,
            &format!("proof fn lemma_{kind}_example_is_carried()"),
            &[&format!("{{ {scenario}::is_reached(); {scenario}(); }}")],
        );
    }
    assert!(!out.contains("_given_is_sound"), "{out}");
}

/// `sent by`, `facts`, a row of `waiting`, each `then` of a row of `policies` with its arguments,
/// each invariant, `broken`, and the proof and the scenario named for each command, each in the
/// function it belongs to, as formula and as code where the block writes both; and the same of the
/// context gathered from a declaring block and two parts.
/// `context_writes_the_commands_the_reaction_the_weights_and_the_invariants` holds an invariant in
/// its formula, `sound`, `awaited`, `asked_for` and its proof of the shop; `a_context_gathered_from_its_parts_expands_to_what_it_expands_to_in_one_block`
/// holds that the shop gathered from its parts is the shop written in one block.
#[test]
fn context_writes_each_permit_fact_wait_policy_and_invariant_in_the_function_it_belongs_to() {
    marked_context_holds(&becomes(crate::expand_bounded_context, MARKED_CONTEXT));
    let gathered = crate::expand_bounded_context(gathered(
        MARKED_DECLARING,
        &[MARKED_MEMBERS, MARKED_BOOKINGS],
    ))
    .expect("the parts expand");
    marked_context_holds(&without_docs(
        &gathered
            .to_string()
            .replace(' ', "")
            .replace("::vstd::prelude::", ""),
    ));
}

/// A scenario whose every place holds a text named for it: a chain of three events, one on an
/// aggregate alone, a request sent, a command put off and an actor left waiting.
const MARKED_SCENARIO: &str = r#"
    /// A collection.
    example_of_collect {
        given:  supposing Hire { members: { MemberId::GIVEN_MEMBER => Member::Joined { card: Card::GIVEN_CARD } }, bookings: { BookingId::GIVEN_BOOKING => Booking::Accepted { member: MemberId::GIVEN_MEMBER, price: Money::GIVEN_PRICE } }, book: Book { lent: Money::GIVEN_LENT }, rest: empty },
        when:   Staff sends Collect(BookingId::SENT_KEY.key_of_when()) { tip: Money::SENT_TIP.tip_of_when() },
        then:   Hire { members: { MemberId::THEN_MEMBER => Member::NotJoined }, bookings: { BookingId::THEN_BOOKING => Booking::Collected { member: MemberId::THEN_OWNER, price: Money::THEN_PRICE } }, tills: { TillId::THEN_TILL => Till { takings: Money::THEN_TAKINGS } }, book: Book { lent: Money::THEN_LENT } },
        events: [Booking(BookingId::EVENT_BOOKING): Collect::Collected { member: MemberId::EVENT_MEMBER, price: Money::EVENT_PRICE }, Till(TillId::EVENT_TILL): Take::Taken { amount: Money::EVENT_AMOUNT }, Book: Post::Posted { amount: Money::EVENT_POSTED }],
        outside: [HandOver(BookingId::SENT_REQUEST)],
        later:  [Settle(TillId::LATER_KEY) { amount: Money::LATER_AMOUNT } because HotAggregate],
        reply:  Waiting(Quote(BookingId::REPLY_KEY, Money::REPLY_PRICE)),
    }
"#;

/// `given` in the context the command meets, in the lemma that each of its aggregates keeps the
/// invariant of its state and in the facts Verus is told of it; `when` in the actor and the
/// command; `then`, `events`, `sent`, `later` and `reply` each in the lemma of its own part of the
/// ending, in both forms of a chain of several events, and all of them in the scenario's lemma;
/// and each other ending in the scenario's lemma: `rejected` with the command's error and with
/// `NotCarriedOut`, `untrue` and `unauthorized`.
/// `scenario_writes_the_lemma_with_its_fuel_and_its_extensional_equalities` holds `given` in its
/// formula, and `scenario_names_the_commands_own_error_and_states_an_untrue_fact` the command's
/// error in the lemma of its own.
#[test]
fn scenario_writes_each_part_of_its_ending_in_the_lemma_it_belongs_to() {
    let out = becomes(crate::expand_scenario, MARKED_SCENARIO);
    let given_members =
        "MemberId::GIVEN_MEMBER => Member::Joined(JoinedMember { card: Card::GIVEN_CARD })";
    let given_bookings = "BookingId::GIVEN_BOOKING => Booking::Accepted(AcceptedBooking { member: MemberId::GIVEN_MEMBER, price: Money::GIVEN_PRICE })";
    holds_in(
        &out,
        "pub open spec fn given() -> Hire",
        &[
            &format!("members: map![{given_members}]"),
            &format!("bookings: map![{given_bookings}]"),
            "book: Book { lent: Money::GIVEN_LENT }, ..<Hire as ::trustbelt_domain::context::BoundedContext>::initial()",
        ],
    );
    holds_in(
        &out,
        "pub proof fn given_is_steady()",
        &[
            "assert(<Member as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Member::Joined(JoinedMember { card: Card::GIVEN_CARD })));",
            "assert(<Booking as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Booking::Accepted(AcceptedBooking { member: MemberId::GIVEN_MEMBER, price: Money::GIVEN_PRICE })));",
            "assert(<Book as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Book { lent: Money::GIVEN_LENT }));",
        ],
    );
    holds_in(
        &out,
        "pub proof fn facts_hold()",
        &[
            "assert((example_of_collect::given()).members.contains_key(MemberId::GIVEN_MEMBER));",
            "assert((example_of_collect::given()).bookings.contains_key(BookingId::GIVEN_BOOKING));",
        ],
    );
    holds_in(
        &out,
        "pub open spec fn actor() -> Actor",
        &["{ Actor::Staff }"],
    );
    holds_in(
        &out,
        "pub open spec fn command() -> External",
        &[
            "{ External::Collect(BookingId::SENT_KEY.spec_key_of_when(), Collect { tip: Money::SENT_TIP.spec_tip_of_when() }) }",
        ],
    );
    holds_in(
        &out,
        "pub open spec fn then() -> Hire",
        &[
            "{ Hire { members: (example_of_collect::given()).members.insert(MemberId::THEN_MEMBER, Member::NotJoined), bookings: (example_of_collect::given()).bookings.insert(BookingId::THEN_BOOKING, Booking::Collected(CollectedBooking { member: MemberId::THEN_OWNER, price: Money::THEN_PRICE })), tills: (example_of_collect::given()).tills.insert(TillId::THEN_TILL, Till { takings: Money::THEN_TAKINGS }), book: Book { lent: Money::THEN_LENT }, ..(example_of_collect::given()) } }",
        ],
    );
    holds_in(
        &out,
        "pub proof fn then_names_what_changed()",
        &[
            "assert(!((example_of_collect::given()).members.contains_key(MemberId::THEN_MEMBER) && (example_of_collect::given()).members[MemberId::THEN_MEMBER] == Member::NotJoined));",
            "assert((example_of_collect::given()).book != Book { lent: Money::THEN_LENT });",
        ],
    );
    let carried = "::trustbelt_domain::context::carried(example_of_collect::given(), ::trustbelt_domain::context::Routed::External(example_of_collect::command())) matches Ok(done)";
    let then = "done.context == example_of_collect::then()";
    let events = "done.happened == seq![DomainEvent::Booking(BookingId::EVENT_BOOKING, BookingEvent::Collect(CollectEvent::Collected { member: MemberId::EVENT_MEMBER, price: Money::EVENT_PRICE })), DomainEvent::Till(TillId::EVENT_TILL, TillEvent::Take(TakeEvent::Taken { amount: Money::EVENT_AMOUNT })), DomainEvent::Book(BookEvent::Post(PostEvent::Posted { amount: Money::EVENT_POSTED }))]";
    let sent = "done.outbox == seq![Request::HandOver(BookingId::SENT_REQUEST)]";
    let later = "done.later == seq![(External::Settle(TillId::LATER_KEY, Settle { amount: Money::LATER_AMOUNT }), ::trustbelt_domain::policy::Deferral::HotAggregate)]";
    let reply = "::trustbelt_domain::reply::reply_to(done.context, example_of_collect::command()) == ::trustbelt_domain::reply::Reply::<Rejection, Awaited>::Waiting(Awaited::Quote(BookingId::REPLY_KEY, Money::REPLY_PRICE))";
    for (part, holds) in [
        ("then", then),
        ("events", events),
        ("outside", sent),
        ("later", later),
        ("reply", reply),
    ] {
        let forms: &[&str] = if part == "reply" {
            &[""]
        } else {
            &["", "_one_by_one", "_in_line", "_depth_first"]
        };
        for form in forms {
            holds_in(
                &out,
                &format!("pub proof fn {part}_holds{form}()"),
                &[&format!("ensures {carried} && {holds},")],
            );
        }
    }
    // The tables of `then`, each compared with the context the command ends in, in each walk.
    for form in ["_one_by_one", "_in_line", "_depth_first"] {
        holds_in(
            &out,
            &format!("pub proof fn then_holds{form}()"),
            &[
                "assert(done.context.members =~= example_of_collect::then().members);",
                "assert(done.context.bookings =~= example_of_collect::then().bookings);",
                "assert(done.context.tills =~= example_of_collect::then().tills);",
                "assert(done.context.same_fields(example_of_collect::then()));",
            ],
        );
    }
    holds_in(
        &out,
        "pub proof fn example_of_collect()",
        &[&format!(
            "ensures example_of_collect::actor().may_send(example_of_collect::command()), <Hire as ::trustbelt_domain::context::BoundedContext>::truthful(&example_of_collect::given(), &example_of_collect::command()), {carried} && {then} && {events} && {sent} && {later} && {reply},"
        )],
    );

    // The other endings, each in the scenario's lemma.
    let rejected = becomes(crate::expand_scenario, REJECTING);
    holds_in(
        &rejected,
        "pub proof fn rejected_for_an_open_loan()",
        &[
            "ensures rejected_for_an_open_loan::actor().may_send(rejected_for_an_open_loan::command()), <Lender as ::trustbelt_domain::context::BoundedContext>::truthful(&rejected_for_an_open_loan::given(), &rejected_for_an_open_loan::command()), <Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(rejected_for_an_open_loan::given(), ApplicationId(20)) matches Some(aggregate) && <AcceptOffer as ::trustbelt_domain::decider::Decider>::decided(&aggregate, &(AcceptOffer { open_loans: OpenLoans::HasOne })) == Err::<Option<<AcceptOffer as ::trustbelt_domain::decider::Decider>::Event>, AcceptOfferError>(AcceptOfferError::HasOpenLoan), ::trustbelt_domain::context::carried(rejected_for_an_open_loan::given(), ::trustbelt_domain::context::Routed::External(rejected_for_an_open_loan::command())) == Err::<::trustbelt_domain::context::Carried<Lender>, Rejection>(Rejection::AcceptOffer(AcceptOfferError::HasOpenLoan)),",
            "rejected_for_an_open_loan::facts_hold(); rejected_for_an_open_loan::error_holds();",
        ],
    );
    let elsewhere = becomes(
        crate::expand_scenario,
        &REJECTING.replace(
            "rejected: AcceptOffer::HasOpenLoan,",
            "rejected: ChainRejected,",
        ),
    );
    holds_in(
        &elsewhere,
        "pub proof fn rejected_for_an_open_loan()",
        &[
            "ensures rejected_for_an_open_loan::actor().may_send(rejected_for_an_open_loan::command()), <Lender as ::trustbelt_domain::context::BoundedContext>::truthful(&rejected_for_an_open_loan::given(), &rejected_for_an_open_loan::command()), !(<Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(rejected_for_an_open_loan::given(), ApplicationId(20)) matches Some(aggregate) && <AcceptOffer as ::trustbelt_domain::decider::Decider>::decided(&aggregate, &(AcceptOffer { open_loans: OpenLoans::HasOne })) is Err), ::trustbelt_domain::context::carried(rejected_for_an_open_loan::given(), ::trustbelt_domain::context::Routed::External(rejected_for_an_open_loan::command())) == Err::<::trustbelt_domain::context::Carried<Lender>, Rejection>(Rejection::ChainRejected),",
            "rejected_for_an_open_loan::facts_hold(); rejected_for_an_open_loan::rejected_elsewhere();",
        ],
    );
    assert!(
        !elsewhere.contains("_error_holds"),
        "a rejection elsewhere names no error of the command: {elsewhere}"
    );
    // Where the command's own decision rejects it, the scenario names the error: the block
    // proves that it does not, in a lemma of its own at the refusal named.
    holds_in(
        &elsewhere,
        "pub proof fn rejected_elsewhere()",
        &[
            "ensures !(<Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(rejected_for_an_open_loan::given(), ApplicationId(20)) matches Some(aggregate) && <AcceptOffer as ::trustbelt_domain::decider::Decider>::decided(&aggregate, &(AcceptOffer { open_loans: OpenLoans::HasOne })) is Err),",
        ],
    );
    let untrue = becomes(
        crate::expand_scenario,
        &REJECTING.replace("rejected: AcceptOffer::HasOpenLoan,", "untrue,"),
    );
    holds_in(
        &untrue,
        "pub proof fn rejected_for_an_open_loan()",
        &[
            "ensures rejected_for_an_open_loan::actor().may_send(rejected_for_an_open_loan::command()), !<Lender as ::trustbelt_domain::context::BoundedContext>::truthful(&rejected_for_an_open_loan::given(), &rejected_for_an_open_loan::command()),",
        ],
    );
    holds_in(
        &untrue,
        "pub open spec fn given() -> Lender",
        &[
            "applications: map![ApplicationId(20) => Application::Declined(DeclinedApplication { applicant: PersonId(1) })]",
        ],
    );
    let unauthorized = becomes(
        crate::expand_scenario,
        "#[doc = \"The shop may not record a payment.\"] turned_away { when: Shop sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded }, unauthorized, }",
    );
    holds_in(
        &unauthorized,
        "pub proof fn turned_away()",
        &[
            "ensures !turned_away::actor().may_send(turned_away::command()), { assert(!turned_away::actor().may_send(turned_away::command())); }",
        ],
    );
    holds_in(
        &unauthorized,
        "pub open spec fn actor() -> Actor",
        &["{ Actor::Shop }"],
    );
    holds_in(
        &unauthorized,
        "pub open spec fn command() -> External",
        &["{ External::RecordPayment(OrderId(7), RecordPayment { payment: Payment::Succeeded }) }"],
    );
}

/// Every `.rs` file of the crate's directory, with its path there, sorted.
fn rust_files(dir: &std::path::Path, under: &str, out: &mut Vec<String>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .expect("the crate's directory reads")
        .map(|entry| entry.expect("an entry reads").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path
            .file_name()
            .map(|name| name.to_string_lossy().to_string())
            .unwrap_or_default();
        let shown = if under.is_empty() {
            name.clone()
        } else {
            format!("{under}/{name}")
        };
        if path.is_dir() && name != "target" && !name.starts_with('.') {
            rust_files(&path, &shown, out);
        } else if name.ends_with(".rs") {
            out.push(shown);
        }
    }
}

/// `FILES` holds the manifest and every `.rs` file of the crate, each as it is on disk: a file
/// added and not listed would be one the tool does not compare with a workspace's copy.
#[test]
fn the_files_the_tool_compares_are_every_file_of_the_crate() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut on_disk = vec!["Cargo.toml".to_string()];
    rust_files(dir, "", &mut on_disk);
    on_disk.sort();
    let listed: Vec<String> = crate::FILES
        .iter()
        .map(|(path, _)| path.to_string())
        .collect();
    let mut sorted = listed.clone();
    sorted.sort();
    assert_eq!(sorted, on_disk);
    assert_eq!(
        listed, sorted,
        "list the files of `FILES` in the order of their paths"
    );
    for (path, text) in crate::FILES {
        let read = std::fs::read_to_string(dir.join(path)).expect("a listed file reads");
        assert_eq!(read, text, "{path}");
    }
}

/// A field of a state, of a command, of an event, of a record and of a variant of a choice is a
/// value of the domain: a `bool`, a machine integer, `nat`, `int` or text is refused at its type,
/// also where a generic or a path holds it, with what to declare and how to write the field.
#[test]
fn a_field_of_a_bare_type_is_refused_with_what_to_declare() {
    for (expand, text, original, written, parts) in [
        (
            crate::expand_aggregate as Expand,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: u8 }",
            &[
                "the field `attempts` of the state `Open` is of the bare type `u8`",
                "declare a number in `value_objects!`, `Attempts(u8);`",
                "write `attempts: Attempts` here",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: Attempts, paid: bool }",
            &[
                "the field `paid` of the state `Open` is of the bare type `bool`",
                "a choice whose variants name each case",
                "`Payment { Succeeded, Failed }`",
                "write `paid: Paid` here",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: Option<bool> }",
            &["the field `attempts` of the state `Open` is of the bare type `bool`"][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: (Attempts, core::primitive::u16) }",
            &["is of the bare type `u16`"][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: Attempts, paid: r#bool }",
            &[
                "the field `paid` of the state `Open` is of the bare type `r#bool`",
                "a choice whose variants name each case",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: r#u8 }",
            &[
                "is of the bare type `r#u8`",
                "declare a number in `value_objects!`, `Attempts(u8);`",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: Attempts, wrapped: Option<()> }",
            &[
                "the field `wrapped` of the state `Open` is of the bare type `()`",
                "`()` holds nothing, so a value of it or one of `Option<()>` is a `bool` by another name",
                "`Payment { Succeeded, Failed }`",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: Option<Option<r#bool>> }",
            &["is of the bare type `r#bool`"][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: nat }",
            &[
                "is of the bare type `nat`",
                "a mathematical integer, which only a formula holds",
                "`Attempts(u64);`",
            ][..],
        ),
        (
            crate::expand_aggregate,
            AGGREGATE,
            "Open { attempts: Attempts }",
            "Open { attempts: String }",
            &[
                "is of the bare type `String`",
                "A text has a type of its own",
                "`Attempts(Text);`",
            ][..],
        ),
        (
            crate::expand_command,
            COMMAND,
            "RecordPayment { payment: Payment }",
            "RecordPayment { payment: u64 }",
            &[
                "the field `payment` of the command `RecordPayment` is of the bare type `u64`",
                "`Payment(u64);`",
                "write `payment: Payment` here",
            ][..],
        ),
        (
            crate::expand_command,
            COMMAND,
            "RecordPayment { payment: Payment }",
            "RecordPayment { payment: bool }",
            &["the field `payment` of the command `RecordPayment` is of the bare type `bool`"][..],
        ),
        (
            crate::expand_command,
            COMMAND,
            "RecordPayment { payment: Payment }",
            "RecordPayment { payment: Payment, gift: r#bool }",
            &["the field `gift` of the command `RecordPayment` is of the bare type `r#bool`"][..],
        ),
        (
            crate::expand_command,
            COMMAND,
            "RecordPayment { payment: Payment }",
            "RecordPayment { payment: () }",
            &["the field `payment` of the command `RecordPayment` is of the bare type `()`"][..],
        ),
        (
            crate::expand_command,
            CARRYING,
            "Requested { member: MemberId, due: Day }",
            "Requested { member: MemberId, due: u32 }",
            &[
                "the field `due` of the event `Requested` is of the bare type `u32`",
                "`Due(u32);`",
                "write `due: Due` here",
            ][..],
        ),
        (
            crate::expand_value_objects,
            RECORDS,
            "Terms { principal: Paise }",
            "Terms { principal: u64 }",
            &[
                "the field `principal` of the record `Terms` is of the bare type `u64`",
                "`Principal(u64);`",
            ][..],
        ),
        (
            crate::expand_value_objects,
            RECORDS,
            "Party { Borrower { person: PersonId }, System }",
            "Party { Borrower { person: PersonId, signed: bool }, System }",
            &["the field `signed` of the variant `Borrower` of `Party` is of the bare type `bool`"]
                [..],
        ),
    ] {
        assert!(text.contains(original), "the sample holds `{original}`");
        says(&refused(expand, &text.replace(original, written)), parts);
    }
}

/// A number of `value_objects!` wraps one machine integer: `Flag(bool)` is a choice, a value
/// made of others a record. An operation gives `bool`, `nat`, `int` or a value, never a bare
/// integer, and takes values, never a bare type.
#[test]
fn value_objects_refuses_a_flag_a_number_that_wraps_no_integer_and_a_bare_operation() {
    for (text, parts) in [
        (
            "/// A flag.\n Flag(bool);",
            &[
                "`Flag(bool)` wraps a `bool`",
                "write `Flag` as a choice whose variants name each case",
                "`Payment { Succeeded, Failed }`",
            ][..],
        ),
        (
            "/// A count.\n Count(nat);",
            &[
                "`Count(nat)` wraps a mathematical integer",
                "`Count(u64);`",
                "`u128`",
            ][..],
        ),
        (
            "/// A name.\n Name(String);",
            &["`Name(String)` wraps text of Rust", "`Name(Text);`"][..],
        ),
        (
            "/// An order.\n Order(OrderId);",
            &[
                "`Order` wraps `OrderId`, which is no machine integer",
                "`Order(u64);`",
                "a record, `Order { first: A, second: B }`",
            ][..],
        ),
        (
            "/// A flag.\n Flag(r#bool);",
            &["`Flag(r#bool)` wraps a `bool`"][..],
        ),
        (
            "/// Nothing.\n Empty(());",
            &[
                "`Empty(())` wraps `()`, which holds nothing",
                "`Empty(u64);`",
            ][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn left(self) -> Option<()> { None } }",
            &["`left` gives the bare type `()`"][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn pick(self, larger: r#bool) -> Attempts { self } }",
            &["the parameter `larger` of `pick` is of the bare type `r#bool`"][..],
        ),
        (
            "/// A maybe.\n Maybe(Option<bool>);",
            &["`Maybe(Option<bool>)` wraps a `bool`"][..],
        ),
        (
            "/// Two.\n Two(Option<u8>);",
            &["`Two` wraps `Option<u8>`", "written alone, `Two(u64);`"][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn left(self) -> u8 { self } }",
            &[
                "`left` gives the bare type `u8`",
                "`bool` for a condition",
                "`nat` or `int` for a measure",
                "a value of `value_objects!`",
                "`fn left(..) -> Attempts`",
            ][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn left(self) -> Option<bool> { None } }",
            &["`left` gives the bare type `bool`"][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn at_most(self, other: u8) -> bool { self <= other } }",
            &[
                "the parameter `other` of `at_most` is of the bare type `u8`",
                "`Other(u8);`",
                "`fn at_most(self, other: Attempts) -> ..`",
            ][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn pick(self, larger: bool) -> Attempts { self } }",
            &[
                "the parameter `larger` of `pick` is of the bare type `bool`",
                "a choice whose variants name each case",
            ][..],
        ),
        (
            "/// Attempts.\n Attempts(u8) { fn times(self, by: nat) -> nat { self * by } }",
            &["the parameter `by` of `times` is of the bare type `nat`"][..],
        ),
    ] {
        says(&refused(crate::expand_value_objects, text), parts);
    }
    // What stays: every machine integer wrapped, and an operation that gives a condition, a
    // measure in `nat` or `int`, or a value.
    for integer in crate::fields::INTEGERS {
        becomes(
            crate::expand_value_objects,
            &format!(
                "/// A number.\n Number({integer}) {{ fn positive(self) -> bool {{ self > 0 }} fn count(self) -> int {{ self }} }}"
            ),
        );
    }
    becomes(crate::expand_value_objects, VALUE_OBJECTS);
}

/// The key of a table and of a command, the arguments of a request and of a thing awaited, and
/// what an actor carries are refused when bare, in the declaring block and in a part.
#[test]
fn the_context_refuses_a_bare_key_argument_and_actor() {
    for (written, with, parts) in [
        (
            "orders: Order by OrderId,",
            "orders: Order by u64,",
            &[
                "the key of the table `orders` is of the bare type `u64`",
                "`OrderId(u64);`",
                "write `orders: Order by OrderId`",
            ][..],
        ),
        (
            "Ship(OrderId),",
            "Ship(OrderId, bool),",
            &[
                "an argument of the request `Ship` is of the bare type `bool`",
                "a choice whose variants name each case",
                "`AskPayment(OrderId)`",
            ][..],
        ),
        (
            "Payment(id: OrderId),",
            "Payment(id: u64),",
            &["a value of the thing awaited `Payment` is of the bare type `u64`"][..],
        ),
        (
            "Ship(OrderId),",
            "Ship(OrderId, r#bool),",
            &["an argument of the request `Ship` is of the bare type `r#bool`"][..],
        ),
        (
            "Payment(id: OrderId),",
            "Payment(id: OrderId, id: Option<()>),",
            &["a value of the thing awaited `Payment` is of the bare type `()`"][..],
        ),
        (
            "orders: Order by OrderId,",
            "orders: Order by r#u64,",
            &[
                "the key of the table `orders` is of the bare type `r#u64`",
                "`OrderId(u64);`",
            ][..],
        ),
        (
            "/// Payment provider.\n        PaymentProvider,",
            "/// Payment provider.\n        PaymentProvider(bool),",
            &[
                "`PaymentProvider` carries a bare `bool`",
                "a choice whose variants name each case",
            ][..],
        ),
    ] {
        assert!(
            CONTEXT.contains(written),
            "the shop's context holds `{written}`"
        );
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(written, with),
            ),
            parts,
        );
    }
    // In a part: a value of what is awaited.
    let orders = ORDERS.replace("Payment(id: OrderId),", "Payment(id: u64),");
    assert_ne!(orders, ORDERS, "a part holds `Payment(id: OrderId)`");
    says(
        &gathered_refused(gathered(DECLARING, &[&orders, PARCELS])),
        &["a value of the thing awaited `Payment` is of the bare type `u64`"],
    );
}

/// The examples the blocks' messages show for a field (`example: ".."`) and for a form
/// (`.._EXAMPLE`), read from the crate's own files: each string literal, unescaped.
fn examples_of_the_messages() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (file, text) in crate::FILES {
        if !file.ends_with(".rs") || file.ends_with("tests.rs") {
            continue;
        }
        for opening in ["example: \"", "_EXAMPLE: &str = \""] {
            for (at, _) in text.match_indices(opening) {
                let mut literal = String::new();
                let mut chars = text[at + opening.len()..].chars().peekable();
                while let Some(c) = chars.next() {
                    match c {
                        '"' => break,
                        '\\' => match chars.next() {
                            Some('n') => literal.push('\n'),
                            Some('\n') => {
                                while chars.peek().is_some_and(|c| c.is_whitespace()) {
                                    chars.next();
                                }
                            }
                            Some(other) => literal.push(other),
                            None => break,
                        },
                        other => literal.push(other),
                    }
                }
                out.push((file.to_string(), literal));
            }
        }
    }
    out
}

/// `text` with every run of white space one space.
fn one_spaced(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The files of the tool hire, a domain of several bounded contexts, each its own crate.
pub(crate) const HIRE_FILES: [(&str, &str); 9] = [
    (
        "values",
        include_str!("../../../example/hire/values/src/lib.rs"),
    ),
    (
        "members",
        include_str!("../../../example/hire/members/src/lib.rs"),
    ),
    (
        "members-rewards",
        include_str!("../../../example/hire/members/src/rewards.rs"),
    ),
    (
        "bookings",
        include_str!("../../../example/hire/bookings/src/lib.rs"),
    ),
    (
        "courses",
        include_str!("../../../example/hire/courses/src/lib.rs"),
    ),
    (
        "racks",
        include_str!("../../../example/hire/racks/src/lib.rs"),
    ),
    (
        "bookings-tie",
        include_str!("../../../example/hire/bookings-tie/src/lib.rs"),
    ),
    (
        "courses-tie",
        include_str!("../../../example/hire/courses-tie/src/lib.rs"),
    ),
    (
        "hire",
        include_str!("../../../example/hire/hire/src/lib.rs"),
    ),
];

/// What an example of a message shows of the shop or the grammar example, which an author copies:
/// each value or declaration of a name with its fields (`Open { buyer: BuyerId, attempts: .. }`,
/// `RecordPayment { payment: Payment::Succeeded }`), and the head of an aggregate of one state
/// (`Till of one state { takings: Money }`). A name whose fields are elided, `Order { .. }`, shows
/// none.
fn shown(example: &str) -> Vec<String> {
    let mut out = Vec::new();
    for (at, _) in example.match_indices(" {") {
        let before = &example[..at];
        let start = before
            .rfind(|c: char| !(c.is_alphanumeric() || c == '_'))
            .map_or(0, |i| i + 1);
        let name = &before[start..];
        let after = &example[at + 2..];
        let (Some(close), first) = (after.find('}'), name.chars().next()) else {
            continue;
        };
        let elided = after[..close].trim() == "..";
        if first.is_some_and(|c| c.is_uppercase()) && !after[..close].contains('{') && !elided {
            out.push(one_spaced(&example[start..at + 2 + close + 1]));
        }
    }
    for (at, _) in example.match_indices(" of one state ") {
        let start = example[..at]
            .rfind(|c: char| !c.is_alphanumeric())
            .map_or(0, |i| i + 1);
        if let Some(close) = example[at..].find('}') {
            out.push(one_spaced(&example[start..at + close + 1]));
        }
    }
    out
}

/// What a message shows as an example stands in the shop or the grammar example as written there,
/// so that an author who copies it gets a form the example accepts: a value or a declaration of
/// a name with its fields, and the head of an aggregate of one state. A message that still
/// showed the shop's order as `Open { attempts: .. }` after the order gained its buyer is what
/// this catches.
#[test]
fn the_examples_the_messages_show_stand_in_the_examples() {
    let shop = one_spaced(include_str!("../../../example/shop/domain/src/lib.rs"));
    let grammar = one_spaced(&grammar_text());
    // The one form the lender alone shows: an error that carries data.
    let lender = one_spaced(include_str!(
        "../../../example/lender/domain/src/loan/repay.rs"
    ));
    // The forms of a domain of several contexts, which the tool hire's crates alone show.
    let hire = one_spaced(
        &HIRE_FILES
            .iter()
            .map(|(_, text)| *text)
            .collect::<Vec<_>>()
            .join("\n"),
    );
    let examples = examples_of_the_messages();
    assert!(examples.len() > 20, "{examples:?}");
    let mut checked = 0;
    for (file, example) in examples {
        for part in shown(&example) {
            assert!(
                shop.contains(&part)
                    || grammar.contains(&part)
                    || lender.contains(&part)
                    || hire.contains(&part),
                "{file}: the example `{example}` shows `{part}`, which neither the shop, the \
                 grammar example, the lender's repayment nor the tool hire writes"
            );
            checked += 1;
        }
    }
    assert!(checked >= 5, "only {checked} parts were checked");
}

/// The shop's order written with rows of several states, `itself`, and a state nothing is read
/// from written by its name alone: `AGGREGATE` with each repeated row written once.
const AGGREGATE_SHORT: &str = r#"
    /// An order.
    Order {
        /// Open.
        Open { attempts: Attempts } invariant attempts.at_least_one() refuses { attempts: Attempts::NONE },
        /// Paid.
        Paid,
        /// Closed.
        Closed,
    }
    handles: RecordPayment,
    initial: Open { attempts: Attempts::THREE },
    terminal: Paid | Closed,
    steps left {
        Open(order) => order.attempts.count() + 1,
    }
    may become {
        Open(before) => itself(after): after.attempts.at_most(before.attempts),
        Open => Paid | Closed,
    }
"#;

/// A booking whose waiting states share what they hold, with one row for each pair of states.
const BOOKING_LONG: &str = r#"
    /// A booking.
    Booking {
        /// Requested.
        Requested { member: MemberId, due: Day },
        /// Quoted.
        Quoted { member: MemberId, price: Money, due: Day },
        /// Expired.
        Expired { member: MemberId },
    }
    handles: Expire,
    initial: Requested { member: MemberId(1), due: Day(1) },
    terminal: Expired,
    steps left {
        Requested(booking) => booking.due.count() + 1,
        Quoted(booking) => booking.due.count() + 1,
    }
    may become {
        Requested(before) => itself(after): after.member == before.member,
        Requested(before) => Quoted(after): after.member == before.member,
        Requested(before) => Expired(after): after.member == before.member,
        Quoted(before) => itself(after): after.member == before.member,
        Quoted(before) => Expired(after): after.member == before.member,
    }
"#;

/// `BOOKING_LONG` with each row that repeats a text written once, its states joined by `|`.
const BOOKING_SHORT: &str = r#"
    /// A booking.
    Booking {
        /// Requested.
        Requested { member: MemberId, due: Day },
        /// Quoted.
        Quoted { member: MemberId, price: Money, due: Day },
        /// Expired.
        Expired { member: MemberId },
    }
    handles: Expire,
    initial: Requested { member: MemberId(1), due: Day(1) },
    terminal: Expired,
    steps left {
        Requested(booking) | Quoted(booking) => booking.due.count() + 1,
    }
    may become {
        Requested(before) => Quoted(after): after.member == before.member,
        Requested(before) | Quoted(before) => Expired(after): after.member == before.member,
        Requested(before) | Quoted(before) => itself(after): after.member == before.member,
    }
"#;

/// A row of several states holds for each of them: what the block becomes is what one row for
/// each state writes, token for token, with a binding shared by the states, with `itself`, and
/// with a state that holds something written by its name where the row reads nothing of it.
#[test]
fn a_row_of_several_states_becomes_what_one_row_for_each_would() {
    assert_eq!(
        becomes(crate::expand_aggregate, AGGREGATE_SHORT),
        becomes(crate::expand_aggregate, AGGREGATE)
    );
    assert_eq!(
        becomes(crate::expand_aggregate, BOOKING_SHORT),
        becomes(crate::expand_aggregate, BOOKING_LONG)
    );
    holds(
        &becomes(crate::expand_aggregate, BOOKING_SHORT),
        &[
            "Booking::Requested(booking) => booking.due.spec_count() + 1",
            "Booking::Quoted(booking) => booking.due.spec_count() + 1",
            "Booking::Quoted(before) => match *after_aggregate { Booking::Requested(_) => false, Booking::Quoted(after) => after.member == before.member, Booking::Expired(after) => after.member == before.member, }",
        ],
    );
}

/// What a row of several states in `aggregate!` may not say, each refused with what to write.
#[test]
fn aggregate_refuses_a_row_of_several_states_that_does_not_hold_for_each() {
    let cases: [(&str, &str, &[&str]); 10] = [
        // `Open(_)`: a state nothing is read from is written by its name alone.
        (
            "        Open => Paid | Closed,",
            "        Open(_) => Paid | Closed,",
            &[
                "write `Open`, not `Open(_)`",
                "`Open(held)` binds what it holds",
            ],
        ),
        // A name bound and not read.
        (
            "        Open => Paid | Closed,",
            "        Open(before) => Paid | Closed,",
            &[
                "`Open(before)` binds `before`, and nothing here reads it",
                "written by its name alone, `Open`",
            ],
        ),
        // A name bound to a state that holds nothing.
        (
            "        Open => Paid | Closed,",
            "        Open => Paid(paid): paid == paid,\n        Open => Closed,",
            &["`Paid` holds nothing, so a row binds nothing of it: write `Paid`"],
        ),
        (
            "        Open => Paid | Closed,",
            "        Open => itself(_) | Paid | Closed,",
            &["write `itself`, not `itself(_)`"],
        ),
        // A pair written twice, once with `itself`.
        (
            "        Open => Paid | Closed,",
            "        Open => itself | Paid | Closed,",
            &["`may become` names the way from `Open` to `Open` twice"],
        ),
        (
            "        Open => Paid | Closed,",
            "        Open => Paid | Closed,\n        Open => Closed,",
            &["`may become` names the way from `Open` to `Closed` twice"],
        ),
        // A state named twice in `steps left`.
        (
            "        Open(order) => order.attempts.count() + 1,",
            "        Open(order) => order.attempts.count() + 1,\n        Open => 2,",
            &["`steps left` names the state `Open` twice"],
        ),
        // An unknown state in a row of several.
        (
            "        Open => Paid | Closed,",
            "        Open => Paid | Shipped,",
            &["`Shipped` is not a state of `Order`"],
        ),
        // What is kept is said of one state it goes to.
        (
            "        Open => Paid | Closed,",
            "        Open => Paid | Closed: true,",
            &["what an aggregate keeps is said of one state it goes to"],
        ),
        // A state left out of `steps left` is still refused.
        (
            "        Open(order) => order.attempts.count() + 1,",
            "",
            &["`steps left` of `Order` says nothing of the state `Open`"],
        ),
    ];
    for (row, written, said) in cases {
        assert!(AGGREGATE_SHORT.contains(row), "{row}");
        says(
            &refused(
                crate::expand_aggregate,
                &AGGREGATE_SHORT.replace(row, written),
            ),
            said,
        );
    }
    // The states of a row bind one name in each, or none.
    let kept = "        Requested(before) | Quoted(before) => Expired(after): after.member == before.member,";
    assert!(BOOKING_SHORT.contains(kept));
    let cases: [(&str, &[&str]); 5] = [
        (
            "        Requested(before) | Quoted(earlier) => Expired(after): after.member == before.member,",
            &[
                "a row of several states holds for each of them, and binds one name in each, or none",
                "`Requested` binds `before` and `Quoted` binds `earlier`",
                "AwaitingKyc(before) | Scoring(before) => Declined(after)",
                "or give `Quoted` a row of its own",
            ],
        ),
        (
            "        Requested(before) | Quoted => Expired(after): after.member == before.member,",
            &["`Requested` binds `before` and `Quoted` binds nothing"],
        ),
        // A field one of the states does not hold.
        (
            "        Requested(before) | Quoted(before) => Expired(after): after.member == before.member && before.price == before.price,",
            &[
                "this row reads `before.price`, and `Requested` holds no `price`",
                "give `Requested` a row of its own",
            ],
        ),
        // The value read whole, whose type is each state's own.
        (
            "        Requested(before) | Quoted(before) => Expired(after): after.member == before.member && spec_open(before),",
            &["a row of several states reads `before` by its fields, as `before.applicant`"],
        ),
        // What `itself` binds after is read by the fields each state holds.
        (
            "        Requested(before) | Quoted(before) => Expired(after): after.member == before.member,\n        Requested(before) | Quoted(before) => itself(after): after.due == before.due,",
            &["`may become` names the way from `Requested` to `Requested` twice"],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_aggregate,
                &BOOKING_SHORT.replace(kept, written),
            ),
            said,
        );
    }
    // `itself(after)` reads after only what each state of the row holds.
    says(
        &refused(
            crate::expand_aggregate,
            &BOOKING_SHORT.replace(
                "itself(after): after.member == before.member",
                "itself(after): after.price == before.member",
            ),
        ),
        &["this row reads `after.price`, and `Requested` holds no `price`"],
    );
    // Two types of one field.
    says(
        &refused(
            crate::expand_aggregate,
            &BOOKING_SHORT.replace(
                "Quoted { member: MemberId, price: Money, due: Day }",
                "Quoted { member: MemberId, price: Money, due: Week }",
            ),
        ),
        &["this row reads `booking.due`, which `Requested` holds as `Day` and `Quoted` as `Week`"],
    );
}

/// `FROM_FOUR_STATES` with its two rows of one text written once.
const FROM_FOUR_STATES_SHORT: &str = r#"
    /// The clock.
    Expire { today: Day } changes Booking;
    events {
        /// Expired.
        Expired: Requested(booking) => Expired { member: booking.member },
        Expired: Quoted(booking) => Expired { member: booking.member },
    }
    errors: none,
    decide {
        Requested(booking) | Quoted(booking) => if command.today.after(booking.due) { Expired } else { nothing },
        Expired => nothing,
    }
    examples {
        Expired: given Requested { member: MemberId(1), due: Day(8) }, when Expire { today: Day(9) };
        Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when Expire { today: Day(9) };
    }
"#;

/// A row of `decide` of several states that binds one name in each is written once for each
/// state, as one row for each would be; one that binds nothing is one arm of them all.
#[test]
fn a_row_of_decide_of_several_states_is_written_once_for_each() {
    assert_eq!(
        becomes(crate::expand_command, FROM_FOUR_STATES_SHORT),
        becomes(crate::expand_command, FROM_FOUR_STATES)
    );
    holds(
        &becomes(crate::expand_command, COMMAND),
        &["if let Order::Paid { .. } | Order::Closed { .. } = *aggregate { Ok(None) }"],
    );
    let row = "        Requested(booking) | Quoted(booking) => ";
    assert!(FROM_FOUR_STATES_SHORT.contains(row));
    let cases: [(&str, &[&str]); 3] = [
        (
            "        Requested(booking) | Quoted => ",
            &[
                "`Requested` binds `booking` and `Quoted` binds nothing",
                "Requested(booking) | Quoted(booking) => if command.today > booking.due { Expired } else { nothing },",
            ],
        ),
        (
            "        Requested(booking) | Quoted(quote) => ",
            &["`Requested` binds `booking` and `Quoted` binds `quote`"],
        ),
        (
            "        Requested(command) | Quoted(command) => ",
            &["`command` is the name `decide` gives the command it decides"],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_command,
                &FROM_FOUR_STATES_SHORT.replace(row, written),
            ),
            said,
        );
    }
}

/// `FROM_FOUR_STATES_SHORT` with its two lines of `events` of one text written once.
const FROM_FOUR_STATES_ONE_LINE: &str = r#"
    /// The clock.
    Expire { today: Day } changes Booking;
    events {
        /// Expired.
        Expired: Requested(booking) | Quoted(booking) => Expired { member: booking.member },
    }
    errors: none,
    decide {
        Requested(booking) | Quoted(booking) => if command.today.after(booking.due) { Expired } else { nothing },
        Expired => nothing,
    }
    examples {
        Expired: given Requested { member: MemberId(1), due: Day(8) }, when Expire { today: Day(9) };
        Expired: given Quoted { member: MemberId(1), price: Money(5), due: Day(8) }, when Expire { today: Day(9) };
    }
"#;

/// A line of `events` of several states is one arrow from each: what the block becomes is what
/// one line for each would be, each arrow named for its state with an example of its own, and
/// the command's shape names each arrow at the state the line names.
#[test]
fn a_line_of_events_of_several_states_is_one_arrow_from_each() {
    assert_eq!(
        becomes(crate::expand_command, FROM_FOUR_STATES_ONE_LINE),
        becomes(crate::expand_command, FROM_FOUR_STATES_SHORT)
    );
    holds(
        &becomes(crate::expand_command, FROM_FOUR_STATES_ONE_LINE),
        &[
            "pub enum ExpireArrow { ExpiredFromRequested, ExpiredFromQuoted }",
            "if let Booking::Quoted(booking) = aggregate { Booking::Expired(ExpiredBooking { member: booking.member }) }",
        ],
    );
    // A state nothing is read from, in a line that binds nothing.
    let unread = FROM_FOUR_STATES_ONE_LINE.replace(
        "Expired: Requested(booking) | Quoted(booking) => Expired { member: booking.member },",
        "Expired: Requested | Quoted => Expired { member: MemberId(1) },",
    );
    holds(
        &becomes(crate::expand_command, &unread),
        &[
            "if let Booking::Quoted { .. } = aggregate { Booking::Expired(ExpiredBooking { member: MemberId(1) }) }",
        ],
    );
    let Ok(Some(crate::Shape::Command(shape))) =
        crate::shape("command", tokens(FROM_FOUR_STATES_ONE_LINE))
    else {
        panic!("the command has a shape");
    };
    let arrows: Vec<(String, String)> = shape
        .arrows
        .iter()
        .map(|(from, to)| (from.to_string(), to.to_string()))
        .collect();
    assert_eq!(
        arrows,
        [
            ("Requested".to_string(), "Expired".to_string()),
            ("Quoted".to_string(), "Expired".to_string())
        ]
    );
}

/// What a line of `events` of several states may not say, each refused with what to write.
#[test]
fn a_line_of_events_of_several_states_is_refused_where_a_row_would_be() {
    let line = "Expired: Requested(booking) | Quoted(booking) => ";
    assert!(FROM_FOUR_STATES_ONE_LINE.contains(line));
    let cases: [(&str, &[&str]); 5] = [
        // One name bound in each state, or none.
        (
            "Expired: Requested(booking) | Quoted => ",
            &[
                "a line of several states holds for each of them, and binds one name in each, or none",
                "`Requested` binds `booking` and `Quoted` binds nothing",
                "Expired: Requested(booking) | Quoted(booking) => Expired { member: booking.member },",
                "or give `Quoted` a line of its own",
            ],
        ),
        (
            "Expired: Requested(booking) | Quoted(quote) => ",
            &["`Requested` binds `booking` and `Quoted` binds `quote`"],
        ),
        // A state named twice is two arrows from it.
        (
            "Expired: Requested(booking) | Requested(booking) => ",
            &[
                "`Expired` has two arrows from `Requested`: an event has one arrow from each state \
               it starts from, and `Requested` is named before on a line of `Expired`; delete \
               `Requested` from this line, or from the line that names it first",
            ],
        ),
        // A state after every `|`.
        (
            "Expired: Requested(booking) | => ",
            &[
                "`command!`, in the line of `Expired` in `events` of `Expire`: write a state, such as `Open(order)` or `Paid`, not `=>`",
            ],
        ),
        // What the line reads is bound in the states it starts from.
        (
            "Expired: Requested | Quoted => ",
            &[
                "the arrow of `Expired` reads `booking`",
                "write `Requested(name)` to read it",
            ],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_command,
                &FROM_FOUR_STATES_ONE_LINE.replace(line, written),
            ),
            said,
        );
    }
    // Another line of the same event from a state the first names.
    says(
        &refused(
            crate::expand_command,
            &FROM_FOUR_STATES_ONE_LINE.replace(
                "Expired { member: booking.member },\n",
                "Expired { member: booking.member },\n        Expired: Quoted(booking) => Expired { member: booking.member },\n",
            ),
        ),
        &["`Expired` has two arrows from `Quoted`: an event has one arrow from each state it \
           starts from, and `Quoted` is named before on a line of `Expired`; delete `Quoted` from \
           this line, or from the line that names it first"],
    );
    // Each arrow of the line has its example, which starts from its state.
    says(
        &refused(
            crate::expand_command,
            &without(FROM_FOUR_STATES_ONE_LINE, "Expired: given Quoted"),
        ),
        &[
            "the arrow of `Expired` from `Quoted` has no example",
            "`Expired: given <a value of Quoted>, when Expire { .. };`",
        ],
    );
}

/// An arm of a fact of several states that binds one name in each is written once for each
/// state, in a walk and in a read by key, as one arm for each would be; an arm that binds a name
/// and stands for `None` too is refused.
#[test]
fn an_arm_of_a_fact_of_several_states_is_written_once_for_each() {
    let walk = "                Joined(joined) => joined.card == command.card,\n";
    let read = "                Some(Joined) => true,\n";
    assert!(HIRE.contains(walk) && HIRE.contains(read));
    let long = HIRE
        .replace(
            walk,
            "                Joined(held) => held.card == command.card,\n                Rewarded(held) => held.card == command.card,\n",
        )
        .replace(
            read,
            "                Some(Joined(held)) => held.card == command.card,\n                Some(Rewarded(held)) => held.card == command.card,\n",
        );
    let short = HIRE
        .replace(
            walk,
            "                Joined(held) | Rewarded(held) => held.card == command.card,\n",
        )
        .replace(
            read,
            "                Some(Joined(held)) | Some(Rewarded(held)) => held.card == command.card,\n",
        );
    assert_eq!(
        becomes(crate::expand_bounded_context, &short),
        becomes(crate::expand_bounded_context, &long)
    );
    holds(
        &becomes(crate::expand_bounded_context, &short),
        &[
            "Member::Joined(held) => { (held.card) == (command.card) }",
            "Member::Rewarded(held) => { (held.card) == (command.card) }",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE.replace(
                walk,
                "                Joined(held) | Rewarded(other) => held.card == command.card,\n",
            ),
        ),
        &["`Joined` binds `held` and `Rewarded` binds `other`"],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &HIRE
                .replace(
                    read,
                    "                Some(Joined(held)) | None => held.card == command.card,\n",
                )
                .replace(
                    "Some(NotJoined) | None => false",
                    "Some(NotJoined) => false",
                ),
        ),
        &[
            "this arm binds `held` and also stands for `None`",
            "give `None` an arm of its own",
        ],
    );
}

/// A row of `waiting` of several states holds for each: the actor is told the same thing, and
/// the same requests are asked for, in each of them; a state named twice, in one row or in two,
/// is refused, and so are states that bind different names.
#[test]
fn a_row_of_waiting_of_several_states_holds_for_each() {
    let row = "Open => Payment(id: OrderId),";
    assert!(CONTEXT.contains(row));
    let out = becomes(
        crate::expand_bounded_context,
        &CONTEXT.replace(row, "Open | Held => Payment(id: OrderId),"),
    );
    holds(
        &out,
        &[
            "if found is Open { let id = id; Some(Awaited::Payment(id)) } else if found is Held { let id = id; Some(Awaited::Payment(id)) } else { None }",
            "if let Order::Open { .. } = found { let id = id; Some(Awaited::Payment(id)) } else if let Order::Held { .. } = found { let id = id; Some(Awaited::Payment(id)) } else { None }",
            "if found is Open { let id = id; seq![Request::AskPayment(id)] } else if found is Held { let id = id; seq![Request::AskPayment(id)] } else { Seq::empty() }",
        ],
    );
    let cases: [(&str, &[&str]); 3] = [
        (
            "Open | Open => Payment(id: OrderId),",
            &["`Open` of `Order` waits for it already, in this row"],
        ),
        (
            "Open(order) | Held => Payment(id: OrderId),",
            &["`Open` binds `order` and `Held` binds nothing"],
        ),
        (
            "Open(id) | Held(id) => Payment(id: OrderId),",
            &["`id`", "is bound here a second time in this row"],
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(
                crate::expand_bounded_context,
                &CONTEXT.replace(row, written),
            ),
            said,
        );
    }
}

/// A text and a list of the shop, as `value_objects!` takes them.
const TEXT_AND_LIST: &str = r#"
    /// How many of an item.
    Quantity(u16) {
        const NONE = 0;
        fn at_least_one(self) -> bool { self >= 1 }
        fn plus(self, other: Quantity) -> Quantity { if other <= 65535 - self { self + other } else { 65535 } }
    }
    /// One line of an order.
    Line { item: Quantity, quantity: Quantity }
    /// The lines of an order.
    Lines(List<Line>, at most 10);
    /// Where the parcel goes.
    Address(Text);
"#;

/// A text wraps the frame's text and is a key; a list wraps the frame's list, and each operation
/// is the frame's, written for it with its bound, a formula and its code, so that each reads the
/// list through the bound.
#[test]
fn value_objects_writes_a_text_and_a_list_with_the_frames_operations() {
    let out = becomes(crate::expand_value_objects, TEXT_AND_LIST);
    holds(
        &out,
        &[
            "pub struct Address(pub ::trustbelt_domain::text::Text);",
            "impl ::trustbelt_domain::table::Key for Address",
            "pub struct Lines(pub ::trustbelt_domain::list::List<Line>);",
            "pub const EMPTY: Lines = Lines(::trustbelt_domain::list::List::EMPTY);",
            "pub open spec fn spec_with(self, element: Line) -> Lines { Lines(self.0.spec_with(element, 10usize)) }",
            "pub fn with(self, element: Line) -> (out: Lines) ensures out == self.spec_with(element), { Lines(self.0.with(element, 10usize)) }",
            "pub open spec fn spec_count(self) -> nat { self.0.spec_count(10usize) }",
            "{ self.0.is_empty(10usize) }",
            "pub fn is_empty(self) -> (out: bool) ensures out == self.spec_is_empty(),",
            "pub open spec fn spec_is_full(self) -> bool { self.0.spec_is_full(10usize) }",
            "pub open spec fn spec_has(self, element: Line) -> bool { self.0.spec_any(|held: Line| held == element, 10usize) }",
            "pub open spec fn spec_all(self, holds: spec_fn(Line) -> bool) -> bool { self.0.spec_all(holds, 10usize) }",
            "{ self.0.all(test, Ghost(holds), 10usize) }",
            "pub open spec fn spec_sum<A>(self, start: A, add: spec_fn(A, Line) -> A) -> A { self.0.spec_sum(start, add, 10usize) }",
            "{ self.0.sum(start, add, Ghost(added), 10usize) }",
            "pub open spec fn spec_without(self, holds: spec_fn(Line) -> bool) -> Lines { Lines(self.0.spec_without(holds, 10usize)) }",
            "{ Lines(self.0.without(test, Ghost(holds), 10usize)) }",
            "pub open spec fn spec_replacing(self, holds: spec_fn(Line) -> bool, by: spec_fn(Line) -> Line) -> Lines { Lines(self.0.spec_replacing(holds, by, 10usize)) }",
            "{ Lines(self.0.replacing(test, Ghost(holds), make, Ghost(by), 10usize)) }",
            "pub open spec fn spec_first(self, holds: spec_fn(Line) -> bool, otherwise: Line) -> Line { self.0.spec_first(holds, otherwise, 10usize) }",
            "{ self.0.first(test, Ghost(holds), otherwise, 10usize) }",
        ],
    );
    // A measure is a formula only, and a list is no key.
    assert!(!out.contains("pubfncount("), "{out}");
    assert!(!out.contains("KeyforLines"), "{out}");
}

/// A text takes nothing more and no operation; a list states the most it holds, from 1 to the
/// frame's capacity, and holds values of the domain; and neither is named as the frame's types.
#[test]
fn value_objects_refuses_a_text_or_a_list_written_otherwise() {
    for (text, parts) in [
        (
            "/// A name.\n Name(Text) { fn len(self) -> Count { .. } }",
            &[
                "`Name` is a text, which takes no constants and no operations",
                "no length, no characters and no way to join two",
            ][..],
        ),
        (
            "/// A name.\n Name(Text, at most 10);",
            &["a text holds nothing more: write it `Name(Text);`"][..],
        ),
        (
            "/// Lines.\n Lines(List<Line>);",
            &[
                "a list states the most it holds",
                "`Lines(List<Line>, at most 10);`",
                "at most 32",
            ][..],
        ),
        (
            "/// Lines.\n Lines(List<Line>, 10);",
            &["a list states the most it holds after `at most`"][..],
        ),
        (
            "/// Lines.\n Lines(List<Line>, at most 0);",
            &["a list holds at least one element and at most 32"][..],
        ),
        (
            "/// Lines.\n Lines(List<Line>, at most 33);",
            &[
                "at most 32, the frame's `list::CAPACITY`",
                "a table of the bounded context, one aggregate for each, keyed by their owner and a number",
                "`instalments: Instalment by InstalmentKey`",
            ][..],
        ),
        (
            "/// Lines.\n Lines(List<Line>, at most 10) { const NONE = 0; }",
            &[
                "`Lines` is a list, which takes no constants and no operations",
                "`with`, `count`",
            ][..],
        ),
        (
            "/// Flags.\n Flags(List<bool>, at most 3);",
            &[
                "`Flags` holds the bare type `bool`",
                "a choice whose variants name each case",
            ][..],
        ),
        (
            "/// Counts.\n Counts(List<u8>, at most 3);",
            &[
                "`Counts` holds the bare type `u8`",
                "`Count(u8);`",
                "`Counts(List<Count>, at most 10);`",
            ][..],
        ),
        (
            "/// Names.\n Names(List<Text>, at most 3);",
            &[
                "`Names` holds `Text`, the frame's own type",
                "`Name(Text);`",
                "`Names(List<Name>, at most 10);`",
            ][..],
        ),
        (
            "/// Grid.\n Grid(List<List<Row>>, at most 3);",
            &[
                "`Grid` holds `List`, a collection",
                "declare what it holds as a value of its own",
            ][..],
        ),
        (
            "/// Names.\n Names(Vec<Name>);",
            &[
                "`Names(Vec<Name>)` wraps a collection",
                "`Names(List<Line>, at most 10);`",
            ][..],
        ),
        (
            "/// A text.\n Text(u64);",
            &["a value of the domain is not called `Text`"][..],
        ),
        (
            "/// A list.\n List { first: Line }",
            &["a value of the domain is not called `List`"][..],
        ),
    ] {
        says(&refused(crate::expand_value_objects, text), parts);
    }
}

/// The frame's text and list are values of the block only: a field, a parameter or what a request
/// holds never names them bare, and a map, a set and a type of the clock are refused there too,
/// each with what to write.
#[test]
fn a_bare_text_a_list_a_map_a_set_or_a_clock_is_refused_where_a_domain_holds_a_value() {
    for (bare, parts) in [
        (
            "Text",
            &["is of the bare type `Text`", "`Attempts(Text);`"][..],
        ),
        (
            "List<Line>",
            &[
                "is of the bare type `List`",
                "`Attempts(List<..>, at most 10);`",
            ][..],
        ),
        (
            "Vec<Line>",
            &["is of the bare type `Vec`", "A list has a type of its own"][..],
        ),
        (
            "[Line; 3]",
            &["is of the bare type `[..]`", "at most 10);`"][..],
        ),
        (
            "Map<ItemId, Money>",
            &[
                "is of the bare type `Map`",
                "A domain holds no map",
                "`orders: Order by OrderId`",
                "read by its key with `first`",
            ][..],
        ),
        (
            "std::collections::HashSet<ItemId>",
            &[
                "is of the bare type `HashSet`",
                "A domain holds no set",
                "`has`",
            ][..],
        ),
        (
            "std::time::Instant",
            &[
                "is of the bare type `Instant`",
                "A domain reads no clock",
                "`Day(u32);`",
            ][..],
        ),
    ] {
        let text = AGGREGATE.replace(
            "Open { attempts: Attempts }",
            &format!("Open {{ attempts: {bare} }}"),
        );
        says(&refused(crate::expand_aggregate, &text), parts);
    }
    // A value of the domain called `Map` or `Set`, without type arguments, is a value like any.
    let text = AGGREGATE
        .replace(
            "Open { attempts: Attempts }",
            "Open { attempts: Attempts, set: Set }",
        )
        .replace(
            "initial: Open { attempts: Attempts::THREE },",
            "initial: Open { attempts: Attempts::THREE, set: Set::NONE },",
        );
    assert!(crate::expand_aggregate(tokens(&text)).is_ok());
}

/// A condition or a sum over a list is written once, and becomes its formula, and as code a
/// closure that ensures it gives that formula, with the formula again beside it.
#[test]
fn a_condition_and_a_sum_over_a_list_are_written_as_a_formula_and_as_code() {
    let code = crate::formula::code(&tokens(
        "command.lines.all(|line: Line| line.quantity.at_least_one())",
    ));
    holds(
        &code.to_string().replace(' ', ""),
        &[
            "command.lines.all(|line: Line| -> (found: bool) ensures found == (line.quantity.spec_at_least_one()), { line.quantity.at_least_one() }, Ghost(|line: Line| line.quantity.spec_at_least_one()))",
        ],
    );
    let code = crate::formula::code(&tokens(
        "order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| total.plus(line.quantity))",
    ));
    holds(
        &code.to_string().replace(' ', ""),
        &[
            "order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| -> (found: Quantity) ensures found == (total.spec_plus(line.quantity)), { total.plus(line.quantity) }, Ghost(|total: Quantity, line: Line| total.spec_plus(line.quantity)))",
        ],
    );
    let formula = crate::formula::formula(&tokens(
        "order.lines.any(|line: Line| line.quantity.at_least_one())",
    ));
    holds(
        &formula.to_string().replace(' ', ""),
        &["order.lines.spec_any(|line: Line| line.quantity.spec_at_least_one())"],
    );
}

/// A list without the elements that satisfy a condition, and a list with them replaced, are
/// written once: as a formula, and as code with each closure written as code that ensures its
/// formula, and the formula again beside it; what replaces an element gives an element.
#[test]
fn a_list_without_some_elements_or_with_them_replaced_is_written_as_a_formula_and_as_code() {
    let code = crate::formula::code(&tokens(
        "order.lines.without(|line: Line| line.quantity.at_least_one())",
    ));
    holds(
        &code.to_string().replace(' ', ""),
        &[
            "order.lines.without(|line: Line| -> (found: bool) ensures found == (line.quantity.spec_at_least_one()), { line.quantity.at_least_one() }, Ghost(|line: Line| line.quantity.spec_at_least_one()))",
        ],
    );
    let written = "order.lines.replacing(|line: Line| line.item == command.item, |line: Line| Line { item: line.item, quantity: line.quantity.plus(command.quantity) })";
    holds(
        &crate::formula::code(&tokens(written))
            .to_string()
            .replace(' ', ""),
        &[
            "order.lines.replacing(|line: Line| -> (found: bool) ensures found == (line.item == command.item), { line.item == command.item }, Ghost(|line: Line| line.item == command.item), |line: Line| -> (found: Line) ensures found == (Line { item: line.item, quantity: line.quantity.spec_plus(command.quantity) }), { Line { item: line.item, quantity: line.quantity.plus(command.quantity) } }, Ghost(|line: Line| Line { item: line.item, quantity: line.quantity.spec_plus(command.quantity) }))",
        ],
    );
    holds(
        &crate::formula::formula(&tokens(written))
            .to_string()
            .replace(' ', ""),
        &[
            "order.lines.spec_replacing(|line: Line| line.item == command.item, |line: Line| Line { item: line.item, quantity: line.quantity.spec_plus(command.quantity) })",
        ],
    );
}

/// A command that takes elements off a list or replaces them proves that each event lands with
/// the frame's lemmas of those operations, which carry an invariant over every element; a command
/// that does neither is proved as before.
#[test]
fn a_command_that_changes_a_list_proves_its_events_land_with_the_lemmas_of_a_list() {
    let lemmas = "broadcastuse::trustbelt_domain::list::group_list;";
    let plain = becomes(crate::expand_command, COMMAND);
    assert!(!plain.contains(lemmas), "{plain}");
    for written in [
        "order.lines.without(|line: Line| line.quantity.at_least_one()).is_empty()",
        "order.lines.replacing(|line: Line| line.quantity.at_least_one(), |line: Line| line).is_empty()",
    ] {
        let text = COMMAND.replace(
            "order.attempts.more_than_one()",
            &format!("order.attempts.more_than_one() && {written}"),
        );
        let out = becomes(crate::expand_command, &text);
        holds_in(&out, "prooffnevent_lands(", &[lemmas]);
    }
}

/// Example data writes a text with its content and a list with its elements, which a formula
/// holds as the frame's text of those bytes and as the empty list with each element added.
#[test]
fn example_data_writes_a_text_with_its_content_and_a_list_with_its_elements() {
    let formula = crate::formula::formula(&tokens(
        r#"Open { address: Address("ab"), lines: Lines([Line { item: ItemId(1), quantity: Quantity(2) }, Line { item: ItemId(3), quantity: Quantity(4) }]), none: Lines([]) }"#,
    ));
    holds(
        &formula.to_string().replace(' ', ""),
        &[
            "Address(::trustbelt_domain::text::Text::spec_written(::vstd::seq::Seq::<u8>::empty().push(97u8).push(98u8)))",
            "Lines::EMPTY.spec_with(Line { item: ItemId(1), quantity: Quantity(2) }).spec_with(Line { item: ItemId(3), quantity: Quantity(4) })",
            "none: Lines::EMPTY }",
        ],
    );
}

/// A block whose example data writes a text starts each proof of it with the frame's lemmas that
/// tell two texts apart, so that an example in which two texts differ verifies; a block that
/// writes none, a doc comment aside, is proved as before.
#[test]
fn a_proof_of_example_data_that_writes_a_text_tells_two_texts_apart() {
    let apart = "broadcastuse::trustbelt_domain::text::group_written;";
    let addressed = |text: &str| {
        text.replace(
            "{ attempts: Attempts::",
            "{ address: Address(\"12 Mill Lane\"), attempts: Attempts::",
        )
    };
    for (block, expand, text, proofs) in [
        (
            "command",
            crate::expand_command as Expand,
            COMMAND,
            &["example_walks_its_arrow", "example_gives_its_error"][..],
        ),
        (
            "aggregate",
            crate::expand_aggregate as Expand,
            AGGREGATE,
            &["refused_example_is_refused"][..],
        ),
        (
            "scenario",
            crate::expand_scenario as Expand,
            SCENARIO,
            &["given_is_steady", "a_paid_order"][..],
        ),
    ] {
        let plain = becomes(expand, text);
        assert!(!plain.contains(apart), "{block}: {plain}");
        // The aggregate's state holds the address its values give.
        let written = addressed(text).replace(
            "Open { attempts: Attempts }",
            "Open { address: Address, attempts: Attempts }",
        );
        assert!(
            written.contains("Address(\"12 Mill Lane\")"),
            "{block}: {written}"
        );
        let out = becomes(expand, &written);
        // Each proof, up to the next: its head, its conditions and its body.
        let each: Vec<&str> = out.split("prooffn").skip(1).collect();
        for proof in proofs {
            let found = each
                .iter()
                .find(|one| one.starts_with(&format!("{proof}(")))
                .unwrap_or_else(|| panic!("{block}: no `{proof}` in {out}"));
            assert!(
                found.contains(apart),
                "{block}: `{proof}` uses no `{apart}`: {found}"
            );
        }
        if block == "scenario" {
            assert!(each.iter().all(|one| one.contains(apart)), "{out}");
        }
    }
}

/// A closure over a list names the type of each parameter, and takes as many as its operation
/// gives it; a fact's walk of a table takes none, since the block knows the table.
#[test]
fn a_closure_over_a_list_that_names_no_type_is_refused() {
    let text = AGGREGATE.replace(
        "invariant attempts.at_least_one()",
        "invariant attempts.at_least_one() && lines.all(|line| line.quantity.at_least_one())",
    );
    says(
        &refused(crate::expand_aggregate, &text),
        &[
            "a closure over a list names the type of what it binds, as a `forall` does",
            "`lines.all(|line: Line| line.quantity.at_least_one())`",
        ],
    );
    let text = AGGREGATE.replace(
        "invariant attempts.at_least_one()",
        "invariant lines.sum(Quantity::NONE, |line: Line| line.quantity).at_least_one()",
    );
    says(
        &refused(crate::expand_aggregate, &text),
        &["`.sum` over a list takes the start and a closure of the total so far and an element"],
    );
    // `without` takes one closure of an element, which names its type; `replacing` takes two,
    // the condition and what replaces an element, each of one element that names its type.
    for (written, said) in [
        (
            "lines.without(|line| line.quantity.at_least_one()).is_empty()",
            &[
                "a closure over a list names the type of what it binds",
                "`lines.without(|line: Line| line.item == command.item)`",
            ][..],
        ),
        (
            "lines.without(|total: Quantity, line: Line| line.quantity.at_least_one()).is_empty()",
            &[
                "`.without` over a list takes a closure of an element: `lines.without(|line: Line| line.item == command.item)`",
            ][..],
        ),
        (
            "lines.replacing(|line: Line| line.quantity.at_least_one()).is_empty()",
            &[
                "`.replacing` over a list takes two closures of an element: the condition an element to replace satisfies, then what replaces it",
                "`rack.tools.replacing(|held: Tool| held.id == command.tool, |held: Tool| Tool { id: held.id, rate: command.rate })`",
            ][..],
        ),
        (
            "lines.replacing(|line: Line| line.quantity.at_least_one(), Line::NONE).is_empty()",
            &["`.replacing` over a list takes two closures of an element"][..],
        ),
        (
            "lines.replacing(|line: Line| line.quantity.at_least_one(), |line| line).is_empty()",
            &[
                "a closure over a list names the type of what it binds",
                "`rack.tools.replacing(|held: Tool| held.id == command.tool,",
            ][..],
        ),
    ] {
        let text = AGGREGATE.replace(
            "invariant attempts.at_least_one()",
            &format!("invariant attempts.at_least_one() && {written}"),
        );
        says(&refused(crate::expand_aggregate, &text), said);
    }
    // In a bounded context, a table walked by a fact is a bare name and names no type.
    let tables = vec![proc_macro2::Ident::new(
        "members",
        proc_macro2::Span::call_site(),
    )];
    assert!(
        crate::fields::typed_closures(
            &tokens("members.any(|member| match member { Joined(held) => held.card == command.card, NotJoined => false })"),
            &tables,
        )
        .is_ok()
    );
    assert!(
        crate::fields::typed_closures(
            &tokens("command.cards.any(|card| card == command.card)"),
            &tables
        )
        .is_err()
    );
}

/// The capacity the block holds a list's bound to is the frame's.
#[test]
fn the_capacity_of_a_list_is_the_frames() {
    let frame = include_str!("../../trustbelt-domain/src/list.rs");
    let stated = format!(
        "pub const CAPACITY: usize = {};",
        crate::value_objects::LIST_CAPACITY
    );
    assert!(
        frame.contains(&stated),
        "the frame's list does not state `{stated}`"
    );
}

/// That the assertion of `function` that begins with `assertion` carries a message that begins with
/// `message`, written just before it, so that Verus prints the message where the assertion fails.
fn told_before(out: &str, signature: &str, message: &str, assertion: &str) {
    let written = function(out, signature);
    let (message, assertion) = (message.replace(' ', ""), assertion.replace(' ', ""));
    let opening = "#[verifier::custom_err(\"";
    let found = written.match_indices(opening).any(|(at, _)| {
        let after = &written[at + opening.len()..];
        after.starts_with(&message)
            && after
                .find("\")]")
                .is_some_and(|close| after[close + "\")]".len()..].starts_with(&assertion))
    });
    assert!(
        found,
        "no `{message}` before `{assertion}` in `{signature}`: {written}"
    );
}

/// Each obligation a block writes at the author's line is an assertion with a message of its own,
/// in the block's words: what the failure means and what to write. The other tests read what the
/// blocks become without the messages; this one reads them.
#[test]
fn each_assertion_at_the_authors_line_says_what_its_failure_means() {
    let aggregate = told(crate::expand_aggregate, AGGREGATE);
    for (signature, message, assertion) in [
        (
            "proof fn refused_example_is_refused(invariant: OrderInvariant)",
            "the value `refuses` writes for `Open` keeps the invariant of `Open`: write a value of `Open` that the invariant refuses; an invariant no value breaks says nothing, and is deleted with its `refuses`",
            "assert(!<Order as ::trustbelt_domain::aggregate::Aggregate>::keeps(",
        ),
        (
            "proof fn transition_is_transitive(self, middle: Self, last: Self)",
            "`may become` is not transitive from `Open`: a way from `Open` followed by a way on from the state it leads to must itself be a way from `Open`",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::transition(&self, &last));",
        ),
        (
            "proof fn advances(aggregate: Order, command: RecordPayment, event: RecordPaymentEvent)",
            "an event of `RecordPayment` from `Open` does not lower `steps left`: each event leaves `Order` with fewer steps left, so that the process ends",
            "assert(<Order as ::trustbelt_domain::process::Process>::rank(",
        ),
        (
            "proof fn initial_is_consistent()",
            "the value `initial` writes breaks the invariant of `Open`: the aggregate before its first event is a value of its state like any other, and keeps that state's invariant; write a value of `Open` that keeps it",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(&<Order as ::trustbelt_domain::aggregate::Aggregate>::initial()));",
        ),
        (
            "proof fn evolved_is_a_transition(self, event: OrderEvent)",
            "an event of `RecordPayment` takes `Order` along no way of `may become`: each arrow of the events of `RecordPayment`, from every value of the state it starts from and not only from one that keeps the state's invariant, is a way of `may become` whose condition holds",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::transition(&self,",
        ),
        (
            "proof fn transition_is_reflexive(self)",
            "`may become` does not let `Open` stay as it is: a command that decides nothing leaves the aggregate as it was, so every state may become itself",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::transition(&self, &self));",
        ),
        (
            "proof fn terminal_exactly_at_rank_zero(self)",
            "`Paid` is `terminal`, where the block writes 0 steps left: a process is in a terminal state exactly where no step is left",
            "assert((<Order as ::trustbelt_domain::process::Process>::rank(&self) == 0)",
        ),
        (
            "proof fn terminal_exactly_at_rank_zero(self)",
            "the steps left in `Open` here can be 0, and `Open` is not `terminal`: a process is in a terminal state exactly where no step is left",
            "assert((<Order as ::trustbelt_domain::process::Process>::rank(&self) == 0)",
        ),
    ] {
        told_before(&aggregate, signature, message, assertion);
    }

    let command = told(crate::expand_command, COMMAND);
    let consistent = "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(";
    for (signature, message, assertion) in [
        (
            "proof fn event_lands(aggregate: Order, command: RecordPayment, event: RecordPaymentEvent)",
            "the arrow of `FailedWithAttemptsLeft` from `Open` builds a value of `Open` that breaks the invariant of `Open`: write the arrow so that what it builds keeps that invariant, or reject in `decide` the commands that would break it",
            consistent,
        ),
        (
            "proof fn event_lands(aggregate: Order, command: RecordPayment, event: RecordPaymentEvent)",
            "the event `Paid` from `Open` does not lead to `Paid`, as its arrow says; the block writes what the event does from the arrow, so the fault is the block's, not the text's: report it at https://github.com/trustbelt/trustbelt/issues",
            "assert(Self::along(RecordPaymentArrow::Paid,",
        ),
        (
            "proof fn example_walks_its_arrow(arrow: RecordPaymentArrow)",
            "the example of `ClosedOnLastAttempt` starts from a value of `Open` that breaks the invariant of `Open`: write an aggregate that keeps it",
            consistent,
        ),
        (
            "proof fn example_walks_its_arrow(arrow: RecordPaymentArrow)",
            "the example of `ClosedOnLastAttempt` does not walk its arrow: `decide`, given the aggregate and the command the example writes, does not give `ClosedOnLastAttempt` from `Open` to `Closed`; write an example that does, or change `decide`",
            "assert(Self::decided(&Self::example(arrow).0, &Self::example(arrow).1) matches Ok(Some(event))",
        ),
    ] {
        told_before(&command, signature, message, assertion);
    }
    let errors = told(crate::expand_command, ERRORS_CARRYING);
    for (message, assertion) in [
        (
            "the example of `reject Closed` starts from a value of `NotRequested` that breaks the invariant of `NotRequested`",
            "assert(<Booking as ::trustbelt_domain::aggregate::Aggregate>::consistent(",
        ),
        (
            "the example of `reject Closed` is not rejected with `Closed` and what the example says it carries: `decide`, given the aggregate and the command the example writes, decides otherwise; write an example that `decide` rejects so, or change `decide`",
            "assert(Self::decided(",
        ),
        (
            "the example of `reject NotAMember` is not rejected with `NotAMember`: `decide`",
            "assert(Self::decided(",
        ),
    ] {
        told_before(
            &errors,
            "proof fn example_gives_its_error(kind: AskErrorKind)",
            message,
            assertion,
        );
    }

    let context = told(crate::expand_bounded_context, CONTEXT);
    for (signature, message, assertion) in [
        (
            "proof fn unsound_example_is_unsound(invariant: ShopInvariant)",
            "the `Order::Paid` written here in the context `paid_orders_are_packed` refuses breaks the invariant of its state: the context written after `refuses` is steady",
            "assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(&Order::Paid));",
        ),
        (
            "proof fn unsound_example_is_unsound(invariant: ShopInvariant)",
            "the context written after `refuses` keeps `paid_orders_are_packed`: write a steady context that `paid_orders_are_packed` refuses; if none can be written, `paid_orders_are_packed` follows from the invariants of the states, or holds of every context, and says nothing of its own: delete it",
            "assert(!paid_orders_are_packed(example));",
        ),
        (
            "proof fn lemma_record_payment_asks_for_what_waits(self, id: OrderId, command: RecordPayment, at: int)",
            "the row `RecordPayment::FailedWithAttemptsLeft` of `policies` does not send what `waiting` asks: its event leaves `Order` in a state that waits (`Open` is asked by `AskPayment(id)`), and the row sends each request that state is asked by, under the aggregate's key, among whatever else it issues; add it, as in `RecordPayment::FailedWithAttemptsLeft => outside AskPayment(id);`. A request need not be sent again only where it is still open: `Order` waited for it before the step, with the same arguments, and `RecordPayment` does not answer it (`RecordPayment` answers `AskPayment`, after `answered by` in `requests`, so its event closes it)",
            "assert(::trustbelt_domain::context::sends::<Shop>(",
        ),
        (
            "proof fn initial_is_sound()",
            "the context before anything happened, each table empty and each aggregate alone as its `initial` writes it, breaks `paid_orders_are_packed`: an invariant holds from the start",
            "assert(paid_orders_are_packed(<Shop as ::trustbelt_domain::context::BoundedContext>::initial()));",
        ),
    ] {
        told_before(&context, signature, message, assertion);
    }

    let carried = told(crate::expand_scenario, AFTER_PLACING);
    for (signature, message, assertion) in [
        (
            "pub proof fn facts_hold()",
            "the facts `RecordPayment` carries are false of the context it meets: write a `given` they are true of, or end the scenario `untrue`",
            "assert(<<External as ::trustbelt_domain::context::Commands>::Context as ::trustbelt_domain::context::BoundedContext>::truthful(",
        ),
        (
            "pub proof fn a_paid_order()",
            "`PaymentProvider` may not send `RecordPayment`: its `sent by` leaves `PaymentProvider` out, or asks another value of it; name an actor it permits, or end the scenario `unauthorized`",
            "assert(a_paid_order::actor().may_send(a_paid_order::command()));",
        ),
        (
            "pub proof fn then_holds()",
            "`RecordPayment` is rejected, or carried out otherwise than `then:` says: the context the command ends in is not the one `then:` writes",
            "assert(::trustbelt_domain::context::carried(",
        ),
        (
            "pub proof fn then_holds_one_by_one()",
            "`orders` is not what the command leaves in it: write in `then:` each aggregate the chain changes or creates in `orders`, under its key, as the chain leaves it",
            "assert(done.context.orders =~= a_paid_order::then().orders);",
        ),
        (
            "pub proof fn then_holds_one_by_one()",
            "the context the command ends in is not the one `then:` writes: the chain changes a table or a list `then` does not name",
            "assert(done.context.same_fields(a_paid_order::then()));",
        ),
        (
            "pub proof fn then_names_what_changed()",
            "this is what `orders` held under `OrderId(7)` in `given`, and `then` lists only the aggregates the command changed or created: delete the row",
            "assert(!((a_paid_order::given()).orders.contains_key(OrderId(7))",
        ),
        (
            "pub proof fn events_holds_one_by_one()",
            "`RecordPayment` is rejected, or carried out otherwise than `events:` says",
            "assert(::trustbelt_domain::context::carried(",
        ),
        (
            "pub proof fn outside_holds()",
            "`RecordPayment` is rejected, or carried out otherwise than `outside:` says",
            "assert(::trustbelt_domain::context::carried(",
        ),
        (
            "pub proof fn later_holds_one_by_one()",
            "`RecordPayment` is rejected, or its chain puts a command off, and the scenario writes no `later`: write after `outside` each command the policies put off",
            "assert(::trustbelt_domain::context::carried(",
        ),
        (
            "pub proof fn reply_holds()",
            "`RecordPayment` is rejected, or carried out otherwise than `reply:` says",
            "assert(::trustbelt_domain::context::carried(",
        ),
    ] {
        told_before(&carried, signature, message, assertion);
    }
    let nothing = told(
        crate::expand_scenario,
        &PLACING.replace(
            "then:     Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::THREE } } },",
            "then:     nothing,",
        ),
    );
    told_before(
        &nothing,
        "pub proof fn then_holds()",
        "the command changes the context, and `then: nothing` says it changes nothing: name in `then:` what the chain changes",
        "assert(done.context.same_fields(an_order_is_placed::then()));",
    );
    let kept = told(
        crate::expand_scenario,
        &AFTER_PLACING.replace(
            "then:     Shop { orders: { OrderId(7) => Order::Paid }, parcels: { OrderId(7) => Parcel::Packed } },",
            "then:     Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } },",
        ),
    );
    for (message, assertion) in [
        (
            "`..before` keeps what the aggregate held in `given`, and it was no `Order::Open` there: write the aggregate whole",
            "assert((a_paid_order::given()).orders.contains_key(OrderId(7))",
        ),
        (
            "this is what `attempts` held in `given`: beside `..before`, write only the fields that changed; delete it",
            "assert(((a_paid_order::given()).orders[OrderId(7)])->Open_0.attempts != Attempts::TWO);",
        ),
    ] {
        told_before(
            &kept,
            "pub proof fn then_names_what_changed()",
            message,
            assertion,
        );
    }

    let rejected = told(crate::expand_scenario, REJECTING);
    let elsewhere = told(
        crate::expand_scenario,
        &REJECTING.replace(
            "rejected: AcceptOffer::HasOpenLoan,",
            "rejected: ChainRejected,",
        ),
    );
    told_before(
        &elsewhere,
        "pub proof fn rejected_elsewhere()",
        "`decide` of `AcceptOffer` rejects the command itself, in the aggregate it meets: name the error it gives, `rejected: AcceptOffer::<error>`, with what the error carries; `rejected: ChainRejected` is for a command rejected outside its own decision (a command the chain issues at once is rejected, and the whole command with it)",
        "assert(!(<Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(",
    );
    for (signature, message, assertion) in [
        (
            "pub proof fn error_holds()",
            "`decide` of `AcceptOffer` does not reject the command with `HasOpenLoan` in the aggregate it meets: write a `given` or a command that it rejects so, or name the error `decide` gives",
            "assert(<Lender as ::trustbelt_domain::context::Meets<AcceptOffer>>::meets(",
        ),
        (
            "pub proof fn given_is_steady()",
            "the `Application::Declined` written here in the context `supposing` writes breaks the invariant of its state: a scenario starts from a steady context",
            "assert(<Application as ::trustbelt_domain::aggregate::Aggregate>::consistent(",
        ),
        (
            "pub proof fn rejected_for_an_open_loan()",
            "`AcceptOffer` is not rejected with `AcceptOffer::HasOpenLoan`: it is carried out, with every command that follows it at once, or rejected for another reason",
            "assert(::trustbelt_domain::context::carried(",
        ),
    ] {
        told_before(&rejected, signature, message, assertion);
    }
    told_before(
        &elsewhere,
        "pub proof fn rejected_for_an_open_loan()",
        "`AcceptOffer` is not rejected with `ChainRejected`: it is carried out, with every command that follows it at once, or rejected for another reason",
        "assert(::trustbelt_domain::context::carried(",
    );
    let untrue = told(
        crate::expand_scenario,
        &REJECTING.replace("rejected: AcceptOffer::HasOpenLoan,", "untrue,"),
    );
    told_before(
        &untrue,
        "pub proof fn rejected_for_an_open_loan()",
        "the facts `AcceptOffer` carries are true of the context it meets, and the scenario says `untrue`: write a `given` they are false of",
        "assert(!<Lender as ::trustbelt_domain::context::BoundedContext>::truthful(",
    );
    let turned_away = told(
        crate::expand_scenario,
        "#[doc = \"The shop may not record a payment.\"] turned_away { when: Shop sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded }, unauthorized, }",
    );
    told_before(
        &turned_away,
        "pub proof fn turned_away()",
        "`Shop` may send `RecordPayment`, and the scenario says `unauthorized`: name an actor that `sent by` of `RecordPayment` leaves out",
        "assert(!turned_away::actor().may_send(turned_away::command()));",
    );
    let twice = told(
        crate::expand_scenario,
        &PLACING.replace(
            "OrderId(7) => Order::Open { attempts: Attempts::THREE } }",
            "OrderId(7) => Order::Open { attempts: Attempts::THREE }, OrderId::SEVEN => Order::Paid }",
        ),
    );
    told_before(
        &twice,
        "pub proof fn writes_each_key_once()",
        "this key of `orders` in the context `then:` writes is the same value as `OrderId(7)` written before it, so `orders` would hold one entry where the text shows two: write each key once",
        "assert(OrderId::SEVEN != OrderId(7));",
    );
}

/// A token left out inside a field is refused at its place in the block's words, with the line
/// written as the block takes it; an error of `syn` in the author's Rust says where it stands.
#[test]
fn a_token_left_out_is_refused_in_the_blocks_words() {
    let without_arrow = AGGREGATE.replace(
        "Open(order) => order.attempts.count() + 1,",
        "Open(order) order.attempts.count() + 1,",
    );
    assert_eq!(
        refused(crate::expand_aggregate, &without_arrow),
        "`aggregate!`, in a row of `steps left` of `Order`: write `=>` after the states, not `order`. \
         For example:\n    Open(order) => order.attempts.count() + 1,"
    );
    let without_invariant = AGGREGATE.replace(
        "invariant attempts.at_least_one()",
        "invariant attempts.at_least_one(,)",
    );
    says(
        &refused(crate::expand_aggregate, &without_invariant),
        &["`aggregate!`, in the invariant of `Open`: ", "For example:"],
    );
}

/// What a row reads through the name it binds: a closure, an arm of a `match` or a `let` that
/// binds the name again reads another value under it, which is no read of the row's.
#[test]
fn a_name_bound_again_reads_another_value() {
    let name = proc_macro2::Ident::new("order", proc_macro2::Span::call_site());
    let read = tokens(
        "order.a + x.all(|order: Line| order.b) + x.sum(N, |t: Q, order: Line| t.plus(order.g)) \
         + match y { Some(order) => order.c, None => order.d } \
         + { let order = order.e; order.f }",
    );
    let mut out = Vec::new();
    crate::aggregate::field_reads(&read, &name, &mut out);
    let fields: Vec<String> = out
        .into_iter()
        .map(|read| read.map_or_else(|_| "whole".to_string(), |field| field.to_string()))
        .collect();
    assert_eq!(fields, ["a", "d", "e"]);
}

/// One spelling of a state nothing is read from, its bare name, in every block that reads a state
/// as a pattern: `Open(_)` is refused with the bare name, and a name bound and not read is refused
/// too, so that a binding always says that something of the state is read.
#[test]
fn a_state_nothing_is_read_from_is_written_by_its_name_alone_everywhere() {
    let underscore = "write `Open`, not `Open(_)`";
    let unread = "`Open(order)` binds `order`, and nothing here reads it";
    let cases: [(Expand, &str, &str, &str, &str); 7] = [
        // `decide`.
        (
            crate::expand_command,
            COMMAND,
            "Paid | Closed => nothing,",
            "Paid(_) | Closed => nothing,",
            "write `Paid`, not `Paid(_)`",
        ),
        // A line of `events`.
        (
            crate::expand_command,
            COMMAND,
            "Paid: Open => Paid,",
            "Paid: Open(_) => Paid,",
            underscore,
        ),
        (
            crate::expand_command,
            COMMAND,
            "Paid: Open => Paid,",
            "Paid: Open(order) => Paid,",
            unread,
        ),
        // A row of `waiting`.
        (
            crate::expand_bounded_context,
            CONTEXT,
            "Open => Payment(id: OrderId)",
            "Open(_) => Payment(id: OrderId)",
            underscore,
        ),
        (
            crate::expand_bounded_context,
            CONTEXT,
            "Open => Payment(id: OrderId)",
            "Open(order) => Payment(id: OrderId)",
            unread,
        ),
        // An arm of a fact.
        (
            crate::expand_bounded_context,
            HIRE,
            "Some(Joined) => true,",
            "Some(Joined(_)) => true,",
            "write `Joined`, not `Joined(_)`",
        ),
        (
            crate::expand_bounded_context,
            HIRE,
            "Some(Joined) => true,",
            "Some(Joined(member)) => true,",
            "`Joined(member)` binds `member`, and nothing here reads it",
        ),
    ];
    for (expand, text, from, to, said) in cases {
        assert!(text.contains(from), "{from}");
        says(&refused(expand, &text.replacen(from, to, 1)), &[said]);
    }
    // `decide`, with a binding no branch reads.
    says(
        &refused(
            crate::expand_command,
            &COMMAND.replace(
                "Paid | Closed => nothing,",
                "Paid | Closed => nothing,\n        Open(order) => nothing,",
            ),
        ),
        &[unread],
    );
    // The pattern the block writes fits a state that holds something and one that holds nothing.
    holds(
        &becomes(crate::expand_command, COMMAND),
        &["if let Order::Paid { .. } | Order::Closed { .. } = *aggregate { Ok(None) }"],
    );
}

/// A row of `policies` names the fields of its event it reads, by their names, and the event alone
/// where it reads none; the block writes `..` for the rest, so `..`, empty braces, a field it
/// does not read and a field bound under another name are refused.
#[test]
fn a_row_of_policies_names_the_fields_it_reads_and_nothing_else() {
    let row = "Collect::Collected { member, price } =>";
    assert!(HIRE.contains(row));
    let cases: [(&str, &str); 4] = [
        (
            "Collect::Collected { member, price, .. } =>",
            "write `Collect::Collected { member, price }`, without `..`",
        ),
        (
            "Collect::Collected { .. } =>",
            "write `Collect::Collected`, without `..`",
        ),
        (
            "Collect::Collected {} =>",
            "a row that reads nothing of its event names the event alone, `Collect::Collected => ..`",
        ),
        (
            "Collect::Collected { member, price, card } =>",
            "the row of `Collect::Collected` names `card`, and nothing it issues reads it",
        ),
    ];
    for (written, said) in cases {
        says(
            &refused(crate::expand_bounded_context, &HIRE.replace(row, written)),
            &[said],
        );
    }
    // The block writes the pattern that passes over the fields the row does not name.
    holds(
        &becomes(crate::expand_bounded_context, HIRE),
        &["BookingEvent::Collect(CollectEvent::Collected { member, price, .. }) =>"],
    );
}

/// A field `from facts` is the context's, not the sender's: the command does not write the marker
/// that a row of `facts: none`, an `internal` row and a row of `policies` take, and every other
/// command writes it; `from` is followed by `facts`.
#[test]
fn a_field_from_facts_takes_the_marker_of_a_command_of_the_senders_fields_away() {
    let pack = "
    /// Pack.
    Pack { stock: Stock } creates Parcel;
    events {
        /// Packed.
        Packed: NotPacked => Packed,
    }
    errors: none,
    decide { NotPacked => Packed, }
    examples { Packed: given NotPacked, when Pack { stock: Stock::InStock }; }
";
    holds(
        &becomes(crate::expand_command, pack),
        &["impl ::trustbelt_domain::decider::NoFieldFromFacts for Pack {}"],
    );
    let from_facts = becomes(
        crate::expand_command,
        &pack.replace("stock: Stock }", "stock: Stock from facts }"),
    );
    assert!(!from_facts.contains("NoFieldFromFacts"), "{from_facts}");
    holds(&from_facts, &["pub struct Pack { pub stock: Stock }"]);
    // It says instead which fields are the sender's, which a reading of its facts gives back as
    // they came: none here, and the note beside the stock below.
    holds(
        &from_facts,
        &[
            "impl ::trustbelt_domain::decider::FieldsFromFacts for Pack { open spec fn sent_alike(self, other: Self) -> bool { true } }",
        ],
    );
    holds(
        &becomes(
            crate::expand_command,
            &pack.replace("stock: Stock }", "stock: Stock from facts, note: Note }"),
        ),
        &[
            "impl ::trustbelt_domain::decider::FieldsFromFacts for Pack { open spec fn sent_alike(self, other: Self) -> bool { self.note == other.note } }",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &pack.replace("stock: Stock }", "stock: Stock from sender }"),
        ),
        &[
            "`facts` after `from`: `stock: Stock from facts` says the value is read from the context",
        ],
    );
}

/// A command that carries nothing is written by its name alone, in its head, in an example, in a
/// row of `policies` and in a scenario; `Pack {}` is refused with `Pack`, and the block writes a
/// unit struct.
#[test]
fn a_command_that_carries_nothing_is_written_by_its_name_alone() {
    let pack = "
    /// Pack.
    Pack creates Parcel;
    events {
        /// Packed.
        Packed: NotPacked => Packed,
    }
    errors: none,
    decide { NotPacked => Packed, }
    examples { Packed: given NotPacked, when Pack; }
";
    holds(
        &becomes(crate::expand_command, pack),
        &[
            "pub struct Pack;",
            "PackArrow::Packed => (Parcel::NotPacked, Pack)",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &pack.replace("Pack creates", "Pack {} creates"),
        ),
        &[
            "`Pack {}` carries nothing",
            "write `Pack creates <aggregate>;`",
        ],
    );
    says(
        &refused(
            crate::expand_command,
            &pack.replace("when Pack;", "when Pack {};"),
        ),
        &[
            "`Pack {}` carries nothing: a command that carries nothing is written by its name alone, `Pack`",
        ],
    );
    says(
        &refused(
            crate::expand_bounded_context,
            &CONTEXT.replace("now Pack(id),", "now Pack(id) {},"),
        ),
        &["`Pack {}` carries nothing", "`Pack(id)`"],
    );
}

/// A command that creates its aggregate is decided only in its initial state, where the frame
/// asks it: `decide` has that one row, its arrows start there and its examples are given it, and
/// the block writes nothing for every other state, which the frame never asks; it implements
/// `Creates`, and a command that changes `Changes`.
#[test]
fn a_command_that_creates_is_decided_in_its_initial_state_alone() {
    let place = "
    /// Place.
    PlaceOrder { quantity: Quantity } creates Order;
    events {
        /// Placed.
        Placed { quantity: Quantity }: NotPlaced => Open { attempts: Attempts::THREE },
    }
    errors {
        /// Nothing ordered.
        NothingOrdered,
    }
    decide {
        NotPlaced => if command.quantity.is_nothing() { reject NothingOrdered } else { Placed { quantity: command.quantity } },
    }
    examples {
        Placed:                given NotPlaced, when PlaceOrder { quantity: Quantity(2) };
        reject NothingOrdered: given NotPlaced, when PlaceOrder { quantity: Quantity(0) };
    }
";
    let out = becomes(crate::expand_command, place);
    holds(
        &out,
        &[
            "impl ::trustbelt_domain::decider::Creates for PlaceOrder {}",
            "if let Order::NotPlaced { .. } = *aggregate { if command.quantity.spec_is_nothing() { Err(PlaceOrderError::NothingOrdered) } else { Ok(Some(PlaceOrderEvent::Placed { quantity: command.quantity })) } } else { Ok(None) }",
            "PlaceOrderEvent::Placed { quantity: _ } => if let Order::NotPlaced { .. } = aggregate { Order::Open(OpenOrder { attempts: Attempts::THREE }) } else { aggregate }",
        ],
    );
    holds(
        &becomes(crate::expand_command, COMMAND),
        &["impl ::trustbelt_domain::decider::Changes for RecordPayment {}"],
    );
    let why = "`PlaceOrder` creates `Order`, so the frame decides it only where no `Order` stands under its key yet";
    let cases: [(&str, &str, &str); 4] = [
        (
            "    }\n    examples {",
            "        Open => nothing,\n    }\n    examples {",
            "`decide` has the one row of `NotPlaced`, and the block writes what the frame never asks; delete `Open` from `decide`",
        ),
        (
            "NotPlaced => if",
            "NotPlaced | Open => if",
            "delete `Open` from `decide`",
        ),
        (
            "}: NotPlaced => Open { attempts: Attempts::THREE },",
            "}: NotPlaced => Open { attempts: Attempts::THREE },\n        Placed { quantity: Quantity }: Open => Open { attempts: Attempts::THREE },",
            "each of its events starts from `NotPlaced`, the state `decide` names; start `Placed` from `NotPlaced`",
        ),
        (
            "reject NothingOrdered: given NotPlaced,",
            "reject NothingOrdered: given Open { attempts: Attempts::THREE },",
            "its examples are given `NotPlaced`, where it is decided; write `given NotPlaced`",
        ),
    ];
    for (from, to, said) in cases {
        assert!(place.contains(from), "{from}");
        says(
            &refused(crate::expand_command, &place.replacen(from, to, 1)),
            &[why, said],
        );
    }
    says(
        &refused(
            crate::expand_command,
            &place.replace(" creates Order;", " Order;"),
        ),
        &[
            "`creates` and the aggregate `PlaceOrder` creates, or `changes` and the aggregate it changes",
        ],
    );
}

/// The examples of a command may name a value once, `let open = ..;`, and use the name or merge
/// it, `Open { attempts: Attempts::ONE, ..open }`: what the block becomes is what the values
/// written out give, token for token. A name used once or never, a name of a capital or of a word
/// of the block, a `let` below a row, a merge of a name no `let` gives or of a value of another
/// kind, and a merge under which every field is written again are refused.
#[test]
fn a_value_named_once_in_examples_is_put_in_place_before_anything_is_read() {
    let written_out = "
    /// Pay.
    RecordPayment { payment: Payment, by: BuyerId } changes Order;
    events {
        /// Paid.
        Paid: Open => Paid,
        /// Failed.
        Failed: Open(order) => Open { attempts: order.attempts.one_fewer(), lines: order.lines },
    }
    errors: none,
    decide {
        Open => if command.payment == Payment::Succeeded { Paid } else { Failed },
        Paid => nothing,
    }
    examples {
        Paid:   given Open { attempts: Attempts::THREE, lines: Lines::EMPTY }, when RecordPayment { payment: Payment::Succeeded, by: BuyerId(1) };
        Failed: given Open { attempts: Attempts::ONE, lines: Lines::EMPTY }, when RecordPayment { payment: Payment::Failed, by: BuyerId(1) };
    }
";
    let named = written_out.replace(
        "        Paid:   given Open { attempts: Attempts::THREE, lines: Lines::EMPTY }, when RecordPayment { payment: Payment::Succeeded, by: BuyerId(1) };
        Failed: given Open { attempts: Attempts::ONE, lines: Lines::EMPTY }, when RecordPayment { payment: Payment::Failed, by: BuyerId(1) };",
        "        let open = Open { attempts: Attempts::THREE, lines: Lines::EMPTY };
        let pay = RecordPayment { payment: Payment::Succeeded, by: BuyerId(1) };

        Paid:   given open, when pay;
        Failed: given Open { attempts: Attempts::ONE, ..open }, when RecordPayment { payment: Payment::Failed, ..pay };",
    );
    assert_ne!(named, written_out);
    assert_eq!(
        becomes(crate::expand_command, &named),
        becomes(crate::expand_command, written_out)
    );
    let cases: [(&str, &str, &str); 8] = [
        (
            "given open, when pay;",
            "given Open { attempts: Attempts::THREE, lines: Lines::EMPTY }, when pay;",
            "the value `let open` names is used once",
        ),
        (
            "let pay =",
            "let unused = Open { attempts: Attempts::TWO, lines: Lines::EMPTY };\n        let pay =",
            "the value `let unused` names is never used: delete it",
        ),
        (
            "let open =",
            "let Open =",
            "a name of `let` is written in lower case, as `open`",
        ),
        ("let pay =", "let given =", "`given` is a word of the block"),
        (
            "        Paid:   given open, when pay;",
            "        Paid:   given open, when pay;\n        let late = Paid;",
            "a `let` stands at the top of the block, before the first row",
        ),
        (
            "..open }, when",
            "..opened }, when",
            "`..opened` merges a value a `let` names at the top of the block, and no `let` names `opened`",
        ),
        (
            "Payment::Failed, ..pay }",
            "Payment::Failed, ..open }",
            "`..open` merges `open`, a value of `Open`, into one of `RecordPayment`",
        ),
        (
            "Attempts::ONE, ..open }",
            "Attempts::ONE, lines: Lines::EMPTY, ..open }",
            "every field of `open` is written again here, so `..open` merges nothing",
        ),
    ];
    for (from, to, said) in cases {
        assert!(named.contains(from), "{from}");
        says(
            &refused(crate::expand_command, &named.replacen(from, to, 1)),
            &[said],
        );
    }
}

/// An arrow takes a closure over a list: the names the closure binds are not read from outside
/// it, so the arrow reads the event's field and the state it starts from, and a name read inside
/// the closure that is neither is still found.
#[test]
fn an_arrow_reads_no_name_a_closure_binds() {
    let read = |written: &str| -> Vec<String> {
        crate::command::names_read(&tokens(written))
            .iter()
            .map(ToString::to_string)
            .collect()
    };
    assert_eq!(
        read("rack.tools.without(|held: Tool| held.id == tool)"),
        ["rack", "tool"]
    );
    assert_eq!(
        read(
            "rack.tools.replacing(|held: Tool| held.id == tool, |held: Tool| Tool { id: held.id, rate })"
        ),
        ["rack", "tool", "rate"]
    );
    // `||` between two conditions binds nothing.
    assert_eq!(read("paid || late"), ["paid", "late"]);
    // What the decision reads is not the arrow's: `command` is read, and refused by the block.
    assert_eq!(
        read("rack.tools.without(|held: Tool| held.id == command.tool)"),
        ["rack", "command"]
    );
}

/// `first` gives one element of a list, found by a condition, or what the decision writes where
/// none satisfies it: written as code twice, the condition as code and as a formula, and as its
/// formula; and refused where it is not given its condition and what it gives otherwise.
#[test]
fn the_first_element_is_written_as_a_formula_and_as_code() {
    let written = "rack.tools.first(|held: Tool| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate";
    holds(
        &crate::formula::code(&tokens(written))
            .to_string()
            .replace(' ', ""),
        &[
            "rack.tools.first(|held: Tool| -> (found: bool) ensures found == (held.id == command.tool), { held.id == command.tool }, Ghost(|held: Tool| held.id == command.tool), Tool { id: command.tool, rate: command.rate }).rate",
        ],
    );
    holds(
        &crate::formula::formula(&tokens(written))
            .to_string()
            .replace(' ', ""),
        &[
            "rack.tools.spec_first(|held: Tool| held.id == command.tool, Tool { id: command.tool, rate: command.rate }).rate",
        ],
    );
    let lemmas = "broadcastuse::trustbelt_domain::list::group_list;";
    let text = COMMAND.replace(
        "order.attempts.more_than_one()",
        "order.attempts.more_than_one() && order.lines.first(|line: Line| line.quantity.at_least_one(), Line { item: ItemId(1), quantity: Quantity(1) }).quantity.at_least_one()",
    );
    holds_in(
        &becomes(crate::expand_command, &text),
        "prooffnevent_lands(",
        &[lemmas],
    );
    for written in [
        "lines.first(|line: Line| line.quantity.at_least_one()).quantity.at_least_one()",
        "lines.first(|line| line.quantity.at_least_one(), Line::NONE).quantity.at_least_one()",
        "lines.first(Line::NONE, |line: Line| line.quantity.at_least_one()).quantity.at_least_one()",
        "lines.first(|line: Line| line.quantity.at_least_one(), |line: Line| line).quantity.at_least_one()",
    ] {
        let text = AGGREGATE.replace(
            "invariant attempts.at_least_one()",
            &format!("invariant attempts.at_least_one() && {written}"),
        );
        let said = refused(crate::expand_aggregate, &text);
        assert!(
            said.contains("`.first` over a list takes a closure of an element")
                || said.contains("a closure over a list names the type of what it binds"),
            "{said}"
        );
        says(
            &said,
            &["`rack.tools.first(|held: Tool| held.id == command.tool, Tool { id:"],
        );
    }
}

/// An arrow of `command!` that names a lemma by hand (`, proved by lemma_..`) calls it with the
/// aggregate before the event and after it, before the assertion of the invariant, which stays
/// the block's; a line from several states calls it for each arrow.
#[test]
fn an_arrow_calls_the_lemma_it_names_before_the_invariant_it_asserts() {
    let out = becomes(
        crate::expand_command,
        &COMMAND.replace(
            "Open(order) => Open { attempts: order.attempts.one_fewer() },",
            "Open(order) => Open { attempts: order.attempts.one_fewer() }, proved by lemma_one_fewer_is_at_least_one,",
        ),
    );
    holds(
        &out,
        &[
            "if aggregate is Open { lemma_one_fewer_is_at_least_one(aggregate, <Order as ::trustbelt_domain::aggregate::Aggregate>::evolved(aggregate, Self::aggregate_event(event)),); assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::consistent(",
        ],
    );
    assert_eq!(
        out.matches("lemma_one_fewer_is_at_least_one(").count(),
        1,
        "the lemma is called at its arrow alone"
    );
}

/// `proved by` after an arrow is a clause after a comma, with `by`, naming a lemma: anything
/// else is refused where it stands.
#[test]
fn an_arrow_refuses_proved_by_without_its_comma_its_by_or_a_lemma() {
    let line = "Open(order) => Open { attempts: order.attempts.one_fewer() },";
    for (written, message) in [
        (
            "Open(order) => Open { attempts: order.attempts.one_fewer() } proved by lemma_x,",
            "`proved by` is a clause after a comma, as in a row of `commands`: write `, proved by lemma_..` after the arrow of `FailedWithAttemptsLeft`",
        ),
        (
            "Open(order) => Open { attempts: order.attempts.one_fewer() }, proved lemma_x,",
            "`by` after `proved`, then the lemma written by hand",
        ),
        (
            "Open(order) => Open { attempts: order.attempts.one_fewer() }, proved by fewer,",
            "`proved by` names a lemma written by hand, a `proof fn` whose name begins with `lemma_`, not `fewer`",
        ),
    ] {
        says(
            &refused(crate::expand_command, &COMMAND.replace(line, written)),
            &[message],
        );
    }
}

/// A command of `handles` and a row of `steps left` that name a lemma by hand call it with the
/// aggregate before the event and after it, before the assertion the block writes there.
#[test]
fn handles_and_steps_left_call_the_lemma_each_names_before_its_assertion() {
    let out = becomes(
        crate::expand_aggregate,
        &AGGREGATE
            .replace(
                "handles: RecordPayment,",
                "handles: RecordPayment, proved by lemma_paying_goes_along,",
            )
            .replace(
                "Open(order) => order.attempts.count() + 1,",
                "Open(order) => order.attempts.count() + 1, proved by lemma_fewer_attempts,",
            ),
    );
    holds(
        &out,
        &[
            "OrderEvent::RecordPayment(_) => { lemma_paying_goes_along(self, <Order as ::trustbelt_domain::aggregate::Aggregate>::evolved(self, event)); assert(<Order as ::trustbelt_domain::aggregate::Aggregate>::transition(&self,",
            "lemma_fewer_attempts(aggregate, <Order as ::trustbelt_domain::aggregate::Aggregate>::evolved(aggregate, <RecordPayment as ::trustbelt_domain::decider::Decider>::aggregate_event(event),),); assert(<Order as ::trustbelt_domain::process::Process>::rank(",
        ],
    );
    // Without a lemma, the block writes what it wrote before.
    let plain = becomes(crate::expand_aggregate, AGGREGATE);
    assert!(
        !plain.contains("lemma_"),
        "no lemma is called where none is named"
    );
}

/// `proved by` in `handles` and in `steps left` is refused without its comma, and where it names
/// no lemma.
#[test]
fn handles_and_steps_left_refuse_proved_by_without_its_comma_or_a_lemma() {
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(
                "handles: RecordPayment,",
                "handles: RecordPayment proved by lemma_x,",
            ),
        ),
        &["write `, proved by lemma_..` after the command `RecordPayment` in `handles`"],
    );
    says(
        &refused(
            crate::expand_aggregate,
            &AGGREGATE.replace(
                "Open(order) => order.attempts.count() + 1,",
                "Open(order) => order.attempts.count() + 1, proved by fewer,",
            ),
        ),
        &["a `proof fn` whose name begins with `lemma_`, not `fewer`"],
    );
}

/// An operation that names a lemma by hand calls it first in its code, with `self` and each
/// number it reads as the `int` it holds; its formula is as before.
#[test]
fn an_operation_calls_the_lemma_it_names_first_in_its_code() {
    let out = becomes(
        crate::expand_value_objects,
        &VALUE_OBJECTS.replace(
            "fn one_fewer(self) -> Attempts {",
            "fn one_fewer(self) -> Attempts proved by lemma_one_fewer_stays_within {",
        ),
    );
    holds(
        &out,
        &[
            "pub fn one_fewer(self) -> (out: Attempts) ensures out == self.spec_one_fewer(), { Attempts({ proof { lemma_one_fewer_stays_within(self.0 as int); } if self.0 > Attempts::NONE.0",
        ],
    );
    let out = becomes(
        crate::expand_value_objects,
        &VALUE_OBJECTS.replace(
            "fn up_to_three(self, other: Attempts) -> bool {",
            "fn up_to_three(self, other: Attempts) -> bool proved by lemma_up_to_three {",
        ),
    );
    holds(
        &out,
        &[
            "{ { proof { lemma_up_to_three(self.0 as int, other.0 as int); } other.0 <= Attempts::THREE.0 - self.0 } }",
        ],
    );
}

/// `proved by` on an operation stands with no comma before it, names a lemma, and is refused on
/// a measure, which has no code.
#[test]
fn an_operation_refuses_proved_by_after_a_comma_on_a_measure_or_without_a_lemma() {
    for (written, message) in [
        (
            "fn one_fewer(self) -> Attempts, proved by lemma_x {",
            "an operation stands in no list, so no comma comes before `proved by`",
        ),
        (
            "fn one_fewer(self) -> Attempts proved by fewer {",
            "a `proof fn` whose name begins with `lemma_`, not `fewer`",
        ),
        (
            "fn one_fewer(self) -> Attempts proved lemma_x {",
            "`by` after `proved`, then the lemma written by hand",
        ),
    ] {
        says(
            &refused(
                crate::expand_value_objects,
                &VALUE_OBJECTS.replace("fn one_fewer(self) -> Attempts {", written),
            ),
            &[message],
        );
    }
    says(
        &refused(
            crate::expand_value_objects,
            &VALUE_OBJECTS.replace(
                "fn count(self) -> nat { self }",
                "fn count(self) -> nat proved by lemma_x { self }",
            ),
        ),
        &[
            "`count` gives a measure, a formula only, which has no code and so nothing to prove: delete `proved by lemma_x`",
        ],
    );
}

/// Each obligation an author's line can fail for want of an argument says, after what the
/// failure means where the block is wrong, that a lemma by hand may give it, how its statement
/// reads and where it is named.
#[test]
fn each_obligation_that_can_want_an_argument_says_how_to_give_one() {
    let command = told(crate::expand_command, COMMAND);
    holds(
        &command,
        &[
            "Where every command `decide` lets through keeps it, Verus needs an argument it does not find alone (a product of two numbers, a helper that calls itself): write a lemma by hand that gives it, `proof fn lemma_failed_with_attempts_left_keeps_the_invariant(before: Order, after: Order)`, and name it after the arrow: `FailedWithAttemptsLeft: .. => .., proved by lemma_failed_with_attempts_left_keeps_the_invariant,`",
        ],
    );
    let aggregate = told(crate::expand_aggregate, AGGREGATE);
    holds(
        &aggregate,
        &[
            "Where every arrow meets it, Verus needs an argument it does not find alone (a product of two numbers, a helper that calls itself): write a lemma by hand that gives it, `proof fn lemma_record_payment_goes_along_a_way(before: Order, after: Order)`, and name it after the command in `handles`: `RecordPayment, proved by lemma_record_payment_goes_along_a_way,`",
            "Where every event `decide` gives lowers them, Verus needs an argument it does not find alone (a product of two numbers, a helper that calls itself): write a lemma by hand that gives it, `proof fn lemma_open_has_fewer_steps_left(before: Order, after: Order)`, and name it after the row of `Open`: `Open => .., proved by lemma_open_has_fewer_steps_left,`",
        ],
    );
    let values = told(crate::expand_value_objects, VALUE_OBJECTS);
    holds(
        &values,
        &[
            "Where the condition before it already keeps the result inside, Verus needs an argument it does not find alone (a product, a quotient): write a lemma by hand that gives it, `proof fn lemma_one_fewer_stays_within(..)`, which takes `self` and each parameter as the operation reads them, a number as the `int` it holds, and name it after what `one_fewer` gives: `fn one_fewer(..) -> .. proved by lemma_one_fewer_stays_within { .. }`",
        ],
    );
}

/// The `bounded_context!` block of a file of the tool hire, by its crate.
fn hire_context(name: &str) -> String {
    let block = |name: &str| {
        let text = HIRE_FILES
            .iter()
            .find(|(crate_, _)| *crate_ == name)
            .map(|(_, text)| *text)
            .unwrap_or_else(|| panic!("no crate {name} in the tool hire"));
        crate::reference::inside(text, "bounded_context")
            .unwrap_or_else(|| panic!("no `bounded_context!` in {name}"))
            .to_string()
    };
    // The members are written in parts: the context gathered, as the compiler hands it on.
    if name == "members" {
        return format!(
            "@gathered [] {{ {} }} {{ {} }}",
            block("members"),
            block("members-rewards")
        );
    }
    block(name)
}

/// The refusal of a block, in whatever words it opens with.
fn refusal(input: TokenStream) -> String {
    crate::expand_bounded_context(input)
        .expect_err("refused")
        .to_string()
}

/// The line a refusal points at, in the text of the block it was read from.
fn refused_line(input: TokenStream) -> usize {
    crate::expand_bounded_context(input)
        .expect_err("refused")
        .span()
        .start()
        .line
}

/// The line of a text that holds `words`, counted from one.
fn line_of(text: &str, words: &str) -> usize {
    text.lines()
        .position(|line| line.contains(words))
        .unwrap_or_else(|| panic!("no `{words}` in the text"))
        + 1
}

/// Each limit of a tie and a `joins` is refused at the author's word, with what to write instead.
#[test]
fn ties_refuse_each_limit_at_the_authors_word() {
    let tie = hire_context("bookings-tie");
    let row = "Collect::Collected { member } => now Reward(member);";
    assert!(tie.contains(row));
    let refused = |row_now: &str| {
        refusal(gathered_hire(
            &tie.replace(row, row_now),
            &["bookings", "members"],
        ))
    };
    // Each refused at the word of the author it is about.
    for (written, word) in [
        (
            "Collect::Collected { member } => attempt Reward(member);",
            "attempt Reward",
        ),
        (
            "Collect::Collected { member } => later Reward(member) because HotAggregate;",
            "later Reward",
        ),
        (
            "Collect::Collected { member } => each member, |one: MemberId| now Reward(one);",
            "each member",
        ),
    ] {
        let text = tie.replace(row, written);
        assert_eq!(
            refused_line(gathered_hire(&text, &["bookings", "members"])),
            line_of(&text, word),
            "{written}"
        );
    }
    says(
        &refused("Collect::Collected { member } => attempt Reward(member);"),
        &[
            "a tie issues into another context at once and in whole, `now`, and attempts nothing there",
            "now Reward(..)",
        ],
    );
    says(
        &refused("Collect::Collected { member } => later Reward(member) because HotAggregate;"),
        &[
            "a tie puts nothing off into another context",
            "whose own policy puts `Reward` off",
        ],
    );
    says(
        &refused("Collect::Collected { member } => each member, |one: MemberId| now Reward(one);"),
        &["a tie issues one command for each entry it names, and no `each`"],
    );
    // A fact that walks a whole table of another context.
    let fact = "(command.membership == Membership::Member) == match members.get(command.member) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        }";
    assert!(tie.contains(fact), "the fact of `Ask`");
    says(
        &refusal(gathered_hire(
            &tie.replace(
                fact,
                "(command.membership == Membership::Member) == members.any(|member| match member {\n            Joined | Rewarded => true,\n            NotJoined => false,\n        })",
            ),
            &["bookings", "members"],
        )),
        &["the fact of `Ask` walks a whole table of another context", "a question that context opens"],
    );
    // An entry of the left whose chain reaches a row of the tie.
    let courses = hire_context("courses").replace(
        "    open: nothing,",
        "    open {\n        tables: none,\n        questions: none,\n        entries {\n            /// Awards a seat.\n            Award(id) where match seats.get(id) {\n                Some(Finished) => true,\n                Some(NotTaken) | Some(Taken) | Some(Awarded) | None => false,\n            };\n        }\n        stage: none,\n        stands: nothing,\n    }",
    );
    let shown = |first: &str, named: &[(&str, &str)]| {
        let first = tokens(first);
        let mut out = quote::quote! { @shown [] { #first } };
        for (crate_, text) in named {
            let path =
                proc_macro2::Ident::new(&crate_.replace('-', "_"), proc_macro2::Span::call_site());
            let block = tokens(text);
            out.extend(quote::quote! { { #path { #block } } });
        }
        out
    };
    says(
        &refusal(shown(
            &hire_context("courses-tie"),
            &[("courses", &courses), ("members", &hire_context("members"))],
        )),
        &[
            "the chain of `Award`, an entry `Courses` opens, reaches this row",
            "an entry's chain stays in its context",
        ],
    );
    // An invariant across three contexts.
    let racks = hire_context("racks").replace(
        "    open: nothing,",
        "    open {\n        tables: tools,\n        questions: none,\n        entries: none,\n        stage: none,\n        stands: nothing,\n    }",
    );
    let three = hire_context("courses-tie")
        .replace(
            "tie of Courses to Members;",
            "tie of Courses to Members, Racks;",
        )
        .replace(
            "Taken(seat) => spec_has_joined(members, seat.member),",
            "Taken(seat) => spec_has_joined(members, seat.member) && tools.has(ToolId(1)),",
        );
    says(
        &refusal(shown(
            &three,
            &[
                ("courses", &hire_context("courses")),
                ("members", &hire_context("members")),
                ("racks", &racks),
            ],
        )),
        &[
            "`seats_are_taken_by_members` reads the tables of 2 contexts after `Courses`",
            "state it pairwise",
        ],
    );
    assert_eq!(
        refused_line(shown(
            &three,
            &[
                ("courses", &hire_context("courses")),
                ("members", &hire_context("members")),
                ("racks", &racks)
            ],
        )),
        line_of(&three, "seats_are_taken_by_members:"),
    );
    // More contexts than a `joins` joins.
    let rows: String = (0..61)
        .map(|n| {
            if n == 60 {
                format!("        C{n},\n")
            } else {
                format!("        C{n} untied,\n")
            }
        })
        .collect();
    let big = format!("/// A domain too large.\nBig joins {{\n{rows}}}\ntheorems: none,");
    assert_eq!(refused_line(tokens(&big)), line_of(&big, "C60,"));
    says(
        &refusal(tokens(&big)),
        &[
            "`Big` joins 61 contexts, and a `joins` joins at most 60",
            "`joins` of joins is not built",
        ],
    );
    // A `joins` of joins: the joined context gives out no macro a `joins` reads, but one that says so.
    let joined = expanded_text(gathered_hire(
        &hire_context("hire"),
        &[
            "bookings",
            "bookings-tie",
            "courses",
            "courses-tie",
            "racks",
            "members",
        ],
    ));
    holds(&joined, &["macro_rules!Hire", "compile_error!"]);
}

/// A tie or a `joins` gathered with the blocks of the crates it names, as the macros of their
/// names hand it back: each under the name of its crate.
fn gathered_hire(first: &str, named: &[&str]) -> TokenStream {
    let first = tokens(first);
    let mut out = quote::quote! { @shown [] { #first } };
    for crate_ in named {
        let path =
            proc_macro2::Ident::new(&crate_.replace('-', "_"), proc_macro2::Span::call_site());
        let block = tokens(&hire_context(crate_));
        out.extend(quote::quote! { { #path { #block } } });
    }
    out
}

fn expanded_text(input: TokenStream) -> String {
    crate::expand_bounded_context(input)
        .unwrap_or_else(|error| panic!("refused: {error}"))
        .to_string()
        .replace(' ', "")
}

fn refused_with(input: TokenStream) -> String {
    let message = crate::expand_bounded_context(input)
        .expect_err("refused")
        .to_string();
    assert!(
        message.starts_with('`'),
        "a refusal in `syn`'s words, not the block's: {message}"
    );
    message
}

/// A context that writes `open` gives the frame's `Open`, `Joinable` and `Completes`, a method of
/// its port for each question, the proof of each entry the block proves, and the macro of its
/// name that carries its text to a tie; one that does not write `open` gives none of them.
#[test]
fn open_writes_what_a_context_opens_and_the_macro_that_carries_it() {
    let members = expanded_text(tokens(&hire_context("members")));
    for part in [
        "impl::trustbelt_domain::both::OpenforMembers",
        "::trustbelt_domain::work::JoinableforMembersWorking<R>",
        "::trustbelt_domain::work::CompletesforMembersWorking<R>",
        "fnhas_joined(",
        "lemma_reward_is_entered",
        "lemma_certify_is_entered",
        "#[macro_export]macro_rules!Members",
        "a_member_joins::history().push(a_member_joins::command())",
        "pubstructMembersRead{",
        "pubstructHasJoinedAsked{",
    ] {
        assert!(
            members.contains(part),
            "`{part}` is not in what `open` writes"
        );
    }
    let bookings = expanded_text(tokens(&hire_context("bookings")));
    assert!(bookings.contains("impl::trustbelt_domain::both::OpenforBookings"));
    // `facts: tied` leaves the field free in the context alone: no fact, no reading of it.
    assert!(!bookings.contains("ReadsFacts<Ask>"));
    let shop = expanded_text(tokens(CONTEXT));
    for part in ["both::Open", "Joinable", "Completes", "macro_rules!"] {
        assert!(
            !shop.contains(part),
            "a context without `open` writes `{part}`"
        );
    }
}

/// A tie becomes the call of its left's macro, which gathers the contexts it names; gathered, it
/// is the tie's type, its formulas, the proofs of `Joint` and `Link`, the block's proof of a direct
/// crossing, and its code.
#[test]
fn a_tie_is_gathered_and_written() {
    let written = expanded_text(tokens(&hire_context("bookings-tie")));
    assert!(
        written.starts_with("Bookings!{@shown[Members]"),
        "{written}"
    );
    let tie = expanded_text(gathered_hire(
        &hire_context("bookings-tie"),
        &["bookings", "members"],
    ));
    for part in [
        "pubstructBookingsTie<",
        "pubenumBookingsAcross{",
        "::trustbelt_domain::both::Tie<bookings::Bookings,",
        "::trustbelt_domain::both::Link<bookings::Bookings,",
        "::trustbelt_domain::pair::Knit<bookings::BookingsWorking<",
        "pubprooffnlemma_collect_crosses<",
        "pubprooffnlemma_ask_keeps_the_invariants_across<",
        "pubprooffnlemma_members_keeps_bookings_across(",
        "members::MembersRead{key:",
        "#[macro_export]macro_rules!BookingsTie",
        // An aggregate a formula across names, by the name its context gives it out under, which
        // stands wherever a part of the context declares it.
        "members::members_names::Member::Rewarded",
        "bookings::bookings_names::Booking::Collected",
    ] {
        assert!(tie.contains(part), "`{part}` is not in what the tie writes");
    }
    let course = expanded_text(gathered_hire(
        &hire_context("courses-tie"),
        &["courses", "members"],
    ));
    assert!(course.contains("members::HasJoinedAsked{member:"));
    assert!(
        course.contains("lemma_finish_crosses::<T,F1>(both"),
        "{course}"
    );
}

/// A `joins` checks that each context opens, gathers each context and tie, and writes the whole as
/// pairs, each tie with where it finds the contexts it names, which the author never writes.
#[test]
fn a_joins_is_gathered_and_written() {
    let written = expanded_text(tokens(&hire_context("hire")));
    assert!(written.contains("hire_opened::<Bookings>()"), "{written}");
    assert!(written.contains("Bookings!{@shown[BookingsTie,Courses,CoursesTie,Racks,Members]"));
    let joined = expanded_text(gathered_hire(
        &hire_context("hire"),
        &[
            "bookings",
            "bookings-tie",
            "courses",
            "courses-tie",
            "racks",
            "members",
        ],
    ));
    for part in [
        "pubtypeT4=Members;",
        "pubtypeT3=::trustbelt_domain::both::Both<Racks,T4,::trustbelt_domain::both::Untied>;",
        "pubtypeT2=::trustbelt_domain::both::Both<Courses,T3,CoursesTie<::trustbelt_domain::both::There<::trustbelt_domain::both::Last>>>;",
        "BookingsTie<::trustbelt_domain::both::There<::trustbelt_domain::both::There<::trustbelt_domain::both::Last>>>",
        "pubtypeHire=T1;",
        "pubtypeHireWorking<",
        "pubenumHireExternal{",
        "pubfnhire_ports<",
    ] {
        assert!(
            joined.contains(part),
            "`{part}` is not in what `joins` writes"
        );
    }
}

/// What a tie, a context it names and a `joins` refuse, each at the author's token and in the
/// block's words.
#[test]
fn ties_refuse_what_does_not_fit() {
    let tie = hire_context("bookings-tie");
    // A fact left out.
    let without = tie.replacen("facts {", "facts: none,\n    unused {", 1);
    let without = without.replacen("    unused {", "    policies_ {", 1);
    let start = without.find("policies_ {").expect("the facts");
    let end = without[start..].find("\n    }\n").expect("their end") + start + 7;
    let without = format!("{}{}", &without[..start], &without[end..]);
    says(
        &refused_with(gathered_hire(&without, &["bookings", "members"])),
        &[
            "`Ask` of `Bookings` says that a tie states its fact",
            "write it in `facts`",
        ],
    );
    // A table the other context does not open.
    let closed = hire_context("members").replace("tables: members,", "tables: none,");
    let mut input = quote::quote! { @shown [] };
    let tie_tokens = tokens(&tie);
    input.extend(quote::quote! { { #tie_tokens } });
    let bookings = tokens(&hire_context("bookings"));
    let members = tokens(&closed);
    input.extend(quote::quote! { { bookings { #bookings } } { members { #members } } });
    says(
        &refused_with(input),
        &["`members` is a table of `Members` that it does not open"],
    );
    // Contexts joined out of order.
    let wrong = hire_context("hire").replace(
        "        Bookings tied by BookingsTie,\n        Courses tied by CoursesTie,\n        Racks untied,\n        Members,",
        "        Members untied,\n        Courses tied by CoursesTie,\n        Racks untied,\n        Bookings,",
    );
    says(
        &refused_with(gathered_hire(
            &wrong,
            &["members", "courses", "courses-tie", "racks", "bookings"],
        )),
        &["`CoursesTie` ties `Courses` to `Members`, which stands before it in `Hire`"],
    );
    // A tie whose left writes no `open`.
    let unopened = hire_context("bookings").replace("    open: nothing,\n", "");
    says(
        &refused_with(tokens(&unopened)),
        &[
            "`Ask` says that a tie states its fact of another context",
            "`open: nothing,`",
        ],
    );
    // A field of `open` out of its place, and an entry that is no internal command.
    says(
        &refused_with(tokens(
            &hire_context("members").replace("        tables: members,\n", ""),
        )),
        &["has no `tables` here"],
    );
    says(
        &refused_with(tokens(&hire_context("members").replace(
            "            Reward(id) where",
            "            Join(id) where",
        ))),
        &["`Join` is not an internal command of `Members`"],
    );
}

/// What no example of the tool hire writes, each read as the blocks read it: a tie to several
/// contexts, a fact of a context's own tables and a tie's both (`and tied`), a command put off
/// that carries a fact a tie states, and a `joins` of as many contexts as one joins.
#[test]
fn ties_of_several_and_joins_near_the_limit_are_read() {
    let racks = hire_context("racks").replace(
        "    open: nothing,",
        "    open {\n        tables: tools,\n        questions: none,\n        entries: none,\n        stage: none,\n        stands: nothing,\n    }",
    );
    // A tie to two contexts: a locator for each, the left's commands proved against both.
    let several = hire_context("courses-tie").replace(
        "tie of Courses to Members;",
        "tie of Courses to Members, Racks;",
    );
    let shown = |first: &str, named: &[(&str, &str)]| {
        let first = tokens(first);
        let mut out = quote::quote! { @shown [] { #first } };
        for (crate_, text) in named {
            let path =
                proc_macro2::Ident::new(&crate_.replace('-', "_"), proc_macro2::Span::call_site());
            let block = tokens(text);
            out.extend(quote::quote! { { #path { #block } } });
        }
        out
    };
    let out = expanded_text(shown(
        &several,
        &[
            ("courses", &hire_context("courses")),
            ("members", &hire_context("members")),
            ("racks", &racks),
        ],
    ));
    holds(
        &out,
        &[
            "pubstructCoursesTie<F1,F2>",
            "F2:::trustbelt_domain::both::Finds<racks::Racks,T>",
        ],
    );
    // A fact of the context's own tables and a tie's.
    let bookings = hire_context("bookings");
    let alone = "facts: tied,\n            shown by a_member_asks;";
    assert!(bookings.contains(alone), "the row of `Ask`");
    let both = bookings.replace("        external Ask(id)", "        /// Whether the member asks again, as the bookings say.\n        external Ask(id)").replace(alone, "facts: (command.again == Again::Yes) == bookings.any(|booking| match booking {\n                Asked(asked) => asked.member == command.member,\n                NotAsked | Collected => false,\n            }) and tied,\n            shown by a_member_asks;");
    let out = expanded_text(tokens(&both));
    holds(&out, &["#[macro_export]macro_rules!Bookings"]);
    // A command put off that a tie states a fact of.
    let row = "Collect::Collected => outside TellStaff(id);";
    assert!(bookings.contains(row), "the row of `Collected`");
    let later = bookings.replace(
        row,
        "Collect::Collected => later Ask(id) { member: MemberId(1), membership: Membership::Member } because HotAggregate;",
    );
    let text = tokens(&later);
    says(
        &refusal(text.clone()),
        &["`Ask` carries a fact a tie states, and a command put off carries none"],
    );
    assert_eq!(refused_line(text), line_of(&later, "later Ask(id)"));
    // As many contexts as a `joins` joins.
    let rows: String = (0..60)
        .map(|n| {
            if n == 59 {
                format!("        R{n},\n")
            } else {
                format!("        R{n} untied,\n")
            }
        })
        .collect();
    let big =
        format!("/// A domain as large as one joins.\nBig joins {{\n{rows}}}\ntheorems: none,");
    let mut input = quote::quote! {};
    let first = tokens(&big);
    input.extend(quote::quote! { @shown [] { #first } });
    for n in 0..60 {
        let text = hire_context("racks").replace("Racks", &format!("R{n}"));
        let path = proc_macro2::Ident::new(&format!("r{n}"), proc_macro2::Span::call_site());
        let block = tokens(&text);
        input.extend(quote::quote! { { #path { #block } } });
    }
    let out = expanded_text(input);
    holds(&out, &["pubtypeT60=R59;", "pubtypeBig=T1;"]);
}

/// A chain the block does not walk, one that issues two commands at once, is refused at the row
/// of the tie it reaches, saying what the block proves and what to write.
#[test]
fn a_chain_the_block_does_not_walk_is_refused_at_its_row() {
    let courses = hire_context("courses").replace(
        "Finish::Finished => now Award(id);",
        "Finish::Finished => now Award(id), now Award(id);",
    );
    let tie = hire_context("courses-tie");
    let first = tokens(&tie);
    let mut input = quote::quote! { @shown [] { #first } };
    for (crate_, text) in [
        ("courses", courses.as_str()),
        ("members", hire_context("members").as_str()),
    ] {
        let path = proc_macro2::Ident::new(crate_, proc_macro2::Span::call_site());
        let block = tokens(text);
        input.extend(quote::quote! { { #path { #block } } });
    }
    says(
        &refusal(input.clone()),
        &[
            "the chain of `Finish` of `Courses` reaches this row",
            "through at most 8 commands",
            "name it in `proofs`, `Finish proved by lemma_..;`",
            "`trustbelt docs blocks tie proofs`",
        ],
    );
    assert_eq!(refused_line(input), line_of(&tie, "Award::Awarded"));
}
/// Each obligation a tie writes at the author's line, and each a context that opens writes, is an
/// assertion with its own message, in the block's words: the tool hire's members, and its two ties,
/// each read with the contexts it names. `docs/failures.md` quotes them (`trustbelt docs failures
/// tie`, `trustbelt docs failures open`).
#[test]
fn each_obligation_of_a_tie_and_of_what_a_context_opens_says_what_it_means() {
    let messages = |input: TokenStream| -> Vec<String> {
        let out = crate::expand_bounded_context(input)
            .unwrap_or_else(|error| panic!("refused: {error}"))
            .to_string();
        out.split("custom_err (\"")
            .skip(1)
            .filter_map(|piece| piece.split("\")").next().map(str::to_string))
            .collect()
    };
    let members = messages(tokens(&hire_context("members")));
    let bookings = messages(gathered_hire(
        &hire_context("bookings-tie"),
        &["bookings", "members"],
    ));
    for (said, wanted) in [
        (
            &members,
            "what `stands` says of `Members` does not hold where `a_member_joins` ends, the stage the examples of the contexts tied to it start from: write in `stands` what that scenario's `then` holds",
        ),
        (
            &members,
            "the entry `Reward` is rejected in a context where its condition after `where` admits it: a tie issues it at once, so where it is admitted its step is carried out",
        ),
        (
            &members,
            "the entry `Reward` does not keep what `stands` says of `Members`: the examples of the contexts tied to it suppose it wherever the entry was taken before",
        ),
        (
            &bookings,
            "the invariant across `asked_by_members` is not kept by `Ask` of `Bookings`, with the contexts after it as they stand: the block proves the command's one step with what Verus finds alone",
        ),
        (
            &bookings,
            "the invariant across `asked_by_members` is not kept by `Collect` of `Bookings` with what it issues into the contexts after it: the block proves a crossing with what Verus finds alone",
        ),
        (
            &bookings,
            "the entry `Reward` is not shown admitted where `Collect::Collected` issues it: wherever `Bookings` and the contexts after it are sound and the command's fact true",
        ),
        (
            &bookings,
            "the invariant across `collected_are_rewarded` is not kept by `Members::Certify`, an entry of `Members`, with `Bookings` as it stands: the block proves its one step with what Verus finds alone",
        ),
        (
            &bookings,
            "the invariant across `asked_by_members` is not kept by `Members::Join`, a command of `Members`, with `Bookings` as it stands",
        ),
        (
            &bookings,
            "the `Booking::Asked` written here in the context `asked_by_members` refuses breaks the invariant of its state: the contexts written after `refuses` are steady",
        ),
        (
            &bookings,
            "the contexts written after `refuses` keep `asked_by_members`: write a steady left and a steady `Members` that `asked_by_members` refuses together",
        ),
        (
            &bookings,
            "`Bookings` and `Members` before anything happened, each table empty, break `asked_by_members`: an invariant across holds from the start",
        ),
        (
            &bookings,
            "the fact of `Ask` is not true of a command `Ask` of the examples of `Bookings` wherever `Members` stand as their `stands` says: an example of `Bookings` is carried out after their stage in the joined context",
        ),
    ] {
        assert!(
            said.iter().any(|message| message.starts_with(wanted)),
            "no message begins `{wanted}`: {said:#?}"
        );
    }
}
