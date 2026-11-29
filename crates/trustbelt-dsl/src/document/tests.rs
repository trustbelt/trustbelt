//! The model and the document, tested apart, on the shop.

use super::model::{Block, ByHand, Decision, Helper, Model, Sender, SentBy, Then};
use super::process::{Edge, Kind, processes};

/// The frame's blocks of a file, in order.
/// The blocks of every file of the grammar example, each at its file.
fn grammar_blocks() -> Vec<Block> {
    crate::tests::GRAMMAR_FILES
        .iter()
        .flat_map(|(path, text)| {
            blocks(text).into_iter().map(|block| Block {
                at: path.to_string(),
                ..block
            })
        })
        .collect()
}

fn blocks(text: &str) -> Vec<Block> {
    let file = syn::parse_file(text).expect("the file parses");
    file.items
        .into_iter()
        .filter_map(|item| match item {
            syn::Item::Macro(call) => {
                let name = call.mac.path.segments.last()?.ident.to_string();
                [
                    "value_objects",
                    "aggregate",
                    "command",
                    "bounded_context",
                    "scenario",
                ]
                .contains(&name.as_str())
                .then(|| Block {
                    macro_name: name,
                    tokens: call.mac.tokens,
                    at: "src/lib.rs".to_string(),
                })
            }
            // `syn::Item` is not exhaustive: every other item is no block.
            _other => None,
        })
        .collect()
}

/// Every file of the document of a model, joined, the index first.
fn written(model: &Model) -> String {
    super::write(model)
        .expect("the document")
        .iter()
        .map(|page| page.text.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

/// The file of the document at `path`.
fn page(model: &Model, path: &str) -> String {
    super::write(model)
        .expect("the document")
        .into_iter()
        .find(|page| page.path == path)
        .unwrap_or_else(|| panic!("the document has no file {path}"))
        .text
}

fn shop() -> Model {
    let text = include_str!("../../../../example/shop/domain/src/lib.rs");
    super::model("shop-domain", &blocks(text), &ByHand::default())
        .expect("the shop is read")
        .expect("the shop has a bounded context")
}

#[test]
fn the_model_holds_the_blocks_as_written() {
    let shop = shop();
    let aggregates: Vec<&str> = shop.aggregates.iter().map(|s| s.name.as_str()).collect();
    assert_eq!(aggregates, ["Order", "Parcel"]);
    let record = shop.command("RecordPayment").expect("RecordPayment");
    assert_eq!(record.aggregate, "Order");
    let events: Vec<&str> = record.events.iter().map(|o| o.name.as_str()).collect();
    assert_eq!(
        events,
        ["Paid", "FailedWithAttemptsLeft", "ClosedOnLastAttempt"]
    );
    assert!(record.errors.is_none());
    // The decision is the ordered tree written: if, else if, otherwise.
    let Decision::If {
        condition,
        otherwise,
        ..
    } = &record.decide[0].decision
    else {
        panic!("the decision of Open is an `if`");
    };
    assert_eq!(condition, "command.payment == Payment::Succeeded");
    let Decision::If { condition, .. } = otherwise.as_ref() else {
        panic!("then an `else if`");
    };
    assert_eq!(condition, "order.attempts.more_than_one()");
    let paid = shop.row(record, "Paid").expect("the row of Paid");
    assert_eq!(
        paid.thens,
        [
            Then::Now {
                routed: "Pack".to_string(),
                written: "Pack(id)".to_string()
            },
            Then::Outside {
                request: "Ship".to_string(),
                written: "Ship(id, address, items)".to_string()
            },
        ]
    );
    assert_eq!(shop.scenarios.len(), 7);
    assert_eq!(shop.context.invariants[0].name, "paid_orders_are_packed");
    assert_eq!(
        shop.context.invariants[0].broken,
        "{ orders: { OrderId(1) => Order::Paid }, rest: empty }"
    );
}

/// A field `from facts` is printed with where it comes from and what holds it true; a field the
/// sender gives is printed as written.
#[test]
fn a_field_from_facts_says_so_in_the_document() {
    let text = include_str!("../../../../example/shop/domain/src/lib.rs").replace(
        "PlaceOrder { buyer: BuyerId, address: Address, lines: Lines } creates Order;",
        "PlaceOrder { buyer: BuyerId, address: Address, lines: Lines from facts } creates Order;",
    );
    let shop = super::model("shop-domain", &blocks(&text), &ByHand::default())
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let order = page(&shop, "DOMAIN/order.md");
    assert!(
        order.contains(
            "`address: Address`, `lines: Lines` (from facts: the application reads it from the \
             context, and the fact of the command holds it true)."
        ),
        "{order}"
    );
}

/// Each refused value stands beside its invariant: a state's in the table of the states, an
/// invariant's of the context in the table of the invariants.
#[test]
fn the_document_prints_each_refused_value_beside_its_invariant() {
    let shop = shop();
    let order = shop
        .aggregates
        .iter()
        .find(|aggregate| aggregate.name == "Order")
        .expect("the order");
    let open = order
        .states
        .iter()
        .find(|state| state.name == "Open")
        .expect("the open order");
    assert_eq!(
        open.invariant.as_deref(),
        Some(
            "attempts.at_least_one() && !lines.is_empty() && lines.all(|line: Line| line.quantity.at_least_one())"
        )
    );
    let paid = order
        .states
        .iter()
        .find(|state| state.name == "Paid")
        .expect("the paid order");
    assert!(paid.invariant.is_none() && paid.refused.is_none());
    let document = written(&shop);
    for line in [
        "| State | What it means | Holds | Invariant | A value it refuses |",
        "| `attempts.at_least_one() && !lines.is_empty() && lines.all(\\|line: Line\\| line.quantity.at_least_one())` | `Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines([Line { item: ItemId(3), quantity: Quantity::NONE }]), attempts: Attempts::THREE }` |",
        "| Invariant | What it says | As written | A context it refuses |",
        "| `{ orders: { OrderId(1) => Order::Paid }, rest: empty }` |",
    ] {
        assert!(document.contains(line), "`{line}` is not in:\n{document}");
    }
    assert!(!document.contains("broken:"), "{document}");
}

#[test]
fn a_process_is_the_tree_of_decide_and_policies() {
    let shop = shop();
    let all = processes(&shop).expect("the processes");
    assert_eq!(all.len(), 2);
    let process = all
        .iter()
        .find(|process| process.routed == "RecordPayment")
        .expect("the process of RecordPayment");
    assert_eq!(
        process.sent_by,
        SentBy::Listed(vec![Sender {
            actor: "PaymentProvider".to_string(),
            carries: None
        }])
    );
    let kinds: Vec<String> = process
        .children
        .iter()
        .map(|node| match &node.kind {
            Kind::Event { event, .. } => event.clone(),
            Kind::Nothing { always, .. } => format!("nothing in {}", always.join(", ")),
            other => format!("{other:?}"),
        })
        .collect();
    assert_eq!(
        kinds,
        [
            "Paid",
            "FailedWithAttemptsLeft",
            "ClosedOnLastAttempt",
            "nothing in Paid, Closed"
        ]
    );
    let paid = &process.children[0];
    assert_eq!(paid.children.len(), 2);
    assert_eq!(paid.children[0].edge, Edge::Now("Pack".to_string()));
    assert_eq!(paid.children[1].edge, Edge::Outside);
    assert_eq!(process.ends(), 5);
    assert_eq!(process.longest(), 2);
    assert_eq!(process.direction(), "LR");
}

#[test]
fn the_document_is_written_from_the_model_alone() {
    let mut shop = shop();
    let text = written(&shop);
    for line in [
        "    c_PaymentProvider -->|\"Record payment\"| s_Order",
        "    s_Order ==>|\"Pack\"| s_Parcel",
        "    p_Open --> p_Open : Record payment<br/>Failed with attempts left",
        "    o_1_Paid ==>|\"at once: Pack\"| o_1_1_Packed",
        "    n_4_nothing[\"Order is Paid or Closed:<br/>nothing happens\"]",
        "| Open (`order`) | if `command.payment == Payment::Succeeded` | **Paid**: The payment succeeded; the parcel goes to the order's address, with all its items. It carries `address: Address`, given `order.address`; `items: Quantity`, given `order.lines.sum(Quantity::NONE, \\|total: Quantity, line: Line\\| total.plus(line.quantity))`. | Paid | reading `{ address, items }`: at once: `Pack(id)`; outside: `Ship(id, address, items)` |",
        // The rejection the frame itself gives, in the tree of the command sent.
        "Also rejected when no order stands under its key, or when Pack, carried out at once, finds a parcel already under its key.",
        "Also rejected when an order already stands under its key.",
        // A command with `errors: none` on a table with a key: its decision never rejects it,
        // and the frame does where the key is taken.
        "Its decision never rejects it (`errors: none`); the frame rejects it where a parcel already stands under its key.",
        // A row of `policies` that binds nothing of its event says nothing of what it reads.
        "| Open, with `buyer, address, lines, attempts: Attempts::THREE` | outside: `AskPayment(id)` |",
        // Where each story starts: the initial context, the ending of another, or a context
        // supposed, which the document says no command reaches.
        "- Given: the context before anything happened (`initial`)",
        "- Given: where the story \"[An order is placed and its payment asked for](#an-order-is-placed-and-its-payment-asked-for)\" ends (`after an_order_is_placed_and_its_payment_asked_for`)",
        "- Given, supposed: where the story \"[An order is placed and its payment asked for](#an-order-is-placed-and-its-payment-asked-for)\" ends, with the rows written here put in, which no command is shown to reach (`supposing`): `Shop { parcels: { OrderId(7) => Parcel::Packed }, rest: after an_order_is_placed_and_its_payment_asked_for }`",
        // What changes is printed as written, a value `let` names written out.
        "- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } }`",
        "- Then, what changes, everything else as it was: `Shop { orders: { OrderId(7) => Order::Open { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE } } }`",
        // Who sends each command, with who the actor is where it carries who it is.
        "| Buyer | `BuyerId` | A signed-in buyer, who places an order. | Place order",
        "| Payment provider | nothing | Records the answer to each attempt to pay. | Record payment |",
        "Sent by: Buyer who is `command.buyer`. It creates an aggregate in `orders` under the key `id: OrderId`.",
        "- When: Buyer `BuyerId(1)` sends `PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address: Address(\"12 Mill Lane\"), lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]) }`",
        "- When: Buyer `BuyerId(1)` sends `RecordPayment(OrderId(7)) { payment: Payment::Succeeded }`\n- The actor may not send this command, and it is turned away (`unauthorized`).",
        // What the actor is told, once above the trees of an aggregate where it is the same for
        // each.
        "The actor of each is told what the order then waits for where it is Open (`waiting`), and done where it is in any other state.",
        // The tables, without a column most of whose cells are empty.
        "| Field | Holds | Under the key |\n|---|---|---|\n| `orders` | Order | `OrderId` |",
        // The one line of the index about where it comes from.
        "*The shop: every order and every parcel.*\n\nGenerated from the blocks of `shop-domain` by `trustbelt document`; do not edit. Text in code type is the author's, as written.\n",
    ] {
        assert!(text.contains(line), "`{line}` is not in:\n{text}");
    }
    // Each thing is said once: who sends a command, in its section and not again under its tree;
    // the facts only where a command carries some; and what the actor is told once for the order.
    for (once, times) in [
        ("Sent by: Buyer who is `command.buyer`.", 1),
        ("Sent by: Payment provider.", 1),
        ("is told what the order then waits for", 1),
        ("`facts: none`", 0),
        ("`identifiers`", 0),
        ("a line of a label holds at most", 0),
        ("Every word here is a name", 0),
        ("reading `{ .. }`", 0),
    ] {
        assert_eq!(text.matches(once).count(), times, "`{once}` in:\n{text}");
    }
    // What is proved is said, and no more: that a process ends is liveness, which is not proved.
    assert!(!text.contains("always ends"), "{text}");
    // A change to the model alone shows in the document: a request added to the policy of another
    // event.
    let row = shop.context.policies[0]
        .rows
        .iter_mut()
        .find(|r| r.event == "ClosedOnLastAttempt")
        .expect("the row");
    row.thens.push(Then::Outside {
        request: "Ship".to_string(),
        written: "Ship(id)".to_string(),
    });
    let changed = written(&shop);
    assert!(changed.contains("    o_3_ClosedOnLastAttempt -.->|\"asks outside\"| r_3_2_Ship"));
    assert!(changed.contains("outside: `TellClosed(id)`; outside: `Ship(id)`"));
}

/// A row of several states is printed as written, once, with its states joined; the terminal
/// states are printed in the row the block writes for them, as `itself`, every field kept; each
/// state's diagram still shows every arrow of the events, which a row of `may become` does not
/// draw.
#[test]
fn a_row_of_several_states_is_printed_as_written() {
    let shop = shop();
    let order = &shop.aggregates[0];
    let last = order.transitions.last().expect("a row");
    let from: Vec<&str> = last.from.iter().map(|p| p.state.as_str()).collect();
    let to: Vec<&str> = last.to.iter().map(|p| p.state.as_str()).collect();
    assert_eq!((from, to), (vec!["Open"], vec!["Paid", "Closed"]));
    let text = written(&shop);
    for line in [
        "| Open | Paid, Closed |  |",
        "| Paid or Closed (`terminal`) | itself | every field kept |",
        "| Open (`order`) | `order.attempts.count() + 1` |",
        "| Paid or Closed | always | nothing happens | stays |  |",
        "    p_Open --> p_Paid : Record payment<br/>Paid",
        "    p_Open --> p_Closed : Record payment<br/>Closed on last attempt",
        "    p_Paid --> [*]",
        "    p_Closed --> [*]",
    ] {
        assert!(text.contains(line), "`{line}` is not in:\n{text}");
    }
}

/// A line of `events` of several states, the grammar example's `Expire`, is printed as written,
/// once, where its row of `decide` names the same states; each state's diagram still shows its
/// arrow, and each arrow its example.
#[test]
fn a_line_of_events_of_several_states_is_printed_as_written() {
    let text = crate::tests::grammar_text();
    assert!(text.contains(
        "Expired: Requested(booking) | Quoted(booking) | Referred(booking) | Accepted(booking) => Expired { member: booking.member },"
    ));
    let grammar = super::model("grammar-domain", &grammar_blocks(), &ByHand::default())
        .expect("the grammar example is read")
        .expect("it has a bounded context");
    let expire = grammar.command("Expire").expect("Expire");
    let from: Vec<&str> = expire.events[0]
        .arrows
        .iter()
        .map(|a| a.from.state.as_str())
        .collect();
    assert_eq!(from, ["Requested", "Quoted", "Referred", "Accepted"]);
    let document = written(&grammar);
    for line in [
        "| Requested, Quoted, Referred or Accepted (`booking`) | if `command.today > booking.due` | **Expired**: The due day passed with nothing done. | Expired, with `member: booking.member` | outside: `TellExpired(id)` |",
        "    p_Requested --> p_Expired : Expire<br/>Expired",
        "    p_Quoted --> p_Expired : Expire<br/>Expired",
        "    p_Referred --> p_Expired : Expire<br/>Expired",
        "    p_Accepted --> p_Expired : Expire<br/>Expired",
        "| Expired, from Referred | `Referred { member: MemberId(1), due: Day(8) }` | `Expire { today: Day(9) }` |",
    ] {
        assert!(document.contains(line), "`{line}` is not in:\n{document}");
    }
}

/// What the frame rejects besides the decision is one sentence under the tree: what rejects the
/// whole command, and apart, what an attempt drops without a trace (the grammar's `Collect`).
#[test]
fn what_the_frame_rejects_is_said_in_one_sentence() {
    let grammar = super::model("grammar-domain", &grammar_blocks(), &ByHand::default())
        .expect("the grammar example is read")
        .expect("it has a bounded context");
    let document = written(&grammar);
    let line = "Also rejected when no booking stands under its key, or when Take, carried out at \
                once, finds a payment already under its key. Reward, attempted, leaves no trace \
                where no member stands under its key.";
    assert!(document.contains(line), "`{line}` is not in:\n{document}");
}

/// A table's doc comment, which few tables have, is printed under the table of what the context
/// holds, not in a column of its own.
#[test]
fn a_tables_doc_comment_stands_under_the_table() {
    let mut shop = shop();
    shop.context.tables[1].doc = Some("A parcel is kept under its order's number.".to_string());
    let text = written(&shop);
    let line = "| `parcels` | Parcel | `OrderId` |\n\n`parcels`: A parcel is kept under its order's number.\n";
    assert!(text.contains(line), "`{line}` is not in:\n{text}");
}

/// A command every actor may send (`sent by anyone`) is said so, and drawn and listed from each
/// actor.
#[test]
fn a_command_sent_by_anyone_is_sent_by_every_actor() {
    let mut shop = shop();
    let routed = shop
        .context
        .commands
        .iter_mut()
        .find(|routed| routed.name == "RecordPayment")
        .expect("the command");
    routed.sent_by = SentBy::Anyone;
    let text = written(&shop);
    for line in [
        "    c_PaymentProvider -->|\"Record payment\"| s_Order",
        // The buyer's commands start so, whatever the buyer sends beside them.
        "    c_Buyer -->|\"Place order<br/>Record payment",
        "| Buyer | `BuyerId` | A signed-in buyer, who places an order. | Place order, Record payment",
        "### When anyone sends Record payment",
        "    a_RecordPayment([\"Anyone sends<br/>Record payment\"])",
        "Sent by: anyone, every actor, those declared later included (`sent by anyone`).",
    ] {
        assert!(text.contains(line), "`{line}` is not in:\n{text}");
    }
}

/// The document is an index, `DOMAIN.md`, and a file for each aggregate in `DOMAIN/`, named from
/// the aggregate's name in one way: the whole bounded context, its invariants and its value
/// objects in the index, which links to each aggregate's file; an aggregate's diagram, commands,
/// trees and stories in its file, which links back.
#[test]
fn the_document_is_an_index_and_a_file_for_each_aggregate() {
    let shop = shop();
    let pages = super::write(&shop).expect("the document");
    let paths: Vec<&str> = pages.iter().map(|page| page.path.as_str()).collect();
    assert_eq!(paths, ["DOMAIN.md", "DOMAIN/order.md", "DOMAIN/parcel.md"]);
    assert_eq!(super::file_of("LoanApplication"), "loan_application.md");
    let (index, order, parcel) = (&pages[0].text, &pages[1].text, &pages[2].text);
    for line in [
        "## The whole bounded context",
        "- [Order](DOMAIN/order.md): An order. A buyer places it",
        "- [Parcel](DOMAIN/parcel.md): The parcel of one order.",
        "## The invariants of the bounded context",
        "## The value objects",
    ] {
        assert!(
            index.contains(line),
            "`{line}` is not in the index:\n{index}"
        );
    }
    for line in [
        "# Order\n",
        "An aggregate of the bounded context [Shop](../DOMAIN.md); generated, do not edit.",
        "### Place order",
        "### When the buyer sends Place order",
        "### A paid order is packed in the same unit of work",
    ] {
        assert!(
            order.contains(line),
            "`{line}` is not in the order's file:\n{order}"
        );
        assert!(!index.contains(line), "`{line}` is in the index:\n{index}");
    }
    for line in [
        "### Pack",
        "It is carried out at once after Paid of [Record payment](order.md#record-payment).",
        "No story sends a command to a parcel.",
    ] {
        assert!(
            parcel.contains(line),
            "`{line}` is not in the parcel's file:\n{parcel}"
        );
    }
    // What was proved is not the document's: it is published after the gates pass. Each file
    // ends in one line break.
    for page in &pages {
        assert!(
            !page.text.contains("Verus"),
            "{}:\n{}",
            page.path,
            page.text
        );
        assert!(
            page.text.ends_with('\n') && !page.text.ends_with("\n\n"),
            "{}",
            page.path
        );
    }
    // Two aggregates whose names give one file are refused, not written over each other.
    let mut twice = shop.clone();
    twice.aggregates[1].name = "Order_".to_string();
    let refused = super::write(&twice).expect_err("one file for two aggregates");
    assert!(
        refused
            .message
            .contains("`Order` and `Order_` would have one file, `DOMAIN/order.md`"),
        "{refused}"
    );
}

#[test]
fn a_document_is_refused_for_a_label_it_cannot_make_safe() {
    let mut shop = shop();
    shop.aggregates[0].states[0].name = "Open;".to_string();
    let refused = super::write(&shop).expect_err("a label with `;`");
    assert!(refused.message.contains("holds `;`"), "{refused}");
}

const SHOP: &str = include_str!("../../../../example/shop/domain/src/lib.rs");

/// The text of the field `key` of a block: from `    key {` to the line that closes it.
fn field_of(block: &str, key: &str) -> String {
    let begin = block
        .find(&format!("\n    {key} {{\n"))
        .unwrap_or_else(|| panic!("the shop's block has `{key}`"))
        + 1;
    let end = begin + block[begin..].find("\n    }\n").expect("the field closes") + "\n    }".len();
    block[begin..end].to_string()
}

/// The shop's blocks, its context declared in its block and written in two parts: the first
/// holds its commands and what is waited for, the second its policies. The
/// second part stands before the declaring block and the first after it, so that the model joins
/// them by name and not in the order of the files.
fn shop_in_parts() -> (Vec<Block>, String, String, String) {
    let begin = SHOP
        .find("bounded_context! {\n")
        .expect("the shop's context")
        + "bounded_context! {\n".len();
    // The block's text, with the newline that ends its last field.
    let end = begin + SHOP[begin..].find("\n}\n").expect("the block closes") + 1;
    let block = &SHOP[begin..end];
    let mut declaring = block.replace(
        "\n    actors {",
        "\n    parts: crate::orders::first, crate::parcels::second,\n\n    actors {",
    );
    for key in ["commands", "waiting", "policies"] {
        declaring = declaring.replace(&format!("{}\n", field_of(block, key)), "");
    }
    let first = format!(
        "/// The commands of the shop.\n    part first of Shop;\n{}\n{}",
        field_of(block, "commands"),
        field_of(block, "waiting")
    );
    let second = format!(
        "/// The policies of the shop.\n    part second of Shop;\n{}",
        field_of(block, "policies"),
    );
    let context_block = |text: &str, at: &str| Block {
        macro_name: "bounded_context".to_string(),
        tokens: text.parse().expect("the block is Rust tokens"),
        at: at.to_string(),
    };
    let mut out = Vec::new();
    for found in blocks(SHOP) {
        if found.macro_name == "bounded_context" {
            out.push(context_block(&second, "src/parcels.rs"));
            out.push(context_block(&declaring, "src/lib.rs"));
            out.push(context_block(&first, "src/orders.rs"));
        } else {
            out.push(found);
        }
    }
    (out, declaring, first, second)
}

#[test]
fn a_context_written_in_parts_gives_the_document_it_gives_in_one_block() {
    let one = super::document("shop-domain", &blocks(SHOP), &ByHand::default())
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let (in_parts, ..) = shop_in_parts();
    let parts = super::document("shop-domain", &in_parts, &ByHand::default())
        .expect("the shop in parts is read")
        .expect("the shop in parts has a bounded context");
    assert_eq!(parts, one);
}

#[test]
fn a_part_without_its_context_or_a_context_without_its_part_is_refused() {
    let (in_parts, declaring, first, _) = shop_in_parts();
    let refused = |blocks: Vec<Block>| {
        super::document("shop-domain", &blocks, &ByHand::default())
            .expect_err("the document is refused")
            .to_string()
    };
    // The declaring block is not handed: its parts are of no context the crate declares.
    let without_declaring: Vec<Block> = in_parts
        .iter()
        .filter(|b| b.at != "src/lib.rs" || b.macro_name != "bounded_context")
        .map(|b| Block {
            macro_name: b.macro_name.clone(),
            tokens: b.tokens.clone(),
            at: b.at.clone(),
        })
        .collect();
    let message = refused(without_declaring);
    assert!(
        message.contains("`bounded_context!` part second of Shop at src/parcels.rs")
            && message.contains("the crate has no `bounded_context!` that declares `Shop`")
            && message.contains("parts: crate::loan::context::second,"),
        "{message}"
    );
    // A part `parts` names is not handed.
    let without_first: Vec<Block> = in_parts
        .iter()
        .filter(|b| b.at != "src/orders.rs")
        .map(|b| Block {
            macro_name: b.macro_name.clone(),
            tokens: b.tokens.clone(),
            at: b.at.clone(),
        })
        .collect();
    let message = refused(without_first);
    assert!(
        message.contains("`bounded_context!` Shop at src/lib.rs")
            && message.contains("`parts` names the part `first` (`crate::orders::first`), and no block of the crate is `part first of Shop;`")
            && message.contains("part first of Shop;\n")
            && message.contains("or take its path out of `parts`"),
        "{message}"
    );
    // A part `parts` does not name, a part of another context, and a part written twice.
    let with = |text: &str, at: &str| -> Vec<Block> {
        let mut blocks: Vec<Block> = in_parts
            .iter()
            .map(|b| Block {
                macro_name: b.macro_name.clone(),
                tokens: b.tokens.clone(),
                at: b.at.clone(),
            })
            .collect();
        blocks.push(Block {
            macro_name: "bounded_context".to_string(),
            tokens: text.parse().expect("Rust tokens"),
            at: at.to_string(),
        });
        blocks
    };
    let message = refused(with(
        &first.replace("part first", "part third"),
        "src/third.rs",
    ));
    assert!(
        message.contains("`parts` of `Shop` does not name the part `third`")
            && message.contains("parts: crate::loan::context::third,"),
        "{message}"
    );
    let message = refused(with(&first.replace("of Shop", "of Hire"), "src/hire.rs"));
    assert!(
        message.contains("the crate declares the context `Shop` and no context `Hire`")
            && message.contains("write `part first of Shop;`"),
        "{message}"
    );
    let message = refused(with(&first, "src/again.rs"));
    assert!(
        message.contains("at src/again.rs")
            && message.contains("two parts of `Shop` are named `first`"),
        "{message}"
    );
    // A second declaring block.
    let message = refused(with(&declaring, "src/again.rs"));
    assert!(
        message.contains("a crate holds one `bounded_context!` that declares a context"),
        "{message}"
    );
}

/// A helper formula written by hand, as the tool hands it.
fn helper(name: &str, doc: Option<&str>, written: &str, calls: &[&str], at: &str) -> Helper {
    Helper {
        name: name.to_string(),
        doc: doc.map(str::to_string),
        written: written.to_string(),
        calls: calls.iter().map(|c| c.to_string()).collect(),
        at: at.to_string(),
        from: None,
    }
}

/// The shop, its invariant moved into a helper written by hand, which calls another; beside them
/// a helper only a proof uses.
fn shop_with_helpers() -> (Vec<Block>, ByHand) {
    let written = "(parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid))\n            && (parcels.has(id) ==> parcels.at(id) is Packed)";
    assert!(SHOP.contains(written));
    let text = SHOP.replace(written, "packed_when_paid(orders, parcels, id)");
    let by_hand = ByHand {
        helpers: vec![
            helper(
                "packed_when_paid",
                Some("A parcel of the order is packed exactly when the order is paid."),
                "pub open spec fn packed_when_paid(orders: Map<OrderId, Order>, parcels: Map<OrderId, Parcel>, id: OrderId) -> bool {\n    is_paid(orders, id) <==> parcels.contains_key(id)\n}",
                &["is_paid"],
                "src/lib.rs:230",
            ),
            helper(
                "is_paid",
                Some("The order is stored, and paid."),
                "pub open spec fn is_paid(orders: Map<OrderId, Order>, id: OrderId) -> bool {\n    orders.contains_key(id) && orders[id] is Paid\n}",
                &[],
                "src/lib.rs:236",
            ),
            helper(
                "orders_of_a_proof",
                None,
                "pub open spec fn orders_of_a_proof(orders: Map<OrderId, Order>) -> nat {\n    orders.len()\n}",
                &[],
                "src/lib.rs:241",
            ),
        ],
        codes: Vec::new(),
        shared: Vec::new(),
        lemmas: Vec::new(),
    };
    (blocks(&text), by_hand)
}

#[test]
fn the_document_prints_each_helper_a_block_calls_and_each_it_calls_and_no_other() {
    let (blocks, by_hand) = shop_with_helpers();
    let model = super::model("shop-domain", &blocks, &by_hand)
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let printed: Vec<&str> = model.helpers.iter().map(|h| h.name.as_str()).collect();
    // `is_paid` is named only through `packed_when_paid`; the helper only a proof uses, with no
    // doc comment, is not the document's: the rule `named` holds it.
    assert_eq!(printed, ["packed_when_paid", "is_paid"]);
    let document = page(&model, "DOMAIN.md");
    let section = document
        .split("## The helper formulas")
        .nth(1)
        .and_then(|rest| rest.split("\n## ").next())
        .expect("a section of the helper formulas, after the invariants");
    assert!(
        section.contains(
            "### `packed_when_paid`\n\nA parcel of the order is packed exactly when the order is paid.\n\n```rust\npub open spec fn packed_when_paid(orders: Map<OrderId, Order>, parcels: Map<OrderId, Parcel>, id: OrderId) -> bool {\n    is_paid(orders, id) <==> parcels.contains_key(id)\n}\n```"
        ) && section.contains("### `is_paid`\n\nThe order is stored, and paid.\n\n```rust\npub open spec fn is_paid(")
            && !section.contains("orders_of_a_proof"),
        "{section}"
    );
    // The code of a formula a block calls names its formula.
    let text = SHOP.replace(
        "invariant attempts.at_least_one()",
        "invariant attempts.at_least_one() && some_attempts(attempts)",
    );
    let mut by_hand = ByHand::default();
    by_hand.helpers.push(helper(
        "spec_attempts_left",
        Some("At least one attempt is left."),
        "pub open spec fn spec_attempts_left(attempts: Attempts) -> bool {\n    attempts.spec_at_least_one()\n}",
        &[],
        "src/lib.rs:250",
    ));
    by_hand.codes.push((
        "some_attempts".to_string(),
        "spec_attempts_left".to_string(),
        "src/lib.rs:255".to_string(),
    ));
    let model = super::model("shop-domain", &self::blocks(&text), &by_hand)
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let printed: Vec<&str> = model.helpers.iter().map(|h| h.name.as_str()).collect();
    assert_eq!(printed, ["spec_attempts_left"]);
    // Without helpers, no section.
    let plain = super::document("shop-domain", &self::blocks(SHOP), &ByHand::default())
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    assert!(
        plain
            .iter()
            .all(|page| !page.text.contains("The helper formulas"))
    );
}

#[test]
fn a_helper_the_document_prints_is_refused_without_a_doc_comment() {
    let (blocks, mut by_hand) = shop_with_helpers();
    by_hand.helpers[1].doc = None;
    let refused = super::document("shop-domain", &blocks, &by_hand)
        .expect_err("the document is refused")
        .to_string();
    assert!(
        refused
            .starts_with("`spec fn is_paid` at src/lib.rs:236: `spec fn is_paid` is a statement")
            && refused.contains("it has no doc comment")
            && refused.contains("/// The borrower of a loan that is open"),
        "{refused}"
    );
}

/// A block names a helper wherever its name stands: called by its name or a path, with generic
/// arguments, through parentheses, inside a macro's tokens, or passed as a value; a method, a
/// field and a function the text declares are not names of a helper.
#[test]
fn a_block_names_every_name_it_writes_but_a_method_a_field_and_what_it_declares() {
    let tokens: proc_macro2::TokenStream =
        "forall |a: LoanId| loans.has(a) && open_borrower(loans.at(a)) is Some && crate::x::pan_of(p) && f::<T>(x) && 0..g(1) && (h)(y) && seq![k(z)].first() && all(m) && loan.attempts fn count(self)"
            .parse()
            .expect("Rust tokens");
    let named = super::calls(&tokens);
    for name in [
        "open_borrower",
        "pan_of",
        "f",
        "g",
        "h",
        "k",
        "m",
        "loans",
        "loan",
    ] {
        assert!(named.iter().any(|n| n == name), "{name}: {named:?}");
    }
    for name in ["has", "at", "first", "attempts", "count"] {
        assert!(!named.iter().any(|n| n == name), "{name}: {named:?}");
    }
    let once: std::collections::BTreeSet<&String> = named.iter().collect();
    assert_eq!(once.len(), named.len(), "each name once: {named:?}");
}

/// The values of the example's crate of shared values, as written.
const PAIR_VALUES: &str = include_str!("../../../../example/pair/values/src/lib.rs");

/// A crate of shared values has a document of one file: its values, each with its doc comment,
/// constants and operations, and every helper formula it writes, which no block of its own
/// calls; a helper there without a doc comment is refused, and a crate that holds a block of a
/// bounded context has no such document.
#[test]
fn a_crate_of_shared_values_has_one_file_of_its_values_and_helpers() {
    let mut by_hand = ByHand::default();
    by_hand.helpers.push(helper(
        "within_limit",
        Some("Whether a sum may be charged without a person looking at it."),
        "pub open spec fn within_limit(amount: Money) -> bool {\n    amount <= Money::LIMIT\n}",
        &[],
        "src/lib.rs:27",
    ));
    let pages = super::values_document("pair-values", &blocks(PAIR_VALUES), &by_hand)
        .expect("the values are read")
        .expect("a crate of value_objects! alone has a document");
    assert_eq!(pages.len(), 1);
    assert_eq!(pages[0].path, "DOMAIN.md");
    let text = &pages[0].text;
    for wanted in [
        "# The shared values of `pair-values`",
        "## The value objects",
        "| `CustomerId` | Who a customer is",
        "| `Money` | A sum of money, in cents. | a number, `u64` | `NOTHING = 0`<br/>`LIMIT = 100000` |",
        "## The helper formulas",
        "### `within_limit`\n\nWhether a sum may be charged without a person looking at it.\n\n```rust\npub open spec fn within_limit(",
    ] {
        assert!(text.contains(wanted), "{wanted}\n{text}");
    }
    by_hand.helpers[0].doc = None;
    let refused = super::values_document("pair-values", &blocks(PAIR_VALUES), &by_hand)
        .err()
        .map(|refusal| refusal.message)
        .unwrap_or_default();
    assert!(
        refused.starts_with("`spec fn within_limit` is a statement: a crate of shared values"),
        "{refused}"
    );
    let shop = include_str!("../../../../example/shop/domain/src/lib.rs");
    assert!(
        super::values_document("shop-domain", &blocks(shop), &ByHand::default())
            .expect("the shop is read")
            .is_none()
    );
}

/// A helper of a crate of shared values that a block calls is printed in the context's document
/// with its crate's name, after the context's own, and the index links the document of each crate
/// of shared values the context depends on.
#[test]
fn a_helper_of_a_crate_of_shared_values_is_printed_with_its_crate() {
    let text = SHOP.replace(
        "invariant attempts.at_least_one()",
        "invariant attempts.at_least_one() && some_left(attempts)",
    );
    let mut by_hand = ByHand::default();
    by_hand.helpers.push(Helper {
        from: Some("shop-values".to_string()),
        ..helper(
            "some_left",
            Some("At least one is left."),
            "pub open spec fn some_left(attempts: Attempts) -> bool {\n    attempts.spec_at_least_one()\n}",
            &[],
            "example/shop/values/src/lib.rs:12",
        )
    });
    by_hand.shared.push(super::SharedValues {
        package: "shop-values".to_string(),
        document: "../values/DOMAIN.md".to_string(),
    });
    let model = super::model("shop-domain", &blocks(&text), &by_hand)
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let index = page(&model, "DOMAIN.md");
    assert!(
        index.contains("### `some_left`, of `shop-values`\n\nAt least one is left.\n\n```rust\n"),
        "{index}"
    );
    assert!(
        index.contains(
            "It also uses, as its own, the values of the crates of shared values it depends on, \
             each listed in the document of its crate: [`shop-values`](../values/DOMAIN.md)."
        ),
        "{index}"
    );
    by_hand.helpers[0].doc = None;
    let refused = super::model("shop-domain", &blocks(&text), &by_hand)
        .err()
        .map(|refusal| refusal.message)
        .unwrap_or_default();
    assert!(
        refused.starts_with("`spec fn some_left` is a statement: a crate of shared values"),
        "{refused}"
    );
}

/// A row of the decision table says "as above" only where the row just above goes the same way;
/// an arrow shown on a row further up is named by that row's event.
#[test]
fn as_above_is_said_only_under_a_row_that_goes_the_same_way() {
    let paid = "{\n                Paid {\n                    address: order.address,\n                    items: order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| total.plus(line.quantity)),\n                }\n            }";
    let decide = format!(
        "            if command.payment == Payment::Succeeded {paid}\n            else if order.attempts.more_than_one() {{ FailedWithAttemptsLeft }}\n            else {{ ClosedOnLastAttempt }},"
    );
    assert!(
        SHOP.contains(&decide),
        "the shop's decision of a payment has changed"
    );
    // Closed, Paid, Open, Closed, Closed: only the last row follows a row that goes its way.
    let text = SHOP.replace(
        &decide,
        &format!(
            "            if command.payment == Payment::Failed && order.attempts.at_least_one() {{ ClosedOnLastAttempt }}\n            else if command.payment == Payment::Succeeded {paid}\n            else if order.attempts.more_than_one() {{ FailedWithAttemptsLeft }}\n            else if command.payment == Payment::Failed {{ ClosedOnLastAttempt }}\n            else {{ ClosedOnLastAttempt }},"
        ),
    );
    let model = super::model("shop-domain", &blocks(&text), &ByHand::default())
        .expect("the shop is read")
        .expect("the shop has a bounded context");
    let order = page(&model, "DOMAIN/order.md");
    for line in [
        "|  | else if `command.payment == Payment::Failed` | **Closed on last attempt** | as for Closed on last attempt above | outside: `TellClosed(id)` |",
        "|  | otherwise | **Closed on last attempt** | as above | outside: `TellClosed(id)` |",
    ] {
        assert!(order.contains(line), "`{line}` is not in:\n{order}");
    }
    assert_eq!(order.matches("| as above |").count(), 1, "{order}");
}

/// A command that creates decides only in its aggregate's initial state, the one row of its
/// `decide`: the frame rejects it wherever an aggregate stands under its key, so the document
/// draws no row and no "nothing happens" of any other state.
#[test]
fn a_command_that_creates_is_drawn_deciding_only_in_the_initial_state() {
    let shop = shop();
    let order = page(&shop, "DOMAIN/order.md");
    assert!(!order.contains("| Open, Paid or Closed |"), "{order}");
    assert!(
        !order.contains("Order is Open, Paid or<br/>Closed:<br/>nothing happens"),
        "{order}"
    );
    let all = processes(&shop).expect("the processes");
    let place = all
        .iter()
        .find(|process| process.routed == "PlaceOrder")
        .expect("the process of PlaceOrder");
    assert!(
        !place
            .children
            .iter()
            .any(|node| matches!(node.kind, Kind::Nothing { .. })),
        "{place:?}"
    );
    // A command on a table still draws where nothing happens.
    assert!(order.contains("| Paid or Closed | always | nothing happens | stays |  |"));
}
