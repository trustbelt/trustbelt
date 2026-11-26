//! Tests that need the repository this crate is developed in: `verify` refusing a scratch copy
//! of it that a proof would not cover, with the rules it refuses by named in what `docs/index.md`
//! says is trusted, and the worked example of `docs/domain.md` played on a copy of the shop. A test
//! that builds nothing, or changes the frame's macros, takes a copy of its own; one that builds
//! takes a warm copy (`tests/copies/mod.rs`), which keeps what it built: the worked example its
//! own, the others one they share, one at a time. They are left out of the published package.

mod copies;

use std::path::{Path, PathBuf};
use std::process::Command;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// `trustbelt verify` in `dir` with these arguments: its exit code and what it printed.
fn verify(dir: &Path, args: &[&str]) -> Result<(Option<i32>, String)> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(dir)
        .arg("verify")
        .args(args)
        .output()?;
    let printed = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    println!("{printed}");
    Ok((output.status.code(), printed))
}

/// The `proof fn` named `name` in `text`, from the first line of its doc comment to its closing
/// brace, which stands at the start of a line. It is found by its name, so that a lemma added
/// before or after it changes nothing.
fn proof_fn<'a>(text: &'a str, name: &str) -> Result<&'a str> {
    let head = text
        .find(&format!("\nproof fn {name}("))
        .ok_or_else(|| format!("no `proof fn {name}` at the start of a line"))?
        + 1;
    let mut start = head;
    while let Some(before) = text[..start].strip_suffix('\n') {
        let line = before.rfind('\n').map_or(0, |index| index + 1);
        if !before[line..].starts_with("///") {
            break;
        }
        start = line;
    }
    let end = head
        + text[head..]
            .find("\n}\n")
            .ok_or_else(|| format!("no closing brace of `{name}`"))?
        + "\n}\n".len();
    Ok(&text[start..end])
}

/// A proof moved outside `verus!` is never proved; `verify` refuses before Verus runs.
#[test]
fn verify_refuses_a_proof_outside_verus() -> Result<()> {
    let copy = copies::scratch()?;
    let lib = copy.path().join("example/shop/domain/src/lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    let moved = proof_fn(&text, "lemma_recording_a_payment_keeps_the_invariants")?;
    let mut changed = text.replacen(moved, "", 1);
    changed.push_str(&format!("\n{moved}"));
    std::fs::write(&lib, changed)?;

    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains(
            "unverified: example/shop/domain/src/lib.rs:" // the line of the moved proof
        ),
        "{printed}"
    );
    // `verify` runs every rule `check` runs: `named` also finds the proof the row names gone.
    assert!(
        printed.contains("named: example/shop/domain/src/lib.rs:"),
        "{printed}"
    );
    assert!(
        printed.contains(
            "verify: refused: 2 findings of the rules; Verus runs once the rules hold, as in \
             `check`"
        ),
        "{printed}"
    );
    assert!(!printed.contains("verification results"), "{printed}");

    // The rule that holds a proof inside `verus!` is in the list of what is trusted.
    let index =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/index.md"))?;
    let trusted = index
        .split_once("- **The tool's rules that hold what Verus cannot state**")
        .and_then(|(_, rest)| rest.split("\n- **").next())
        .ok_or("docs/index.md has no item of the tool's rules in what is trusted")?;
    assert!(
        trusted.contains("`unverified`"),
        "docs/index.md, what is trusted, does not name the rule `unverified`, which a proof \
         depends on"
    );
    Ok(())
}

/// A part of the shop's context that its `parts` does not name is text Verus never sees: its
/// invariant, which no order that is open keeps, would read as proved and be proved by nothing.
/// `verify` alone refuses it with the finding of `parts` before Verus runs.
#[test]
fn verify_refuses_a_part_nothing_names() -> Result<()> {
    let copy = copies::scratch()?;
    let src = copy.path().join("example/shop/domain/src");
    let lib = src.join("lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    let uses = "use vstd::prelude::*;\n";
    assert_eq!(text.matches(uses).count(), 1, "{text}");
    std::fs::write(
        &lib,
        text.replacen(uses, &format!("{uses}\nmod returns;\n"), 1),
    )?;
    std::fs::write(
        src.join("returns.rs"),
        "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What the shop \
         promises of every order, which no `parts` names.\n    part returns of Shop;\n\n    \
         invariants {\n        /// Every order is paid.\n        every_order_is_paid: forall \
         |id: OrderId| #![trigger orders.has(id)] orders.has(id) ==> orders.at(id) is Paid\n            \
         refuses { orders: { OrderId(1) => Order::Closed }, rest: empty },\n    }\n}\n",
    )?;

    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains(
            "parts: example/shop/domain/src/returns.rs:5: `parts` of `Shop` does not name the \
             part `returns`, so nothing reads it"
        ),
        "{printed}"
    );
    assert!(
        printed.contains(
            "verify: refused: 1 findings of the rules; Verus runs once the rules hold, as in \
             `check`"
        ),
        "{printed}"
    );
    assert!(!printed.contains("verification results"), "{printed}");
    Ok(())
}

/// `#[verifier::exec_allows_no_decreases_clause]` lets code that never returns pass as equal to
/// its model; `verify` refuses it before Verus runs.
#[test]
fn verify_refuses_an_escape() -> Result<()> {
    let copy = copies::scratch()?;
    let lib = copy.path().join("example/shop/domain/src/lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    std::fs::write(
        &lib,
        format!("#![verifier::exec_allows_no_decreases_clause]\n{text}"),
    )?;
    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains("escapes: example/shop/domain/src/lib.rs:1: "),
        "{printed}"
    );
    Ok(())
}

/// A decision may compare two texts, and each branch has an example that verifies: here the shop
/// asks the buyer to confirm the address, and refuses an order whose confirmed address is another
/// text of the same length. Verus tells the two apart only through the frame's lemmas a block uses
/// in each proof of example data that writes a text (`text::group_written`); without them the
/// refusal's example fails as one not rejected with its error, and the error would have to be
/// deleted.
#[test]
fn two_texts_that_differ_are_told_apart_in_an_example() -> Result<()> {
    let copy = copies::warm("shared")?;
    let lib = copy.path().join(SHOP);
    let mut text = std::fs::read_to_string(&lib)?;
    let address = "address: Address(\"12 Mill Lane\")";
    for (old, new, count) in [
        (
            "PlaceOrder { buyer: BuyerId, address: Address, lines: Lines } creates Order;",
            "PlaceOrder { buyer: BuyerId, address: Address, confirmed: Address, lines: Lines } \
             creates Order;",
            1,
        ),
        (
            "        NothingOrdered,\n",
            "        NothingOrdered,\n        /// The address confirmed is another.\n        \
             NotConfirmed,\n",
            1,
        ),
        (
            "NotPlaced =>\n            if command.lines.is_empty()",
            "NotPlaced =>\n            if command.address != command.confirmed { reject \
             NotConfirmed }\n            else if command.lines.is_empty()",
            1,
        ),
        (
            address,
            "address: Address(\"12 Mill Lane\"), confirmed: Address(\"12 Mill Lane\")",
            1,
        ),
        (
            "        reject NothingOrdered:",
            "        reject NotConfirmed:   given NotPlaced, when PlaceOrder { confirmed: \
             Address(\"12 Mill Road\"), ..place };\n        reject NothingOrdered:",
            1,
        ),
    ] {
        let at = format!("PlaceOrder {{ buyer: BuyerId(1), {address}");
        let found = if old == address {
            text.matches(&at).count()
        } else {
            text.matches(old).count()
        };
        assert_eq!(found, count, "`{old}` in the shop");
        text = if old == address {
            text.replace(&at, &format!("PlaceOrder {{ buyer: BuyerId(1), {new}"))
                .replace(
                    "PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, lines }",
                    "PlaceOrder(OrderId(7)) { buyer: BuyerId(1), address, confirmed: address, lines }",
                )
        } else {
            text.replace(old, new)
        };
    }
    std::fs::write(&lib, text)?;
    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains(" verified, 0 errors"), "{printed}");
    Ok(())
}

/// A domain crate that stops declaring itself proved becomes a plain crate, whose blocks of the
/// domain would build and never be proved; `verify` refuses it before Verus runs, whichever crates
/// it was asked to prove.
#[test]
fn verify_refuses_a_block_of_the_domain_in_a_crate_that_is_not_proved() -> Result<()> {
    let copy = copies::scratch()?;
    let manifest = copy.path().join("example/shop/domain/Cargo.toml");
    let text = std::fs::read_to_string(&manifest)?;
    std::fs::write(
        &manifest,
        text.replace("[package.metadata.verus]\nverify = true\n", ""),
    )?;
    let (code, printed) = verify(copy.path(), &["-p", "trustbelt-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains("plain: example/shop/domain/src/lib.rs:"),
        "{printed}"
    );
    assert!(
        printed.contains(
            "`aggregate!` is a block of the frame, which writes implementations of the frame's traits"
        ),
        "{printed}"
    );
    assert!(!printed.contains("verification results"), "{printed}");
    Ok(())
}

/// The hole of an import the plain build erases, on the shop: `decide` calls a function the file imports under
/// `#[cfg(verus_only)]`, which Verus proves `decide` with and the plain build would look for
/// elsewhere, in a prelude. `RecordPayment` writes the author's decision again as executable code,
/// so `verify` refuses at the author's line before Verus runs, and says where the name may stand.
#[test]
fn verify_refuses_a_name_imported_for_verus_alone_in_executable_code() -> Result<()> {
    let copy = copies::scratch()?;
    let src = copy.path().join("example/shop/domain/src");
    let lib = src.join("lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    let uses = "use vstd::prelude::*;\n";
    let decided = "            else if order.attempts.more_than_one() { FailedWithAttemptsLeft }\n";
    assert_eq!(text.matches(uses).count(), 1, "{text}");
    assert_eq!(text.matches(decided).count(), 1, "{text}");
    let text = text
        .replacen(
            uses,
            &format!("#[cfg(verus_only)]\nuse crate::proved::spare;\n{uses}\nmod proved;\n"),
            1,
        )
        .replacen(
            decided,
            "            else if spare(order.attempts) { FailedWithAttemptsLeft }\n",
            1,
        );
    let line = text
        .lines()
        .position(|line| line.contains("else if spare(order.attempts)"))
        .ok_or("no decision")?
        + 1;
    let imported = text
        .lines()
        .position(|line| line == "use crate::proved::spare;")
        .ok_or("no import")?
        + 1;
    std::fs::write(&lib, &text)?;
    std::fs::write(
        src.join("proved.rs"),
        "//! What Verus proves `decide` with.\n\nuse crate::Attempts;\nuse vstd::prelude::*;\n\n\
         verus! {\n\n/// Whether another attempt is left after this one.\n\
         pub open spec fn spec_spare(attempts: Attempts) -> bool {\n    \
         attempts.more_than_one()\n}\n\n/// The code of `spec_spare`.\n\
         pub fn spare(attempts: Attempts) -> (out: bool)\n    ensures\n        \
         out == spec_spare(attempts),\n{\n    attempts.more_than_one()\n}\n\n} // verus!\n",
    )?;

    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains(&format!(
            "hidden: example/shop/domain/src/lib.rs:{line}: your text in `command!`"
        )),
        "{printed}"
    );
    assert!(
        printed.contains(&format!(
            "`spare` stands here in executable code, which the plain build compiles too, and \
             this file imports it under `#[cfg(verus_only)]` (line {imported})"
        )),
        "{printed}"
    );
    assert!(
        printed.contains(
            "verify: refused: 1 findings of the rules; Verus runs once the rules hold, as in \
             `check`"
        ),
        "{printed}"
    );
    assert!(!printed.contains("verification results"), "{printed}");
    Ok(())
}

/// A copy of the repository whose `trustbelt-dsl` differs from the one this tool was built with
/// by one token: a state with no invariant is written `false` where it was `true`. The compiler
/// would build that copy, and Verus prove it, while the rules, `expand` and the document read
/// this tool's: `expand`, `document`, `check` and `verify` each refuse before they read a block,
/// name the file and the line, and say what to do.
#[test]
fn a_workspace_whose_macros_are_not_the_tools_is_refused() -> Result<()> {
    let copy = copies::scratch()?;
    let path = copy.path().join("crates/trustbelt-dsl/src/aggregate.rs");
    let text = std::fs::read_to_string(&path)?;
    let token = "            None => quote! { true },\n        };\n        let pattern";
    assert_eq!(
        text.matches(token).count(),
        1,
        "the token to change is not in aggregate.rs"
    );
    let line = text[..text.find(token).ok_or("no token")?].lines().count() + 1;
    std::fs::write(
        &path,
        text.replacen(token, &token.replace("true", "false"), 1),
    )?;
    let refusal = format!(
        "macros: crates/trustbelt-dsl/src/aggregate.rs:{line}: `trustbelt-dsl 0.1.0`, which this \
         workspace builds its blocks with, is not the one this tool was built with: this file \
         differs from that one's from line {line}, so the rules, `trustbelt expand` and \
         `trustbelt document` would read another expansion of the blocks than the one the \
         compiler builds and Verus proves; build the tool from this workspace's source and run \
         that build: in the repository of the frame, `cargo run -q -p trustbelt -- <command>`"
    );
    for args in [
        &["expand", "-p", "shop-domain"][..],
        &["document", "-p", "shop-domain", "--check"],
        &["check", "-p", "shop-domain"],
        &["verify", "-p", "shop-domain"],
    ] {
        let (code, printed) = trustbelt(copy.path(), args)?;
        assert_eq!(code, Some(1), "{args:?}: {printed}");
        assert!(printed.contains(&refusal), "{args:?}: {printed}");
        assert!(
            printed.contains("refused: 1 findings of the rule `macros`"),
            "{args:?}: {printed}"
        );
        for read in [
            "verus! {",
            "document:",
            "check: [1/6]",
            "verify: shop-domain",
        ] {
            assert!(!printed.contains(read), "{args:?} ran: {printed}");
        }
    }

    // The same token put back: the copy is the tool's again, and `expand` reads it.
    std::fs::write(&path, &text)?;
    let (code, printed) = trustbelt(copy.path(), &["expand", "-p", "shop-domain", "Order"])?;
    assert_eq!(code, Some(0), "{printed}");
    Ok(())
}

/// The review's experiment: the lender's `open_borrower`, which the invariant "one open loan per
/// person" calls, gutted so that it says no loan has a borrower, and so the invariant refuses
/// nothing. The format and the rules pass, and the gate `document` fails: the helper is printed
/// in `DOMAIN.md`, so the document the blocks give is not the one written. Written again, the
/// document shows the gutted formula where the old one stood.
#[test]
fn a_helper_an_invariant_calls_changes_the_document() -> Result<()> {
    let copy = copies::warm("shared")?;
    let helpers = copy.path().join("example/lender/domain/src/invariants.rs");
    let text = std::fs::read_to_string(&helpers)?;
    let kept = "        Loan::Outstanding(open) => Some(open.borrower),\n";
    let gutted = "        Loan::Outstanding(open) => None,\n";
    assert_eq!(text.matches(kept).count(), 1, "{text}");
    std::fs::write(&helpers, text.replacen(kept, gutted, 1))?;
    let document = copy.path().join("example/lender/domain/DOMAIN.md");
    let before = std::fs::read_to_string(&document)?;
    assert!(before.contains(kept.trim_end()), "{before}");

    let (code, printed) = trustbelt(copy.path(), &["check", "-p", "lender-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    for line in [
        "  format   passed\n",
        "  rules    passed\n",
        "  document FAILED\n",
        "check: FAILED at document",
    ] {
        assert!(printed.contains(line), "{printed}");
    }
    assert!(
        printed.contains(
            "document: example/lender/domain/DOMAIN.md is not what the blocks of `lender-domain` \
             and the helper formulas they call give today"
        ),
        "{printed}"
    );

    let (code, printed) = trustbelt(copy.path(), &["document", "-p", "lender-domain", "--write"])?;
    assert_eq!(code, Some(0), "{printed}");
    let after = std::fs::read_to_string(&document)?;
    // What changed in the document is the formula, at the line where it stood.
    let changed: Vec<(&str, &str)> = before
        .lines()
        .zip(after.lines())
        .filter(|(old, new)| old != new)
        .collect();
    assert_eq!(
        changed,
        [(kept.trim_end(), gutted.trim_end())],
        "the document changes only in the gutted line"
    );
    assert_eq!(before.lines().count(), after.lines().count());
    let (code, printed) = trustbelt(copy.path(), &["document", "-p", "lender-domain", "--check"])?;
    assert_eq!(code, Some(0), "{printed}");
    Ok(())
}

/// The names a block writes beside the author's text that the author's text does not read are the
/// block's own, made at the macro's site: an author's name spelled the same neither reads one nor
/// hides one, in one block or in a part of a context. Hygiene is the compiler's, so it is shown on
/// a copy of the shop that Verus builds and proves. First the shop reads each of those names where
/// the block writes it: each is refused at the author's line. Then the shop spells its own names
/// so, each where it once stood beside the block's: an event's field and a state bound as
/// `aggregate`, a state of `may become` bound as `after_aggregate`, a table named `id`, a walk of
/// a fact that binds `found`, a row of `waiting` that binds its key as `found`, and an invariant,
/// in a part, that binds `context`. Before these names
/// were the blocks' own, rustc refused that shop with mismatched types; now it is proved as
/// written, with the scenarios that pin what each command gives. A fact reads a field `from
/// facts` (the rule `known`), so `RecordPayment` carries one in this copy, `paid_before`, whether
/// some order is paid already, which no scenario's context holds.
#[test]
fn the_names_a_block_writes_are_out_of_the_authors_reach() -> Result<()> {
    let copy = copies::warm("shared")?;
    let lib = copy.path().join(SHOP);
    let shop = std::fs::read_to_string(&lib)?;
    let declared = "RecordPayment { payment: Payment } changes Order;";
    assert!(
        shop.contains(declared),
        "the shop declares `RecordPayment` otherwise"
    );
    let shop = shop
        .replace(
            declared,
            "RecordPayment { payment: Payment, paid_before: Payment from facts } changes Order;",
        )
        .replace(
            "{ payment: Payment::Succeeded }",
            "{ payment: Payment::Succeeded, paid_before: Payment::Failed }",
        )
        .replace(
            "{ payment: Payment::Failed }",
            "{ payment: Payment::Failed, paid_before: Payment::Failed }",
        );
    std::fs::write(&lib, &shop)?;

    // The block's names, read by the author's text: each is a name nothing of the author's binds.
    let reads = [
        Edit {
            file: SHOP,
            old: "        Packed => itself,\n    }\n}",
            new: "        Packed => itself: after_aggregate == after_aggregate,\n    }\n}",
        },
        Edit {
            file: SHOP,
            old: "        Paid | Closed => nothing,\n    }\n\n    examples {\n        \
                  let open",
            new: "        Paid | Closed => if aggregate == aggregate { nothing } else { \
                  nothing },\n    }\n\n    examples {\n        let open",
        },
        Edit {
            file: SHOP,
            old: "Paid:                   given open, when RecordPayment { payment: \
                  Payment::Succeeded, paid_before: Payment::Failed };",
            new: "Paid:                   given open, when RecordPayment { payment: \
                  arrow, paid_before: Payment::Failed };",
        },
        Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
            new: "        /// A fact.\n        external RecordPayment(id) on orders, sent by PaymentProvider, \
                  facts: command.paid_before == routed,\n",
        },
        Edit {
            file: SHOP,
            old: "outside TellClosed(id);",
            new: "outside TellClosed(happened);",
        },
        Edit {
            file: SHOP,
            old: "        outside: [Ship(OrderId(7), Address(\"12 Mill Lane\"), Quantity(2))],",
            new: "        outside: [Ship(done, Address(\"12 Mill Lane\"), Quantity(2))],",
        },
    ];
    edit(copy.path(), &reads, "the block's names read")?;
    let read = std::fs::read_to_string(&lib)?;
    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    for (name, edit) in [
        "after_aggregate",
        "aggregate",
        "arrow",
        "routed",
        "happened",
        "done",
    ]
    .iter()
    .zip(&reads)
    {
        let written = edit
            .new
            .lines()
            .find(|line| line.contains(name))
            .ok_or_else(|| format!("no edit reads `{name}`"))?;
        let line = read
            .lines()
            .position(|line| line.contains(written))
            .ok_or_else(|| format!("no line `{written}`"))?
            + 1;
        let refused = format!("cannot find value `{name}` in this scope");
        let at = format!("--> {SHOP}:{line}:");
        assert!(
            printed
                .split("error[")
                .any(|error| error.contains(&refused) && error.contains(&at)),
            "`{name}` is not refused at {SHOP}:{line}:\n{printed}"
        );
    }

    // The author's names, spelled as the block's.
    std::fs::write(&lib, &shop)?;
    let spelled = [
        Edit {
            file: SHOP,
            old: "        Open(before) => itself(after): after.attempts <= before.attempts,\n        \
                  Open => Paid | Closed,",
            new: "        Open(after_aggregate) => itself(after): \
                  after.attempts <= after_aggregate.attempts,\n        \
                  Open => Paid | Closed,",
        },
        Edit {
            file: SHOP,
            old: "        FailedWithAttemptsLeft: Open(order) =>\n            Open { buyer: order.buyer, \
                  address: order.address, lines: order.lines, attempts: order.attempts.one_fewer() },",
            new: "        FailedWithAttemptsLeft { aggregate: Payment }: Open(order) =>\n            Open { \
                  buyer: order.buyer, address: order.address, lines: order.lines, attempts: if \
                  aggregate == Payment::Failed { order.attempts.one_fewer() } else { order.attempts } },",
        },
        Edit {
            file: SHOP,
            old: "        Open(order) =>\n            if command.payment == Payment::Succeeded {\n                \
                  Paid {\n                    address: order.address,\n                    items: \
                  order.lines.sum(Quantity::NONE, |total: Quantity, line: Line| \
                  total.plus(line.quantity)),\n                }\n            }\n            else if \
                  order.attempts.more_than_one() { FailedWithAttemptsLeft }",
            new: "        Open(aggregate) =>\n            if command.payment == Payment::Succeeded { \
                  Paid { address: aggregate.address, items: aggregate.lines.sum(Quantity::NONE, \
                  |total: Quantity, line: Line| total.plus(line.quantity)) } }\n            else \
                  if aggregate.attempts.more_than_one() { FailedWithAttemptsLeft { aggregate: \
                  command.payment } }",
        },
        // Each of the two scenarios of a failed payment with attempts left, told apart by the
        // attempts they leave.
        Edit {
            file: SHOP,
            old: "attempts: Attempts::TWO, ..before } } },\n        events:  [Order(OrderId(7)): \
                  RecordPayment::FailedWithAttemptsLeft],",
            new: "attempts: Attempts::TWO, ..before } } },\n        events:  [Order(OrderId(7)): \
                  RecordPayment::FailedWithAttemptsLeft { aggregate: Payment::Failed }],",
        },
        Edit {
            file: SHOP,
            old: "attempts: Attempts::ONE, ..before } } },\n        events:  [Order(OrderId(7)): \
                  RecordPayment::FailedWithAttemptsLeft],",
            new: "attempts: Attempts::ONE, ..before } } },\n        events:  [Order(OrderId(7)): \
                  RecordPayment::FailedWithAttemptsLeft { aggregate: Payment::Failed }],",
        },
        Edit {
            file: SHOP,
            old: "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
            new: "        /// A fact.\n        external RecordPayment(id) on orders, sent by PaymentProvider,\n            \
                  facts: (command.paid_before == Payment::Succeeded) == orders.any(|found| match found \
                  { Paid => true, NotPlaced | Open | Closed => false }),\n",
        },
        Edit {
            file: SHOP,
            old: "        Order(id) {\n            /// An open order waits for a payment, which the provider was \
                  asked for.\n            Open => Payment(id: OrderId), asked by AskPayment(id);",
            new: "        Order(found) {\n            /// An open order waits for a payment, which the provider was \
                  asked for.\n            Open => Payment(found: OrderId), asked by AskPayment(found);",
        },
        // The invariant moves into a part.
        Edit {
            file: SHOP,
            old: "    actors {\n        /// A signed-in buyer",
            new: "    parts: crate::returns::returns,\n\n    actors {\n        /// A signed-in buyer",
        },
        Edit {
            file: SHOP,
            old: "use vstd::prelude::*;\n",
            new: "use vstd::prelude::*;\n\nmod returns;\n",
        },
    ];
    edit(
        copy.path(),
        &spelled,
        "the author's names spelled as the block's",
    )?;
    let text = std::fs::read_to_string(&lib)?;
    let invariants = text
        .find("    invariants {\n")
        .ok_or("the shop has no invariants")?;
    let end = invariants
        + text[invariants..]
            .find("\n    }\n}\n")
            .ok_or("the shop's invariants close")?
        + "\n    }\n".len();
    let text = format!("{}{}", &text[..invariants], &text[end..]);
    // The parcels are kept in a table named `id`, as the keys are.
    std::fs::write(&lib, text.replace("parcels", "id"))?;
    std::fs::write(
        copy.path().join("example/shop/domain/src/returns.rs"),
        "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What the shop \
         promises of every order and its parcel.\n    part returns of Shop;\n\n    invariants \
         {\n        /// The shop packs what is paid for and nothing else.\n        \
         paid_orders_are_packed: forall |context: OrderId| #![trigger id.has(context)]\n            \
         (id.has(context) <==> (orders.has(context) && orders.at(context) is Paid))\n            \
         && (id.has(context) ==> id.at(context) is Packed)\n            refuses { orders: { \
         OrderId(1) => Order::Paid }, id: {} },\n    }\n}\n",
    )?;
    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains(", 0 errors"), "{printed}");
    assert!(
        printed.contains("verify: 1 of 1 crates proved without error"),
        "{printed}"
    );
    Ok(())
}

/// One edit an author makes: `old`, which occurs exactly once in `file`, becomes `new`, which
/// then occurs exactly once too, so that the edit can be undone.
struct Edit {
    file: &'static str,
    old: &'static str,
    new: &'static str,
}

/// How a run of the tool ends.
enum Ends {
    /// `check` passes every gate.
    Passes,
    /// `check` stops at this gate.
    StopsAt(&'static str),
    /// Another command fails.
    Fails,
}

/// The frame's `Meets` obliges `step` to decide each external command on the aggregate `meets`
/// gives, so a `meets` that gives none where the shop's `step` decides on a stored order does not
/// verify. The blocks write `meets` from the table and the key and the rule `blocks` refuses one
/// written by hand, so the shop's context is put in as what it becomes (`trustbelt expand`), with
/// that one `meets` changed, and Verus is run on it directly: the one error is the obligation, at
/// the shop's `step_decides_on_what_it_meets`. An obligation weakened in the frame (`ensures
/// true`) changes no count of the examples, and fails this test.
#[test]
fn a_meets_that_is_not_what_step_decides_on_does_not_verify() -> Result<()> {
    let met = "    open spec fn meets(self, id: OrderId) -> Option<Order> {\n        \
               ::trustbelt_domain::context::held_in(self.orders, id)\n";
    let (verified, printed) = shop_as_expanded_with(&[(
        met,
        &met.replace(
            "::trustbelt_domain::context::held_in(self.orders, id)",
            "None",
        ),
    )])?;
    assert!(!verified, "{printed}");
    assert_eq!(printed.matches("error: ").count(), 2, "{printed}");
    assert!(
        printed.contains("error: postcondition not satisfied")
            && printed.contains("match self.meets(key) {")
            && printed.contains("verification results:: ")
            && printed.contains(" verified, 1 errors"),
        "{printed}"
    );
    page_points_at("`meets` gives no aggregate", "match self.meets(key) {")
}

/// The frame's `Chained::step_is_what_happened` obliges every step to leave the context its events
/// give back, applied to the aggregates they name, and nothing else changed. Here placing an order
/// also packs a parcel already kept under the order's number, in its formula (`step`) and in its
/// code (`Working::apply`) alike, which no event says. In a sound shop no such parcel exists, so no
/// invariant, scenario or other obligation sees it, and the one error is this obligation, at the
/// lemma that proves it for placing an order (`lemma_place_order_is_what_happened`). The block
/// writes both and the rule `blocks` refuses either
/// written by hand, so the shop's context is put in as what it becomes, with those two arms
/// changed, and Verus is run on it directly.
#[test]
fn a_step_that_changes_what_no_event_says_does_not_verify() -> Result<()> {
    let placed = "created_in::<OrderId, PlaceOrder, DomainEvent>(\n            self.orders,\n            \
                  id,\n            command,\n        ) {\n            Some((orders, happened)) => \
                  Ok((Shop { orders, ..self },";
    let packed = "Shop { orders, parcels: if self.parcels.contains_key(id) { \
                  self.parcels.insert(id, Parcel::Packed) } else { self.parcels } }";
    let applied = "create_in::<OrderId, PlaceOrder, DomainEvent>(\n            &mut \
                   self.orders,\n            Ghost(self.port.shows().orders),\n            \
                   id,\n            found,\n            &command,\n        );\n        match \
                   result {\n            Ok(happened) => Ok(happened),";
    let packs = "Ok(happened) => { if Self::read_parcel(&mut self.port, &self.parcels, id).is_some() \
                 { let ghost before = self.parcels@; self.parcels.put(id, Parcel::Packed); \
                 proof { ::trustbelt_domain::table::lemma_write_over(self.port.shows().parcels, \
                 before, id, Parcel::Packed); } } Ok(happened) },";
    let (verified, printed) = shop_as_expanded_with(&[
        (placed, &placed.replace("Shop { orders, ..self }", packed)),
        (
            applied,
            &applied.replace("Ok(happened) => Ok(happened),", packs),
        ),
    ])?;
    assert!(!verified, "{printed}");
    assert_eq!(printed.matches("error: ").count(), 2, "{printed}");
    assert!(
        printed.contains("error: postcondition not satisfied")
            && printed.contains("done.0 == match done.1")
            && printed.contains(" verified, 1 errors"),
        "{printed}"
    );
    page_points_at(
        "a step changes what no event says",
        "done.0 == match done.1",
    )
}

/// The row of `docs/failures.md` that starts with `row` quotes, where Verus points, the `piece` a
/// run of its failure prints, so that a formula the block no longer writes is not quoted there.
fn page_points_at(row: &str, piece: &str) -> Result<()> {
    let page = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/failures.md"),
    )?;
    let line = page
        .lines()
        .find(|line| line.starts_with(&format!("| {row}")))
        .ok_or(format!("docs/failures.md has no row `{row}`"))?;
    assert!(
        line.contains(piece),
        "the row `{row}` of docs/failures.md does not quote `{piece}`, which the run prints: {line}"
    );
    Ok(())
}

/// The shop with its `bounded_context!` put in as what it becomes (`trustbelt expand`), with each
/// `old` of `changes`, which occurs once in that text, changed to its `new`, and Verus run on it as
/// `trustbelt verify` runs it, without the rules, which refuse what is written by hand: whether it
/// verified, and what it printed.
fn shop_as_expanded_with(changes: &[(&str, &str)]) -> Result<(bool, String)> {
    let copy = copies::warm("shared")?;
    let (code, mut expanded) = trustbelt(copy.path(), &["expand", "-p", "shop-domain", "Shop"])?;
    assert_eq!(code, Some(0), "{expanded}");
    for (old, new) in changes {
        assert_eq!(expanded.matches(old).count(), 1, "{old}\n{expanded}");
        expanded = expanded.replacen(old, new, 1);
    }
    let lib = copy.path().join(SHOP);
    let text = std::fs::read_to_string(&lib)?;
    let start = text
        .find("bounded_context! {\n")
        .ok_or("the shop has no bounded_context!")?;
    let end = start
        + text[start..]
            .find("\n}\n")
            .ok_or("no end of the shop's bounded_context!")?
        + "\n}\n".len();
    let imports =
        "use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};";
    assert_eq!(text.matches(imports).count(), 1, "{text}");
    let text = format!("{}{expanded}\n{}", &text[..start], &text[end..]).replacen(
        imports,
        &imports.replace("bounded_context, ", ""),
        1,
    );
    std::fs::write(&lib, text)?;

    let manifest = std::fs::read_to_string(copy.path().join("Cargo.toml"))?;
    let pinned = |key: &str| -> Result<String> {
        Ok(manifest
            .lines()
            .find_map(|line| line.strip_prefix(&format!("{key} = \"")))
            .and_then(|rest| rest.strip_suffix('"'))
            .ok_or_else(|| format!("the workspace pins no {key}"))?
            .to_string())
    };
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "arm64-macos",
        ("macos", "x86_64") => "x86-macos",
        ("linux", "x86_64") => "x86-linux",
        ("linux", "aarch64") => "arm64-linux",
        (os, arch) => return Err(format!("no pin for {os}-{arch}").into()),
    };
    let home = std::env::home_dir().ok_or("no home")?;
    let trustbelt_home = std::env::var_os("TRUSTBELT_HOME")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| home.join(".trustbelt"));
    let verus = trustbelt_home
        .join("verus")
        .join(pinned("release")?)
        .join(format!("verus-{platform}"));
    let cargo_bin = std::env::var_os("CARGO_HOME")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| home.join(".cargo"))
        .join("bin");
    let path = std::env::join_paths([verus, cargo_bin, "/usr/bin".into(), "/bin".into()])?;
    let mut command = Command::new("cargo");
    command
        .current_dir(copy.path())
        .env_clear()
        .env("HOME", &home)
        .env("PATH", path)
        .env("RUSTUP_TOOLCHAIN", pinned("toolchain")?)
        .args([
            "verus",
            "verify",
            "--fwd-verus-args-to",
            "roots",
            "-p",
            "shop-domain",
            "--",
            "--no-cheating",
        ]);
    for kept in ["CARGO_HOME", "RUSTUP_HOME"] {
        if let Some(value) = std::env::var_os(kept) {
            command.env(kept, value);
        }
    }
    let output = command.output()?;
    let printed = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    println!("{printed}");
    Ok((output.status.success(), printed))
}

/// The frame's `waiting_is_asked_for` obliges the policy of every event that leaves an aggregate in
/// a state of the table `waiting` to send what its row is asked by, but a request still open. The
/// shop's failed payment leaves the order open, waiting for a payment as before, and closes the
/// request asked before, since `RecordPayment` answers `AskPayment`; with its request dropped from
/// its row of `policies`, the order would wait for ever, and Verus refuses it at that row, saying
/// which state waits and what it is asked by, besides the two scenarios that state what a failed
/// payment with attempts left sends.
#[test]
fn a_waiting_state_whose_request_an_event_drops_does_not_verify() -> Result<()> {
    let copy = copies::warm("shared")?;
    let lib = copy.path().join(SHOP);
    let text = std::fs::read_to_string(&lib)?;
    let row = "RecordPayment::FailedWithAttemptsLeft  => outside AskPayment(id);";
    assert_eq!(text.matches(row).count(), 1, "{text}");
    let dropped = "RecordPayment::FailedWithAttemptsLeft  => nothing;";
    let text = text.replacen(row, dropped, 1);
    let line = text
        .lines()
        .position(|line| line.contains(dropped))
        .ok_or("no dropped row")?
        + 1;
    std::fs::write(&lib, text)?;
    let (code, printed) = verify(copy.path(), &["-p", "shop-domain"])?;
    assert_eq!(code, Some(1), "{printed}");
    let at = format!("--> {SHOP}:{line}:");
    let message = "the row `RecordPayment::FailedWithAttemptsLeft` of `policies` does not send \
                   what `waiting` asks: its event leaves `Order` in a state that waits (`Open` is \
                   asked by `AskPayment(id)`), and the row sends each request that state is asked \
                   by, under the aggregate's key";
    assert!(
        printed
            .split("error: ")
            .any(|error| error.starts_with(message) && error.contains(&at)),
        "the dropped request is not refused at {SHOP}:{line} with what it means:\n{printed}"
    );
    assert!(printed.contains(" verified, 3 errors"), "{printed}");
    Ok(())
}

/// One run of the tool: whether the document is written again first, the arguments, how it ends,
/// and what the section quotes of it in its prose, each found in the section and in what the
/// tool prints, with runs of white space read as one space.
struct Run {
    writes_document: bool,
    args: &'static [&'static str],
    ends: Ends,
    quoted: &'static [&'static str],
}

/// One run of a step of the worked example, after the edits an author makes first.
struct Step {
    /// The step of the section, `**<number>. ..**`.
    number: usize,
    edits: &'static [Edit],
    run: Run,
}

/// One row of the section's table "What a broken change meets": the change made to the
/// finished example, the code of it the row shows, and the runs that meet it.
struct Broken {
    edits: &'static [Edit],
    change: &'static str,
    runs: &'static [Run],
}

const SHOP: &str = "example/shop/domain/src/lib.rs";
const SHOP_DOCUMENT: &str = "example/shop/domain/DOMAIN.md";
const MODEL: &str = "example/shop/conformance/src/lib.rs";
const DSL_TESTS: &str = "crates/trustbelt-dsl/src/document/tests.rs";

/// Every file the worked example changes, the document aside.
const CHANGED: [&str; 3] = [SHOP, MODEL, DSL_TESTS];

const CHECK_SHOP: &[&str] = &["check", "-p", "shop-domain"];

/// The shop, its conformance crate, and the frame's macros, whose tests read the shop: every
/// package the worked example changes.
const CHECK_CHANGED: &[&str] = &[
    "check",
    "-p",
    "shop-domain",
    "-p",
    "shop-conformance",
    "-p",
    "trustbelt-dsl",
];

/// The first edit of the worked example, which writes `Cancel`.
const CANCEL: Edit = Edit {
    file: SHOP,
    old: r#"        Packed: given NotPacked, when Pack;
    }
}
"#,
    new: r#"        Packed: given NotPacked, when Pack;
    }
}

command! {
    /// The buyer cancels an order not yet paid.
    Cancel { by: BuyerId } changes Order;

    events {
        /// The order is closed unpaid.
        Cancelled: Open => Closed,
    }
    errors {
        /// Only the buyer who placed the order cancels it.
        NotTheBuyer,
        /// A paid order is not cancelled.
        AlreadyPaid,
    }

    decide {
        Open(order) => if command.by != order.buyer { reject NotTheBuyer } else { Cancelled },
        Paid => reject AlreadyPaid,
        Closed => nothing,
    }
}
"#,
};

/// The worked example of `docs/domain.md`, "A worked example: a buyer cancels an order": the
/// edits of each step and the runs of the tool after them. What the tool prints is in the section;
/// the test reads it there.
const WORKED: &[Step] = &[
    Step {
        number: 1,
        edits: &[CANCEL],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[],
        },
    },
    Step {
        number: 2,
        edits: &[Edit {
            file: SHOP,
            old: r#"        Closed => nothing,
    }
}
"#,
            new: r#"        Closed => nothing,
    }

    examples {
        let open = Open { buyer: BuyerId(1), address: Address("12 Mill Lane"),
                          lines: Lines([Line { item: ItemId(3), quantity: Quantity(2) }]), attempts: Attempts::THREE };

        Cancelled:          given open, when Cancel { by: BuyerId(1) };
        reject NotTheBuyer: given open, when Cancel { by: BuyerId(2) };
    }
}
"#,
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[
                "the error `AlreadyPaid` has no example: write an aggregate and a command \
                       that give it in `examples`, as in `reject AlreadyPaid: given <state>, when \
                       Cancel { .. };`; an error no input gives is deleted",
            ],
        },
    },
    Step {
        number: 2,
        edits: &[Edit {
            file: SHOP,
            old: "        reject NotTheBuyer: given open, when Cancel { by: BuyerId(2) };\n",
            new: "        reject NotTheBuyer: given open, when Cancel { by: BuyerId(2) };
        reject AlreadyPaid: given Paid, when Cancel { by: BuyerId(1) };\n",
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[],
        },
    },
    Step {
        number: 3,
        edits: &[Edit {
            file: SHOP,
            old: "    handles: PlaceOrder, RecordPayment,\n",
            new: "    handles: PlaceOrder, RecordPayment, Cancel,\n",
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[],
        },
    },
    Step {
        number: 4,
        edits: &[Edit {
            file: SHOP,
            old: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);\n",
            new: "            RecordPayment::ClosedOnLastAttempt     => outside TellClosed(id);
            Cancel::Cancelled                      => outside TellClosed(id);\n",
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[],
        },
    },
    Step {
        number: 5,
        edits: &[Edit {
            file: SHOP,
            old: "        internal Pack(id) creates parcels;\n",
            new: r#"        external Cancel(id) on orders, sent by Buyer(command.by), facts: none,
            shown by an_open_order_is_cancelled;
        internal Pack(id) creates parcels;
"#,
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[],
        },
    },
    Step {
        number: 6,
        edits: &[Edit {
            file: SHOP,
            old: "        unauthorized,\n    }\n}\n",
            new: r#"        unauthorized,
    }
}

scenario! {
    /// The buyer cancels the order just placed: it is closed, and the buyer is told.
    an_open_order_is_cancelled {
        given:   after an_order_is_placed_and_its_payment_asked_for,
        when:    Buyer(BuyerId(1)) sends Cancel(OrderId(7)) { by: BuyerId(1) },
        then:    Shop { orders: { OrderId(7) => Order::Closed } },
        events:  [Order(OrderId(7)): Cancel::Cancelled],
        outside: [TellClosed(OrderId(7))],
        reply:   Done,
    }
}
"#,
        }],
        run: Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("document"),
            quoted: &[],
        },
    },
    Step {
        number: 7,
        edits: &[],
        run: Run {
            writes_document: true,
            args: CHECK_SHOP,
            ends: Ends::Passes,
            quoted: &["verify: shop-domain: 266 verified, 0 errors"],
        },
    },
    Step {
        number: 8,
        edits: &[],
        run: Run {
            writes_document: false,
            args: CHECK_CHANGED,
            ends: Ends::StopsAt("clippy"),
            quoted: &[],
        },
    },
    Step {
        number: 8,
        edits: &[
            Edit {
                file: MODEL,
                old: "    Actor, Address, Awaited, BuyerId, DomainEvent, External, ItemId, Line, Lines, \
                      OrderId, Payment,\n    PlaceOrder, Quantity, RecordPayment, Rejection, \
                      Request, Shop, ShopInMemory, ShopWorking,\n",
                new: "    Actor, Address, Awaited, BuyerId, Cancel, DomainEvent, External, ItemId, Line, \
                      Lines, OrderId,\n    Payment, PlaceOrder, Quantity, RecordPayment, \
                      Rejection, Request, Shop, ShopInMemory,\n    ShopWorking,\n",
            },
            Edit {
                file: MODEL,
                old: r#"&["PlaceOrder", "RecordPayment"];"#,
                new: r#"&["PlaceOrder", "RecordPayment", "Cancel"];"#,
            },
            Edit {
                file: MODEL,
                old: r#"                    routed: External::RecordPayment(OrderId(number), RecordPayment { payment }),
                }
            ),
        ]
"#,
                new: r#"                    routed: External::RecordPayment(OrderId(number), RecordPayment { payment }),
                }
            ),
            1 => (1_u64..=4, buyer())
                .prop_flat_map(|(number, by)| {
                    actor(Actor::Buyer(by)).prop_map(move |actor| Call {
                        actor,
                        routed: External::Cancel(OrderId(number), Cancel { by }),
                    })
                }),
        ]
"#,
            },
            Edit {
                file: MODEL,
                old: "            External::RecordPayment(_, _) => \"RecordPayment\",\n",
                new: "            External::RecordPayment(_, _) => \"RecordPayment\",
            External::Cancel(_, _) => \"Cancel\",\n",
            },
        ],
        run: Run {
            writes_document: false,
            args: CHECK_CHANGED,
            ends: Ends::StopsAt("test"),
            quoted: &[],
        },
    },
    Step {
        number: 8,
        edits: &[
            Edit {
                file: DSL_TESTS,
                old: "    assert_eq!(shop.scenarios.len(), 7);\n",
                new: "    assert_eq!(shop.scenarios.len(), 8);\n",
            },
            Edit {
                file: DSL_TESTS,
                old: "    assert_eq!(all.len(), 2);\n",
                new: "    assert_eq!(all.len(), 3);\n",
            },
        ],
        run: Run {
            writes_document: false,
            args: CHECK_CHANGED,
            ends: Ends::Passes,
            quoted: &[],
        },
    },
];

/// The rows of "What a broken change meets", in their order, each made on the finished example
/// and undone after.
const BROKEN: &[Broken] = &[
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "{ reject NotTheBuyer } else { Cancelled },\n",
            new: "{ reject NotTheBuyer } else if order.attempts.count() > 2 { Cancelled } else { nothing },\n",
        }],
        change: "Open(order) => if command.by != order.buyer { reject NotTheBuyer } else if order.attempts.count() > 2 { Cancelled } else { nothing },",
        runs: &[Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[
                "literals: example/shop/domain/src/lib.rs:212: `2` is a bare number in a \
                       block; every number of a domain has a type and a name in \
                       `value_objects!`: declare a constant there (`Attempts(u8) { const THREE = \
                       3; }`) and write `Attempts::THREE` here, or an operation of the value \
                       (`attempts.more_than_one()`)",
            ],
        }],
    },
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "        Paid => reject AlreadyPaid,\n        Closed => nothing,\n",
            new: "        Paid => reject AlreadyPaid,\n",
        }],
        change: "the state `Closed` left out of `decide`",
        runs: &[Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[
                "known: example/shop/domain/src/lib.rs:212: `decide` of `Cancel` says nothing of \
                 `Closed`, a state of `Order`: the decision is written for every state, so write \
                 a row for it, `Closed => nothing,`",
            ],
        }],
    },
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "        Cancelled:          given open, when Cancel { by: BuyerId(1) };\n",
            new: "        Cancelled:          given open, when Cancel { by: BuyerId(2) };\n",
        }],
        change: "Cancelled: given open, when Cancel { by: BuyerId(2) };",
        runs: &[
            Run {
                writes_document: false,
                args: CHECK_SHOP,
                ends: Ends::StopsAt("document"),
                quoted: &[],
            },
            Run {
                writes_document: true,
                args: CHECK_SHOP,
                ends: Ends::StopsAt("verify"),
                quoted: &[
                    "error: the example of `Cancelled` does not walk its arrow",
                    "--> example/shop/domain/src/lib.rs:221:",
                ],
            },
        ],
    },
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "        Cancelled: Open => Closed,\n",
            new: "        Cancelled: Open => Paid,\n",
        }],
        change: "Cancelled: Open => Paid,",
        runs: &[
            Run {
                writes_document: false,
                args: CHECK_SHOP,
                ends: Ends::StopsAt("document"),
                quoted: &[],
            },
            Run {
                writes_document: true,
                args: CHECK_SHOP,
                ends: Ends::StopsAt("verify"),
                quoted: &[
                    "error: the invariant `paid_orders_are_packed` is not kept by `Cancel` without \
                     a proof",
                    "--> example/shop/domain/src/lib.rs:247:",
                    "error: `orders` is not what the command leaves in it",
                ],
            },
            Run {
                writes_document: false,
                args: &["verify", "--explain", "-p", "shop-domain"],
                ends: Ends::Fails,
                quoted: &["after.orders.index(id) is Paid ✘"],
            },
        ],
    },
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "    Cancel { by: BuyerId } changes Order;\n",
            new: "    Cancel { by: BuyerId } changes Payment;\n",
        }],
        change: "Cancel { by: BuyerId } changes Payment;",
        runs: &[Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[
                "known: example/shop/domain/src/lib.rs:198: `Cancel` changes `Payment`, and no \
                 `aggregate!` of this crate is `Payment`: a command changes one aggregate of the \
                 crate, one of `Order` and `Parcel`; write it after `changes`, as in `Cancel { .. \
                 } changes Order;`",
            ],
        }],
    },
    Broken {
        edits: &[Edit {
            file: SHOP,
            old: "Buyer(BuyerId(1)) sends Cancel(OrderId(7))",
            new: "Buyer sends Cancel(OrderId(7))",
        }],
        change: "when: Buyer sends Cancel(OrderId(7)) { by: BuyerId(1) },",
        runs: &[Run {
            writes_document: false,
            args: CHECK_SHOP,
            ends: Ends::StopsAt("rules"),
            quoted: &[
                "known: example/shop/domain/src/lib.rs:424: `Buyer` carries who it is \
                 (`Buyer(BuyerId)` in `actors`): write which one sends the command, `when: \
                 Buyer(BuyerId(1)) sends ..`",
            ],
        }],
    },
];

const SECTION: &str = "A worked example: a buyer cancels an order";

/// The section of `docs/domain.md` the worked example is, read from the copy: the text of each
/// numbered step, and the rows of the table "What a broken change meets" below its header.
struct Section {
    steps: Vec<(usize, String)>,
    rows: Vec<String>,
}

fn section(domain: &str) -> Result<Section> {
    let heading = format!("\n## {SECTION}\n");
    let start = domain
        .find(&heading)
        .ok_or_else(|| format!("docs/domain.md has no section \"{SECTION}\""))?
        + heading.len();
    let text = &domain[start..];
    let text = &text[..text.find("\n## ").unwrap_or(text.len())];
    let (worked, broken) = text
        .split_once("**What a broken change meets.**")
        .ok_or("the section has no table \"What a broken change meets\"")?;
    let mut steps: Vec<(usize, String)> = Vec::new();
    for line in worked.lines() {
        let number = line
            .strip_prefix("**")
            .and_then(|rest| rest.split_once(". "))
            .and_then(|(number, _)| number.parse::<usize>().ok());
        match (number, steps.last_mut()) {
            (Some(number), _) => steps.push((number, format!("{line}\n"))),
            (None, Some((_, step))) => {
                step.push_str(line);
                step.push('\n');
            }
            (None, None) => {}
        }
    }
    let rows = broken
        .lines()
        .filter(|line| line.starts_with("| ") && !line.starts_with("| The change |"))
        .map(str::to_owned)
        .collect();
    Ok(Section { steps, rows })
}

/// The blocks of `text` fenced as `kind`, each without its fences.
fn fenced(text: &str, kind: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut open: Option<String> = None;
    for line in text.lines() {
        match open.as_mut() {
            Some(block) if line == "```" => {
                blocks.push(std::mem::take(block));
                open = None;
            }
            Some(block) => {
                block.push_str(line);
                block.push('\n');
            }
            None if line == format!("```{kind}") => open = Some(String::new()),
            None => {}
        }
    }
    blocks
}

/// `text` with every run of white space read as one space.
fn spaced(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `trustbelt` in `dir` with these arguments: its exit code and what it printed.
fn trustbelt(dir: &Path, args: &[&str]) -> Result<(Option<i32>, String)> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(dir)
        .args(args)
        .output()?;
    Ok((
        output.status.code(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    ))
}

/// Makes `edits` in `dir`, each on text that holds its `old` exactly once.
fn edit(dir: &Path, edits: &[Edit], at: &str) -> Result<()> {
    for edit in edits {
        let path = dir.join(edit.file);
        let text = std::fs::read_to_string(&path)?;
        assert_eq!(
            text.matches(edit.old).count(),
            1,
            "{at}: {} no longer holds exactly once the text the step changes:\n{}\nbring the \
             section and this test in line with the shop",
            edit.file,
            edit.old
        );
        std::fs::write(&path, text.replacen(edit.old, edit.new, 1))?;
    }
    Ok(())
}

/// The files the worked example starts from, when `files` (each changed file and its text) hold
/// it played to its end, as a reader's copy does once they finish it: each edit undone, the last
/// first. `None` when an edit's `new` is not there exactly once, as in a repository where the
/// example is not played.
fn undone(files: &[(&'static str, String)]) -> Option<Vec<(&'static str, String)>> {
    let mut files = files.to_vec();
    for edit in WORKED.iter().rev().flat_map(|step| step.edits.iter().rev()) {
        let (_, text) = files.iter_mut().find(|(file, _)| *file == edit.file)?;
        if text.matches(edit.new).count() != 1 {
            return None;
        }
        *text = text.replacen(edit.new, edit.old, 1);
    }
    Some(files)
}

/// The changed files of `dir`, each with its text.
fn changed_files(dir: &Path) -> Result<Vec<(&'static str, String)>> {
    CHANGED
        .iter()
        .map(|file| Ok((*file, std::fs::read_to_string(dir.join(file))?)))
        .collect()
}

/// Whether the frame's macros in `dir` are other than those of the repository this test was built
/// from, file by file.
fn macros_changed(dir: &Path) -> Result<bool> {
    let from = copies::repository();
    for crate_ in ["crates/trustbelt-dsl", "crates/trustbelt-macros"] {
        for entry in walkdir::WalkDir::new(from.join(crate_)).sort_by_file_name() {
            let entry = entry?;
            if entry.file_type().is_file() {
                let relative = entry.path().strip_prefix(&from)?;
                if std::fs::read(entry.path())? != std::fs::read(dir.join(relative))? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// The tool in `dir` as the section runs it: the binary this test was built with, or, once the
/// section has changed the frame's macros (a test of `trustbelt-dsl`), the tool built from `dir`
/// as this repository runs it, `cargo run -q -p trustbelt --`, since the binary refuses a
/// workspace whose macros are not its own (the rule `macros`).
fn tool(dir: &Path, args: &[&str]) -> Result<(Option<i32>, String)> {
    if !macros_changed(dir)? {
        return trustbelt(dir, args);
    }
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .current_dir(dir)
        .args(["run", "-q", "-p", "trustbelt", "--"])
        .args(args)
        .output()?;
    Ok((
        output.status.code(),
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
    ))
}

/// One run of the tool in `dir`, held to how it ends and to what the section quotes of it: what
/// it printed.
fn play(dir: &Path, run: &Run, said: &str, at: &str) -> Result<String> {
    if run.writes_document {
        let (code, printed) = tool(dir, &["document", "-p", "shop-domain", "--write"])?;
        assert_eq!(
            code,
            Some(0),
            "{at}: the document is not written:\n{printed}"
        );
    }
    let (code, printed) = tool(dir, run.args)?;
    println!("{at}: trustbelt {}\n{printed}", run.args.join(" "));
    let command = run.args.join(" ");
    assert!(
        !printed.contains("is not installed in"),
        "{at}: this test proves the section's lemma and scenario with the pinned Verus; install \
         it with `trustbelt setup`:\n{printed}"
    );
    match run.ends {
        Ends::Passes => assert!(
            code == Some(0) && printed.contains("check: all 6 gates passed"),
            "{at}: `trustbelt {command}` no longer passes every gate; bring the section in line \
             with what it prints:\n{printed}"
        ),
        Ends::StopsAt(gate) => assert!(
            code == Some(1) && printed.contains(&format!("check: FAILED at {gate}: ")),
            "{at}: `trustbelt {command}` no longer stops at the gate `{gate}`; bring the section \
             in line with what it prints:\n{printed}"
        ),
        Ends::Fails => assert_eq!(
            code,
            Some(1),
            "{at}: `trustbelt {command}` no longer fails:\n{printed}"
        ),
    }
    for quote in run.quoted {
        assert!(
            spaced(said).contains(&spaced(quote)),
            "{at}: the section no longer quotes\n  {quote}\nbring this test in line with it"
        );
        assert!(
            spaced(&printed).contains(&spaced(quote)),
            "{at}: `trustbelt {command}` no longer says\n  {quote}\nbring the section in line with \
             what it prints:\n{printed}"
        );
    }
    Ok(printed)
}

/// Whether a line the tool printed begins a message: an error of the compiler or of Verus, a
/// finding of a rule at a line (`known: example/shop/domain/src/lib.rs:198: ..`), or what the
/// gate `document` says of a document (`document: example/shop/domain/DOMAIN.md is not ..`).
fn is_message(line: &str) -> bool {
    if line.starts_with("error") {
        return !line.starts_with("error: could not compile")
            && !line.starts_with("error: aborting");
    }
    line.split_once(": ").is_some_and(|(rule, rest)| {
        let first = rest.split(' ').next().unwrap_or_default();
        let at_a_line = first.split_once(".rs:").is_some_and(|(_, after)| {
            after
                .split(':')
                .next()
                .is_some_and(|number| number.parse::<usize>().is_ok())
        });
        !rule.is_empty()
            && rule.chars().all(|c| c.is_ascii_lowercase())
            && (at_a_line || first.ends_with(".md"))
    })
}

/// The lines of `after` that are not blank and not in `before`, and those of `before` not in
/// `after`, by the longest sequence of lines the two have in common.
fn lines_changed(before: &str, after: &str) -> (usize, usize) {
    let old: Vec<&str> = before.lines().collect();
    let new: Vec<&str> = after.lines().collect();
    let mut common = vec![vec![0_usize; new.len() + 1]; old.len() + 1];
    for i in (0..old.len()).rev() {
        for j in (0..new.len()).rev() {
            common[i][j] = if old[i] == new[j] {
                common[i + 1][j + 1] + 1
            } else {
                common[i + 1][j].max(common[i][j + 1])
            };
        }
    }
    let (mut i, mut j, mut added, mut removed) = (0, 0, 0, 0);
    while i < old.len() || j < new.len() {
        if i < old.len() && j < new.len() && old[i] == new[j] {
            i += 1;
            j += 1;
        } else if j < new.len() && (i == old.len() || common[i][j + 1] >= common[i + 1][j]) {
            added += usize::from(!new[j].trim().is_empty());
            j += 1;
        } else {
            removed += usize::from(!old[i].trim().is_empty());
            i += 1;
        }
    }
    (added, removed)
}

/// The worked example of `docs/domain.md` plays as written. On a copy of the repository, each
/// step's edits are made in turn and the tool is run, Verus included; every block of Rust the
/// section shows at a step is then in the shop or its model, every line of every block of text
/// it shows is in what the tool printed at that step, the first of them the first message the
/// tool printed, and every quote the test names is in the section and in what was printed. On the finished example, each row of "What a broken change
/// meets" is made, run and undone. A copy that already holds the example played, as a reader's
/// copy does once they finish it, is undone first, and the finished example undone gives the
/// files back as they were, so the whole `trustbelt check` passes there too.
#[test]
fn the_worked_example_plays_as_written() -> Result<()> {
    // A warm copy of its own: it builds the workspace, and the tool once the frame's macros change.
    let copy = copies::warm("worked")?;
    let dir = copy.path();
    let read = section(&std::fs::read_to_string(dir.join("docs/domain.md"))?)?;
    let at = |number: usize| format!("docs/domain.md, \"{SECTION}\", step {number}");

    let mut start = changed_files(dir)?;
    if let Some(before) = undone(&start) {
        start = before;
        for (file, text) in &start {
            std::fs::write(dir.join(file), text)?;
        }
        let (code, printed) = trustbelt(dir, &["document", "-p", "shop-domain", "--write"])?;
        assert_eq!(code, Some(0), "the document is not written:\n{printed}");
    }

    let numbers: Vec<usize> = read.steps.iter().map(|(number, _)| *number).collect();
    let mut played: Vec<usize> = WORKED.iter().map(|step| step.number).collect();
    played.dedup();
    assert_eq!(
        numbers, played,
        "the steps of the section are not the steps this test plays"
    );
    for (number, said) in &read.steps {
        let mut printed = String::new();
        for step in WORKED.iter().filter(|step| step.number == *number) {
            edit(dir, step.edits, &at(*number))?;
            printed.push_str(&play(dir, &step.run, said, &at(*number))?);
        }
        let files = changed_files(dir)?;
        for block in fenced(said, "rust") {
            assert!(
                files.iter().any(|(_, text)| text.contains(&block)),
                "{}: this block of the section is not what the step writes:\n{block}",
                at(*number)
            );
        }
        // The first message the section shows at a step is the first the tool printed there, so
        // that a message the author meets first is not left out.
        if let Some(shown) = fenced(said, "text")
            .first()
            .and_then(|block| block.lines().next().map(str::to_string))
        {
            let first = printed.lines().find(|line| is_message(line));
            assert_eq!(
                first,
                Some(shown.as_str()),
                "{}: the first message the step shows is not the first the tool prints; bring \
                 the section in line with what it prints:\n{printed}",
                at(*number)
            );
        }
        for block in fenced(said, "text") {
            for line in block.lines().filter(|line| *line != "...") {
                assert!(
                    printed.contains(line),
                    "{}: the tool no longer prints\n  {line}\nbring the section in line with \
                     what it prints:\n{printed}",
                    at(*number)
                );
            }
        }
    }

    // On the finished example, as in a reader's copy, this test finds the example played and
    // undoes it, so that the whole `trustbelt check` passes there too.
    let finished = changed_files(dir)?;
    assert!(
        undone(&finished).as_ref() == Some(&start),
        "the finished example is not found played, or undone it is not the repository it was \
         played on: this test would fail on it"
    );

    let measure = std::fs::read_to_string(dir.join("docs/domain.md"))?;
    let row = measure
        .lines()
        .find(|line| line.starts_with("| a command with one event: the worked example"))
        .ok_or("docs/domain.md has no row of the worked example in \"How many lines\"")?;
    let (added, removed) = lines_changed(&start[0].1, &finished[0].1);
    let domain = format!("| {added} ({} new, {removed} changed) |", added - removed);
    let (added, removed) = lines_changed(&start[1].1, &finished[1].1);
    let conformance = format!("| {added} new, {removed} removed or re-laid out |");
    assert!(
        row.contains(&domain) && row.ends_with(&conformance),
        "the lines the worked example writes are no longer what \"How many lines\" counts: \
         {domain} and {conformance}, in\n{row}"
    );

    assert_eq!(
        read.rows.len(),
        BROKEN.len(),
        "the rows of \"What a broken change meets\" are not the rows this test plays"
    );
    for (index, (broken, said)) in BROKEN.iter().zip(&read.rows).enumerate() {
        let at = format!(
            "docs/domain.md, \"What a broken change meets\", row {}",
            index + 1
        );
        assert!(
            spaced(said).contains(&spaced(broken.change)),
            "{at}: the row no longer shows the change `{}`",
            broken.change
        );
        let document = shop_document(dir)?;
        edit(dir, broken.edits, &at)?;
        for run in broken.runs {
            play(dir, run, said, &at)?;
        }
        for (file, text) in &finished {
            std::fs::write(dir.join(file), text)?;
        }
        put_back(dir, &document)?;
    }
    Ok(())
}

/// The files of the shop's document in `dir`: its index and the file of each aggregate in
/// `DOMAIN/`, each with its text.
fn shop_document(dir: &Path) -> Result<Vec<(PathBuf, String)>> {
    let mut files = vec![(
        PathBuf::from(SHOP_DOCUMENT),
        std::fs::read_to_string(dir.join(SHOP_DOCUMENT))?,
    )];
    let aggregates = Path::new(SHOP_DOCUMENT).with_extension("");
    for entry in std::fs::read_dir(dir.join(&aggregates))? {
        let path = aggregates.join(entry?.file_name());
        let text = std::fs::read_to_string(dir.join(&path))?;
        files.push((path, text));
    }
    Ok(files)
}

/// The shop's document put back as `shop_document` read it, a file written since removed.
fn put_back(dir: &Path, document: &[(PathBuf, String)]) -> Result<()> {
    for (path, _) in shop_document(dir)? {
        if !document.iter().any(|(kept, _)| *kept == path) {
            std::fs::remove_file(dir.join(path))?;
        }
    }
    for (path, text) in document {
        std::fs::write(dir.join(path), text)?;
    }
    Ok(())
}

/// `trustbelt new desk`, run at the root of a copy of the repository, writes a domain crate that
/// passes every gate as written, Verus included: the template, its manifest, its place among the
/// members and its document. Run again, it refuses and writes nothing. The copy is of the
/// checkout as it stands, so where a reader already ran `new desk` there, as the start page says,
/// the test takes another name.
#[test]
fn a_new_domain_passes_every_gate() -> Result<()> {
    let copy = copies::warm("shared")?;
    let manifest = copy.path().join("Cargo.toml");
    let (name, context) = [
        ("desk", "Desk"),
        ("front-desk", "FrontDesk"),
        ("help-desk", "HelpDesk"),
    ]
    .into_iter()
    .find(|(name, _)| !copy.path().join(name).exists())
    .ok_or("the checkout holds a desk, a front desk and a help desk")?;
    let package = format!("{name}-domain");
    let (code, printed) = trustbelt(copy.path(), &["new", name])?;
    assert_eq!(code, Some(0), "{printed}");
    let crate_dir = copy.path().join(name).join("domain");
    for file in ["Cargo.toml", "src/lib.rs", "DOMAIN.md", "DOMAIN/item.md"] {
        assert!(crate_dir.join(file).is_file(), "`new` did not write {file}");
    }
    let lib = std::fs::read_to_string(crate_dir.join("src/lib.rs"))?;
    assert!(
        lib.contains(&format!("    {context} {{")) && !lib.contains("__"),
        "the context is not named for `{name}`:\n{lib}"
    );
    let members = std::fs::read_to_string(&manifest)?;
    assert!(members.contains(&format!("\"{name}/domain\"")), "{members}");
    let own = std::fs::read_to_string(crate_dir.join("Cargo.toml"))?;
    assert!(
        own.contains("[package.metadata.verus]\nverify = true"),
        "{own}"
    );

    let (code, printed) = trustbelt(copy.path(), &["check", "-p", &package])?;
    println!("{printed}");
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains("check: all 6 gates passed"), "{printed}");
    assert!(
        printed.contains(&format!("verify: {package}: ")),
        "{printed}"
    );

    let (code, printed) = trustbelt(copy.path(), &["new", name])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains("already stands in this workspace"),
        "{printed}"
    );
    assert_eq!(std::fs::read_to_string(&manifest)?, members);
    Ok(())
}

/// The manifest of an application crate above the shop: proved, of the layer `application`, on
/// `vstd`, the frame and `shop-domain` alone.
const SHOP_APPLICATION_MANIFEST: &str = r#"[package]
name = "shop-application"
version.workspace = true
edition.workspace = true
publish.workspace = true

[dependencies]
vstd.workspace = true
trustbelt-domain.workspace = true
shop-domain = { path = "../domain" }

[package.metadata.verus]
verify = true

[package.metadata.trustbelt]
layer = "application"

[lints]
workspace = true
"#;

/// An application crate above the shop, written by hand inside `verus!` as the frame is: a `Said`
/// of the payment provider, a helper formula, and a step of delivery through the frame's
/// `deliver_next`, with the imports for proofs alone written by hand under `#[cfg(verus_only)]`,
/// one from the frame and one from the domain crate below it.
const SHOP_APPLICATION: &str = r#"//! The shop's application, written by hand above `shop-domain`: what the payment provider says of
//! a payment, and one step of delivering the shop's outbox.

#[cfg(verus_only)]
use shop_domain::Shop;
use shop_domain::{External, OrderId, Payment, RecordPayment, ShopPort, ShopWorking};
use trustbelt_domain::application::{Delivery, Outside, Said, deliver_next};
#[cfg(verus_only)]
use trustbelt_domain::context::BoundedContext;
use trustbelt_domain::store::{ReplyOf, Store, Tries};
#[cfg(verus_only)]
use trustbelt_domain::work::RequestOf;
use vstd::prelude::*;

verus! {

/// What the payment provider says of an attempt to pay an order: the order, and what it answered.
pub struct Paying {
    pub order: OrderId,
    pub payment: Payment,
}

impl<R: ShopPort> Said<ShopWorking<R>> for Paying {
    open spec fn says(&self, routed: External) -> bool {
        routed == External::RecordPayment(self.order, RecordPayment { payment: self.payment })
    }

    open spec fn completes(&self, routed: External) -> bool {
        routed == External::RecordPayment(self.order, RecordPayment { payment: self.payment })
    }

    proof fn completion_says(&self, routed: External) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        *routed == External::RecordPayment(self.order, RecordPayment { payment: self.payment })
    }

    fn unread(&self) -> (routed: External) {
        External::RecordPayment(self.order, RecordPayment { payment: self.payment })
    }

    fn complete(&self, _working: &mut ShopWorking<R>) -> (routed: External) {
        External::RecordPayment(self.order, RecordPayment { payment: self.payment })
    }

    proof fn completions_answer_alike(
        &self,
        first: External,
        second: External,
        request: RequestOf<ShopWorking<R>>,
    ) {
    }
}

/// Whether the shop holds every invariant of its bounded context.
pub open spec fn kept(shop: Shop) -> bool {
    shop.sound()
}

/// One step of delivering the shop's outbox to the outside, as the frame's `deliver_next` does it.
pub fn deliver<R: ShopPort, S: Store<Working = ShopWorking<R>>, O: Outside<ShopWorking<R>>>(
    store: &mut S,
    outside: &mut O,
    tries: Tries,
) -> (delivery: Delivery<ReplyOf<S>>)
    requires
        kept(old(store).context()),
        !old(store).busy(),
    ensures
        kept(final(store).context()),
        !final(store).busy(),
{
    deliver_next(store, outside, tries)
}

} // verus!
"#;

/// An application crate above a domain crate passes every gate, Verus included: its imports are
/// left as written and formatted, the rules of its kind hold, the gate `document` passes it by,
/// and Verus proves it. `document` and `expand` say plainly that it has no blocks.
#[test]
fn an_application_crate_above_the_shop_passes_every_gate() -> Result<()> {
    let copy = copies::warm("shared")?;
    let manifest = copy.path().join("Cargo.toml");
    let members = std::fs::read_to_string(&manifest)?;
    let added = members.replacen(
        "\"example/shop/domain\", ",
        "\"example/shop/domain\", \"example/shop/application\", ",
        1,
    );
    assert_ne!(
        added, members,
        "the root manifest names no `example/shop/domain`"
    );
    std::fs::write(&manifest, added)?;
    let dir = copy.path().join("example/shop/application");
    std::fs::create_dir_all(dir.join("src"))?;
    std::fs::write(dir.join("Cargo.toml"), SHOP_APPLICATION_MANIFEST)?;
    std::fs::write(dir.join("src/lib.rs"), SHOP_APPLICATION)?;

    let (code, printed) = trustbelt(copy.path(), &["check", "-p", "shop-application"])?;
    println!("{printed}");
    assert_eq!(code, Some(0), "{printed}");
    for line in [
        "rules: shop-application (application): 0 findings",
        "document: shop-application: an application crate, written by hand, has no blocks and \
         no document",
        "verify: 1 of 1 crates proved without error",
        "check: all 6 gates passed",
    ] {
        assert!(printed.contains(line), "no `{line}` in\n{printed}");
    }
    assert!(
        printed.contains("verify: shop-application: ") && !printed.contains("0 verified"),
        "{printed}"
    );
    for command in ["document", "expand"] {
        let (code, printed) = trustbelt(copy.path(), &[command, "-p", "shop-application"])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(
            printed.contains(&format!(
                "`shop-application` is an application crate, written by hand inside `verus!`: it \
                 has no blocks, so `{command}` has nothing to read in it"
            )),
            "{printed}"
        );
    }
    Ok(())
}

/// The pins of Verus in the repository's root manifest, as a workspace of one's own pastes them:
/// from `[workspace.metadata.trustbelt.verus]` to the last sha256, without comments.
fn repository_pins() -> Result<String> {
    let root = std::fs::read_to_string(copies::repository().join("Cargo.toml"))?;
    let start = root
        .find("[workspace.metadata.trustbelt.verus]\n")
        .ok_or("the root manifest has no pins of Verus")?;
    let mut pins = String::new();
    let mut in_hashes = false;
    for line in root[start..].lines() {
        if line.starts_with('#') {
            continue;
        }
        if in_hashes && line.is_empty() {
            break;
        }
        in_hashes |= line == "[workspace.metadata.trustbelt.verus.sha256]";
        pins.push_str(line);
        pins.push('\n');
    }
    Ok(pins)
}

/// A workspace of one's own that lacks what a domain crate needs is told what to write, as text
/// to paste, and `new` writes nothing: with no root manifest, the whole of one; with no pins of
/// Verus, those the frame of this release was proved with, the repository's own; and with no
/// lint table, or one that does not declare `cfg(verus_only)`, the smallest that does.
#[test]
fn new_shows_what_a_workspace_of_ones_own_lacks() -> Result<()> {
    let pins = repository_pins()?;
    let lints = "[workspace.lints.rust]\n\
                 unexpected_cfgs = { level = \"warn\", check-cfg = [\"cfg(verus_only)\"] }\n";
    let root = format!("[workspace]\nresolver = \"3\"\nmembers = []\n\n{lints}\n{pins}");
    let cases: [(Option<String>, &str, &str); 4] = [
        (
            None,
            "holds a `Cargo.toml` with `[workspace]`: the tool works in a Cargo workspace",
            &root,
        ),
        (
            Some(format!(
                "[workspace]\nresolver = \"3\"\nmembers = []\n\n{lints}"
            )),
            "has no [workspace.metadata.trustbelt.verus]",
            &pins,
        ),
        (
            Some(format!("[workspace]\nresolver = \"3\"\n\n{pins}")),
            "it has no `[workspace.lints]`",
            lints,
        ),
        (
            Some(format!(
                "[workspace]\nresolver = \"3\"\n\n[workspace.lints.rust]\n\
                 unsafe_code = \"forbid\"\n\n{pins}"
            )),
            "does not declare `cfg(verus_only)`",
            lints,
        ),
    ];
    for (manifest, says, shown) in cases {
        let dir = tempfile::tempdir()?;
        if let Some(manifest) = &manifest {
            std::fs::write(dir.path().join("Cargo.toml"), manifest)?;
        }
        let (code, printed) = trustbelt(dir.path(), &["new", "desk"])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(printed.contains(says), "{printed}");
        assert!(
            printed.contains(&format!("\n\n{shown}")),
            "the message does not show\n{shown}\nin\n{printed}"
        );
        assert!(!dir.path().join("desk").exists(), "`new` wrote a directory");
        if let Some(manifest) = &manifest {
            assert_eq!(
                &std::fs::read_to_string(dir.path().join("Cargo.toml"))?,
                manifest
            );
        }
    }
    Ok(())
}
