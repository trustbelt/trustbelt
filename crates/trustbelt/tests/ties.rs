//! The tool hire, a domain of several bounded contexts each its own crate, tied and joined
//! (`example/hire`, members of the repository's workspace): copied with the frame beside it into
//! a temporary directory, a workspace of an author's, its documents written there, it passes
//! every gate of `trustbelt check`; and each mistake an author makes of a tie or a `joins` there
//! gives the message it must, first. The test needs the pinned Verus from `trustbelt setup`, and
//! reads the repository this crate is developed in, so it is left out of the published package.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// One copy proves at a time: Verus holds gigabytes.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// The repository this crate is developed in.
fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The crates of the tool hire, in the order of its workspace.
const CRATES: [&str; 9] = [
    "hire-values",
    "members",
    "bookings",
    "courses",
    "racks",
    "bookings-tie",
    "courses-tie",
    "hire",
    "hire-application",
];

/// The domain crates of the tool hire, whose documents are written.
const DOMAIN: [&str; 8] = [
    "hire-values",
    "members",
    "bookings",
    "courses",
    "racks",
    "bookings-tie",
    "courses-tie",
    "hire",
];

/// The frame's crates the copy holds as members, as a workspace that holds the frame does.
const FRAME: [&str; 5] = [
    "trustbelt-domain",
    "trustbelt-dsl",
    "trustbelt-macros",
    "trustbelt-application",
    "trustbelt-conformance",
];

/// The root manifest of the copy's workspace, an author's that holds the tool hire: its crates at
/// the root, and the frame under `crates/`, which `copy_hire` adds as members.
const HIRE_WORKSPACE: &str = r#"[workspace]
resolver = "3"
members = ["values", "members", "bookings", "courses", "racks", "bookings-tie", "courses-tie", "hire", "application"]

[workspace.package]
version = "VERSION"
edition = "2024"
publish = false

[workspace.dependencies]
trustbelt-application = { path = "../../crates/trustbelt-application" }
trustbelt-conformance = { path = "../../crates/trustbelt-conformance" }
trustbelt-domain = { path = "../../crates/trustbelt-domain" }
trustbelt-macros = { path = "../../crates/trustbelt-macros" }
vstd = "=0.0.0-2026-11-01-0251"
hire-values = { path = "values" }
members = { path = "members" }
bookings = { path = "bookings" }
courses = { path = "courses" }
racks = { path = "racks" }
bookings-tie = { path = "bookings-tie" }
courses-tie = { path = "courses-tie" }
hire = { path = "hire" }

[workspace.lints.rust]
unsafe_code = "forbid"
warnings = "deny"
unexpected_cfgs = { level = "deny", check-cfg = ["cfg(verus_only)", "cfg(verus_keep_ghost)", "cfg(verus_keep_ghost_body)"] }

[workspace.lints.clippy]
new_without_default = "allow"

[workspace.metadata.trustbelt.verus]
release = "0.2026.11.02.8bf68ee"
toolchain = "1.99.1"
vstd = "0.0.0-2026-11-01-0251"

[workspace.metadata.trustbelt.verus.sha256]
arm64-linux = "bc28850dd5efd1679a4cf4ffd3309921c3523c69fa4757079e5d12d4122d400d"
arm64-macos = "3086974d1afebf8b9f6fee2939b626486a12248c0dab528b9262ea652b863326"
arm64-win = "736715248fd3a3299a837bc41a4d12b8006cec61d443baf542dbf04acdd8a8b6"
x86-linux = "f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c"
x86-macos = "c43dc9bac0a35a7551ffd56c838abe6145b85867b50506200631eccf221acd2e"
x86-win = "221f471d5925c4b55362cbd20a1bb15333338962902c2283b3f2b4d4c8930456"

[profile.dev]
debug = "line-tables-only"

[profile.dev.package."*"]
debug = false
"#;

/// Every file under `from` copied to `to`, but what is built and what `skip` names.
fn copy_tree(from: &Path, to: &Path, skip: &[&str]) -> Result<()> {
    let walk = walkdir::WalkDir::new(from)
        .into_iter()
        .filter_entry(|e| !skip.iter().any(|s| e.file_name() == *s));
    for entry in walk {
        let entry = entry?;
        if !entry.file_type().is_file() {
            continue;
        }
        let relative = entry.path().strip_prefix(from)?;
        let target = to.join(relative);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::copy(entry.path(), &target)?;
    }
    Ok(())
}

/// The tool hire in `to`, a workspace that holds the frame: the example's crates at its root, the
/// frame's crates under `crates/` as members (without their tests and their dev-dependencies, which
/// name the repository's other examples), and the examples whose files the frame's own unit tests
/// read under `example/`.
fn copy_hire(to: &Path) -> Result<()> {
    let repository = repository();
    copy_tree(
        &repository.join("example/hire"),
        to,
        &["target", "DOMAIN.md", "DOMAIN"],
    )?;
    for frame in FRAME {
        copy_tree(
            &repository.join("crates").join(frame),
            &to.join("crates").join(frame),
            &["target", "tests"],
        )?;
        let manifest = to.join("crates").join(frame).join("Cargo.toml");
        let text = std::fs::read_to_string(&manifest)?;
        let kept: Vec<&str> = match text.split_once("\n[dev-dependencies]\n") {
            Some((before, after)) => {
                let rest = after.split_once("\n[").map_or("", |(_, rest)| rest);
                vec![before, "\n[", rest]
            }
            None => vec![text.as_str()],
        };
        std::fs::write(&manifest, kept.concat())?;
    }
    for example in ["shop", "grammar", "pair", "lender", "hire"] {
        copy_tree(
            &repository.join("example").join(example),
            &to.join("example").join(example),
            &["target"],
        )?;
    }
    std::fs::copy(repository.join("Cargo.lock"), to.join("Cargo.lock"))?;
    std::fs::copy(
        repository.join("rust-toolchain.toml"),
        to.join("rust-toolchain.toml"),
    )?;
    let version = env!("CARGO_PKG_VERSION");
    let manifest = to.join("Cargo.toml");
    let text = HIRE_WORKSPACE
        .replace("VERSION", version)
        .replace("\"../../crates/", "\"crates/")
        .replace(
            "members = [\"values\",",
            "members = [\"crates/trustbelt-domain\", \"crates/trustbelt-dsl\", \
             \"crates/trustbelt-macros\", \"crates/trustbelt-application\", \
             \"crates/trustbelt-conformance\", \"values\",",
        )
        .replace(
            "edition = \"2024\"\npublish = false",
            "edition = \"2024\"\nrepository = \"https://github.com/trustbelt/trustbelt\"\n\
             license = \"Apache-2.0\"\npublish = false",
        )
        .replace(
            "trustbelt-domain = { path = \"crates/trustbelt-domain\" }",
            &format!(
                "trustbelt-domain = {{ path = \"crates/trustbelt-domain\", version = \
                 \"={version}\" }}\ntrustbelt-dsl = {{ path = \"crates/trustbelt-dsl\", version = \
                 \"={version}\" }}"
            ),
        )
        .replace(
            "trustbelt-application = { path = \"crates/trustbelt-application\" }",
            &format!(
                "trustbelt-application = {{ path = \"crates/trustbelt-application\", version = \
                 \"={version}\" }}"
            ),
        );
    std::fs::write(manifest, text)?;
    Ok(())
}

/// `trustbelt` in `dir` with these arguments: what it printed, its standard output first, and
/// whether it succeeded.
fn trustbelt(dir: &Path, args: &[&str]) -> Result<(String, bool)> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(dir)
        .args(args)
        .output()?;
    Ok((
        format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
        output.status.success(),
    ))
}

/// `cargo build -p <crate>` in `dir`: what it printed.
fn build(dir: &Path, package: &str) -> Result<String> {
    let output = Command::new(env!("CARGO"))
        .current_dir(dir)
        .args(["build", "-q", "-p", package])
        .output()?;
    Ok(String::from_utf8_lossy(&output.stderr).into_owned())
}

/// The documents of the copy's domain crates, written in the copy.
fn documents(dir: &Path) -> Result<()> {
    for package in DOMAIN {
        let (said, ok) = trustbelt(dir, &["document", "-p", package, "--write"])?;
        assert!(ok, "the document of {package} was not written: {said}");
    }
    Ok(())
}

/// The first message of what was printed: the first line that begins `error`, or the first
/// finding of a rule, `<rule>: <file>.rs:<line>: ..`.
fn first_error(said: &str) -> String {
    let finding = |line: &str| {
        line.split_once(": ").is_some_and(|(rule, rest)| {
            rule.chars().all(|c| c.is_ascii_lowercase())
                && rest
                    .split_once(": ")
                    .is_some_and(|(at, _)| at.contains(".rs:"))
        })
    };
    said.lines()
        .find(|line| line.starts_with("error") || finding(line))
        .unwrap_or("")
        .to_string()
}

#[test]
fn the_tool_hire_passes_every_gate_in_a_copy() -> Result<()> {
    let _alone = ONE_AT_A_TIME.lock();
    let dir = tempfile::tempdir()?;
    copy_hire(dir.path())?;
    // A helper formula by hand in the joined crate, which a theorem says what it says through:
    // the document prints it with its body.
    let joined = dir.path().join("hire/src/lib.rs");
    let text = std::fs::read_to_string(&joined)?;
    let helper = "/// Whether the member of a booking collected is rewarded, in the whole.\npub open spec \
                  fn spec_collected_is_rewarded(whole: Hire, booking: BookingId) -> bool {\n    \
                  whole.left.bookings[booking] is Collected ==> whole.right.right.right.members[\
                  whole.left.bookings[booking]->Collected_0.member] is Rewarded\n}\n\n} // verus!";
    let ensures = "    ensures\n        whole.right.right.right.members.contains_key(\n";
    assert_eq!(text.matches("} // verus!").count(), 1, "{text}");
    assert_eq!(text.matches(ensures).count(), 1, "{text}");
    let text = text.replacen("} // verus!", helper, 1).replacen(
        ensures,
        "    ensures\n        spec_collected_is_rewarded(whole, booking),\n        \
         whole.right.right.right.members.contains_key(\n",
        1,
    );
    std::fs::write(&joined, text)?;
    let (said, formatted) = trustbelt(dir.path(), &["fmt"])?;
    assert!(formatted, "{said}");
    documents(dir.path())?;
    // The document of the whole prints each theorem by its statement, as written, and each
    // helper formula of the crate by its body.
    let whole = std::fs::read_to_string(dir.path().join("hire/DOMAIN.md"))?;
    for part in [
        "        spec_collected_is_rewarded(whole, booking),",
        "## The helper formulas",
        "### `spec_collected_is_rewarded`",
        "Whether the member of a booking collected is rewarded, in the whole.",
        "pub open spec fn spec_collected_is_rewarded(whole: Hire, booking: BookingId) -> bool {",
        "### `lemma_a_member_collecting_on_a_seat_is_rewarded_and_joined`",
        "What the two ties say together of the whole",
        "        whole.right.left.seats[seat] is Taken,",
        "        whole.right.right.right.members[whole.left.bookings[booking]->Collected_0.member] is Rewarded,",
        "### `lemma_every_history_rewards_whoever_collected`",
    ] {
        assert!(
            whole.contains(part),
            "`{part}` is not in the document of the whole:\n{whole}"
        );
    }
    let mut args = vec!["check"];
    for package in CRATES {
        args.extend(["-p", package]);
    }
    let (said, ok) = trustbelt(dir.path(), &args)?;
    assert!(ok && said.contains("check: all 6 gates passed"), "{said}");
    for package in DOMAIN.iter().filter(|p| **p != "hire-values") {
        assert!(
            said.lines()
                .any(|line| line.starts_with(&format!("verify: {package}: "))
                    && line.contains(" verified, 0 errors")),
            "{package} was not proved: {said}"
        );
    }
    Ok(())
}

/// A mistake an author makes in the crates of the tool hire: what is replaced by what in which
/// file, the files added (a crate of its own among them), the crate whose build or proof gives the
/// message, whether `trustbelt verify` gives it (the rules, then Verus) or the compiler, and the
/// message.
struct Mistake {
    what: &'static str,
    edits: &'static [(&'static str, &'static str, &'static str)],
    added: &'static [(&'static str, &'static str)],
    package: &'static str,
    proved: bool,
    first: &'static str,
    /// What else the tool or the compiler must say, anywhere in what it printed.
    also: &'static [&'static str],
}

/// A crate of a second tie of the bookings, to the racks: its manifest.
const SECOND_TIE_MANIFEST: &str = "[package]\nname = \"bookings-racks\"\ndescription = \"A second tie of the bookings\"\nversion.workspace = true\nedition.workspace = true\npublish.workspace = true\n\n[dependencies]\nvstd.workspace = true\ntrustbelt-domain.workspace = true\ntrustbelt-macros.workspace = true\nhire-values.workspace = true\nbookings.workspace = true\nracks.workspace = true\n\n[package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n";

/// Its one file: a tie that states the fact of `Ask` weaker than the tie of the bookings does.
const SECOND_TIE: &str = "//! A second tie of the bookings.\n\nuse bookings::Bookings;\nuse hire_values::Membership;\nuse racks::Racks;\nuse trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What ties the bookings to the racks.\n    tie of Bookings to Racks;\n\n    facts {\n        /// Whether the member asking joined, as the command says.\n        Ask(id): command.membership == Membership::Member;\n    }\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}\n";

/// The second tie of the bookings, wrapped in `verus! { .. }`, as a reviewer smuggled it past
/// a run with `-p`.
const SECOND_TIE_WRAPPED: &str = "//! A second tie of the bookings.\n\nuse bookings::Bookings;\nuse hire_values::Membership;\nuse racks::Racks;\nuse trustbelt_macros::bounded_context;\n\nvstd::prelude::verus! {\nbounded_context! {\n    /// What ties the bookings to the racks.\n    tie of Bookings to Racks;\n\n    facts {\n        /// Whether the member asking joined, as the command says.\n        Ask(id): command.membership == Membership::Member;\n    }\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}\n}\n";

/// A reviewer's attack: the bookings, whose fact a tie states, carried out alone with `carry`,
/// and executed by a store of the application's own over them alone.
const LONE: &str = "//! Reviewer: a context with a fact a tie states, driven alone.\nuse bookings::{Ask, BookingsInMemory, BookingsWorking};\nuse hire_values::{BookingId, MemberId, Membership};\nuse trustbelt_application::store::{\n    CommandId, Conflict, Decided, DecidedOf, Opened, OutgoingOf, Place, ReceiptOf, Store, Tries, execute,\n};\nuse trustbelt_domain::context::Routed;\nuse trustbelt_domain::work::{Held, Over, Work, Working, carry};\n\ntype W = BookingsWorking<BookingsInMemory>;\n\nfn untrue() -> bookings::External {\n    // Member 9 was never enrolled anywhere.\n    bookings::External::Ask(BookingId(1), Ask { member: MemberId(9), membership: Membership::Member })\n}\n\npub fn carried_alone_through_held_and_carry() {\n    let mut working = W::over(<W as Held>::initial());\n    assert!(working.checks(&untrue()));\n    let work = carry(&mut working, &Routed::External(untrue())).expect(\"carried\");\n    println!(\"carry alone: {:?}\", work.happened);\n    let port = working.written();\n    println!(\"stored alone: {:?}\", port.bookings.get(&BookingId(1)));\n}\n\n/// A store of the application's own over the lone context: what a store over a database is.\nstruct Lone {\n    held: BookingsInMemory,\n}\n\nimpl Store for Lone {\n    type Working = W;\n    fn replied(&mut self, _: CommandId) -> Option<ReceiptOf<W>> { None }\n    fn open(&mut self, _: CommandId) -> Opened<W, ReceiptOf<W>> { Opened::Working(W::over(<W as Held>::copied(&self.held))) }\n    fn abandon(&mut self, _: W) {}\n    fn reject(&mut self, _: CommandId, _: &bookings::Actor, _: &bookings::External, _: W, _: &DecidedOf<W>) -> Result<(), Conflict> { Ok(()) }\n    fn commit(&mut self, _: CommandId, _: &bookings::Actor, _: &bookings::External, working: W, _: Work<bookings::Bookings>, _: &DecidedOf<W>) -> Result<(), Conflict> {\n        self.held = working.written();\n        Ok(())\n    }\n    fn entry(&mut self, _: Place) -> Option<OutgoingOf<W>> { None }\n    fn undelivered(&mut self) -> Option<Place> { None }\n    fn deliver(&mut self, _: Place) {}\n}\n\npub fn executed_alone_through_a_store_of_the_applications_own() {\n    let mut store = Lone { held: <W as Held>::initial() };\n    let asked = execute(&mut store, CommandId::Sent(1), &bookings::Actor::Customer(MemberId(9)), &untrue(), Tries { count: 1 });\n    println!(\"execute alone: {asked:?}\");\n    assert_eq!(asked, Ok(Decided::Happened { awaited: None }));\n    println!(\"stored: {:?}\", store.held.bookings.get(&BookingId(1)));\n}\n";

/// The reviewer's pair: the bookings, whose fact of `Ask` a tie states, beside the racks, which
/// nothing ties, as a pair of the application's own with `Untied`.
const UNTIED_PAIR: &str = "//! Reviewer: a tied context driven through a pair of the application's own choosing.\nuse bookings::{Ask, BookingsInMemory, BookingsWorking};\nuse hire_values::{BookingId, MemberId, Membership};\nuse racks::{RacksInMemory, RacksWorking};\nuse trustbelt_application::memory::Memory;\nuse trustbelt_application::store::{CommandId, Tries, execute};\nuse trustbelt_domain::both::{Either, Untied};\nuse trustbelt_domain::pair::BothWorking;\n\ntype W = BookingsWorking<BookingsInMemory>;\ntype Mine = BothWorking<W, RacksWorking<RacksInMemory>, Untied>;\n\nfn untrue() -> bookings::External {\n    bookings::External::Ask(BookingId(1), Ask { member: MemberId(9), membership: Membership::Member })\n}\n\npub fn through_a_pair_of_the_applications_own_with_untied() {\n    let mut store: Memory<Mine> = Memory::new();\n    let asked = execute(&mut store, CommandId::Sent(1), &Either::Left(bookings::Actor::Customer(MemberId(9))), &Either::Left(untrue()), Tries { count: 1 });\n    println!(\"{asked:?}\");\n}\n";

/// The same pair turned: the tied context on the right, where nothing could tie it.
const TURNED_PAIR: &str = "//! Reviewer: the racks beside the bookings, the tied context on the right.\nuse bookings::{Ask, BookingsInMemory, BookingsWorking};\nuse hire_values::{BookingId, MemberId, Membership};\nuse racks::{RacksInMemory, RacksWorking};\nuse trustbelt_application::memory::Memory;\nuse trustbelt_application::store::{CommandId, Tries, execute};\nuse trustbelt_domain::both::{Either, Untied};\nuse trustbelt_domain::pair::BothWorking;\n\ntype W = BookingsWorking<BookingsInMemory>;\ntype Turned = BothWorking<RacksWorking<RacksInMemory>, W, Untied>;\n\nfn untrue() -> bookings::External {\n    bookings::External::Ask(BookingId(1), Ask { member: MemberId(9), membership: Membership::Member })\n}\n\npub fn through_a_pair_with_the_tied_context_on_the_right() {\n    let mut store: Memory<Turned> = Memory::new();\n    let asked = execute(&mut store, CommandId::Sent(1), &Either::Right(bookings::Actor::Customer(MemberId(9))), &Either::Right(untrue()), Tries { count: 1 });\n    println!(\"{asked:?}\");\n}\n";

/// The tie of the bookings, which reads the members, set beside the racks.
const WRONG_SIDES: &str = "//! A real tie with the wrong sides: the tie of the bookings beside the racks.\nuse bookings::{BookingsInMemory, BookingsWorking};\nuse bookings_tie::BookingsTie;\nuse racks::{RacksInMemory, RacksWorking};\nuse trustbelt_application::memory::Memory;\nuse trustbelt_domain::both::Last;\nuse trustbelt_domain::pair::BothWorking;\n\ntype Wrong = BothWorking<BookingsWorking<BookingsInMemory>, RacksWorking<RacksInMemory>, BookingsTie<Last>>;\n\npub fn the_tie_of_the_bookings_beside_the_racks() {\n    let store: Memory<Wrong> = Memory::new();\n    let _ = store;\n}\n";

/// A crate that hands the bookings on: its manifest, a plain crate.
const RELAY_MANIFEST: &str = "[package]\nname = \"relay\"\ndescription = \"Hands the bookings on\"\nversion.workspace = true\nedition.workspace = true\npublish.workspace = true\n\n[dependencies]\nbookings.workspace = true\n\n[lints]\nworkspace = true\n";

/// A crate of a tie of the members, to the racks: its manifest.
const MEMBERS_TIE_MANIFEST: &str = "[package]\nname = \"members-tie\"\ndescription = \"A tie of the members\"\nversion.workspace = true\nedition.workspace = true\npublish.workspace = true\n\n[dependencies]\nvstd.workspace = true\ntrustbelt-domain.workspace = true\ntrustbelt-macros.workspace = true\nmembers.workspace = true\nracks.workspace = true\n\n[package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n";

/// Its one file: a tie of the members to the racks that states nothing yet.
const MEMBERS_TIE: &str = "//! A tie of the members.\n\nuse members::Members;\nuse racks::Racks;\nuse trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What ties the members to the racks.\n    tie of Members to Racks;\n\n    facts: none,\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}\n";

const MISTAKES: &[Mistake] = &[
    Mistake {
        what: "a tie taken through a module of the joined crate",
        edits: &[
            (
                "hire/src/lib.rs",
                "use bookings_tie::BookingsTie;",
                "use crate::relay::BookingsTie;",
            ),
            (
                "hire/src/lib.rs",
                "use vstd::prelude::*;",
                "use vstd::prelude::*;\n\nmod relay;",
            ),
        ],
        added: &[(
            "hire/src/relay.rs",
            "//! Where the tie of the bookings comes from.\n\npub use bookings_tie::BookingsTie;\n",
        )],
        package: "hire",
        proved: true,
        first: "`Hire`: `BookingsTie` is imported through `crate::relay`: a `joins` imports each context and tie it names directly from the crate that declares it, `use bookings_tie::BookingsTie;`",
        also: &[],
    },
    Mistake {
        what: "a context taken through another crate",
        edits: &[
            (
                "Cargo.toml",
                "\"hire\", \"application\"]",
                "\"hire\", \"application\", \"relay\"]",
            ),
            (
                "hire/Cargo.toml",
                "bookings-tie.workspace = true",
                "bookings-tie.workspace = true\nrelay = { path = \"../relay\" }",
            ),
            (
                "hire/src/lib.rs",
                "use bookings::Bookings;",
                "use relay::Bookings;",
            ),
        ],
        added: &[
            ("relay/Cargo.toml", RELAY_MANIFEST),
            (
                "relay/src/lib.rs",
                "//! Where the bookings come from.\n\npub use bookings::Bookings;\n",
            ),
        ],
        package: "hire",
        proved: true,
        first: "`Hire` takes `Bookings` from the crate `relay`, and the context `Bookings` is the one of the crate `bookings` at",
        also: &[
            "a `joins` imports each context and tie it names directly from the crate that declares it, `use bookings::Bookings;`",
        ],
    },
    Mistake {
        what: "a second tie wrapped in `verus!`, taken through a module of the joined crate, with `-p`",
        edits: &[
            (
                "Cargo.toml",
                "\"hire\", \"application\"]",
                "\"hire\", \"application\", \"bookings-racks\"]",
            ),
            (
                "hire/src/lib.rs",
                "use bookings_tie::BookingsTie;",
                "use crate::relay::BookingsTie;",
            ),
            (
                "hire/src/lib.rs",
                "use vstd::prelude::*;",
                "use vstd::prelude::*;\n\nmod relay;",
            ),
            (
                "hire/Cargo.toml",
                "bookings-tie.workspace = true",
                "bookings-tie.workspace = true\nbookings-racks = { path = \"../bookings-racks\" }",
            ),
        ],
        added: &[
            ("bookings-racks/Cargo.toml", SECOND_TIE_MANIFEST),
            ("bookings-racks/src/lib.rs", SECOND_TIE_WRAPPED),
            (
                "hire/src/relay.rs",
                "//! Where the tie of the bookings comes from.\n\npub use bookings_racks::BookingsTie;\n",
            ),
        ],
        package: "hire",
        proved: true,
        first: "`Bookings` has two ties, `BookingsTie` of the crate `bookings-",
        also: &[],
    },
    Mistake {
        what: "a row of the tie that names no event of its command",
        edits: &[(
            "bookings-tie/src/lib.rs",
            "Collect::Collected { member } => now Reward(member);",
            "Collect::Colected { member } => now Reward(member);",
        )],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "known: bookings-tie/src/lib.rs:27: the row `Collect::Colected` of the tie names `Colected`, and `Collect` has no event `Colected`",
        also: &[],
    },
    Mistake {
        what: "a fact of the tie that names no state of the other context's aggregate",
        edits: &[(
            "bookings-tie/src/lib.rs",
            "            Some(Joined) | Some(Rewarded) => true,",
            "            Some(Joind) | Some(Rewarded) => true,",
        )],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "the fact of `Ask` in the tie names `Joind`, and `Member` has no state `Joind`",
        also: &[],
    },
    Mistake {
        what: "a proof of the tie that is no lemma of its crate",
        edits: &[(
            "bookings-tie/src/lib.rs",
            "    proofs: none,",
            "    proofs {\n        Collect proved by lemma_nowhere;\n    }",
        )],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "`Collect proved by lemma_nowhere` names `lemma_nowhere`, which is no `proof fn` written by hand in this crate",
        also: &[],
    },
    Mistake {
        what: "a theorem of the whole that is no lemma of its crate",
        edits: &[(
            "hire/src/lib.rs",
            "        lemma_every_history_rewards_whoever_collected,\n    }",
            "        lemma_every_history_rewards_whoever_collected,\n        lemma_nowhere,\n    }",
        )],
        added: &[],
        package: "hire",
        proved: true,
        first: "`theorems` names `lemma_nowhere`, which is no `proof fn` written by hand in this crate",
        also: &[],
    },
    Mistake {
        what: "a scenario of the whole",
        edits: &[(
            "hire/src/lib.rs",
            "\nverus! {\n",
            "\nscenario! {\n    /// Member one joins, in the whole.\n    a_member_joins_the_whole {\n        given:   initial,\n        when:    Staff(StaffId(2)) sends Join(MemberId(1)) { by: StaffId(2) },\n        then:    Hire { .. },\n        events:  [],\n        outside: [],\n        reply:   Done,\n    }\n}\n\nverus! {\n",
        )],
        added: &[],
        package: "hire",
        proved: true,
        first: "a `scenario!` is an example of one bounded context, and this crate joins several into `Hire`",
        also: &[],
    },
    Mistake {
        what: "a context with a fact a tie states, joined last and untied",
        edits: &[
            (
                "hire/src/lib.rs",
                "        Bookings tied by BookingsTie,\n        Courses tied by CoursesTie,\n        Racks untied,\n        Members,",
                "        Courses tied by CoursesTie,\n        Racks untied,\n        Members untied,\n        Bookings,",
            ),
            ("hire/src/lib.rs", "use bookings_tie::BookingsTie;\n", ""),
            ("hire/Cargo.toml", "bookings-tie.workspace = true\n", ""),
        ],
        added: &[],
        package: "hire",
        proved: true,
        first: "`Bookings` is not tied in `Hire`, and its command `Ask` says a tie states its fact (`facts: tied`): the last context has nothing after it to be tied to",
        also: &[],
    },
    Mistake {
        what: "a context with a tie, joined last",
        edits: &[
            (
                "Cargo.toml",
                "\"courses-tie\", \"hire\"",
                "\"courses-tie\", \"members-tie\", \"hire\"",
            ),
            (
                "Cargo.toml",
                "members = { path = \"members\" }",
                "members = { path = \"members\" }\nmembers-tie = { path = \"members-tie\" }",
            ),
        ],
        added: &[
            ("members-tie/Cargo.toml", MEMBERS_TIE_MANIFEST),
            ("members-tie/src/lib.rs", MEMBERS_TIE),
        ],
        package: "hire",
        proved: true,
        first: "`Members` is not tied in `Hire`, and the tie of `Members` stands at members-tie/src/lib.rs",
        also: &[],
    },
    Mistake {
        what: "a second tie of a context, which the joined context takes",
        edits: &[
            (
                "Cargo.toml",
                "\"courses-tie\", \"hire\"",
                "\"courses-tie\", \"bookings-racks\", \"hire\"",
            ),
            (
                "Cargo.toml",
                "members = { path = \"members\" }",
                "members = { path = \"members\" }\nbookings-racks = { path = \"bookings-racks\" }",
            ),
            (
                "hire/Cargo.toml",
                "bookings-tie.workspace = true\n",
                "bookings-tie.workspace = true\nbookings-racks.workspace = true\n",
            ),
            (
                "hire/src/lib.rs",
                "use bookings_tie::BookingsTie;",
                "use bookings_racks::BookingsTie;",
            ),
        ],
        added: &[
            ("bookings-racks/Cargo.toml", SECOND_TIE_MANIFEST),
            ("bookings-racks/src/lib.rs", SECOND_TIE),
        ],
        package: "hire",
        proved: true,
        first: "`Bookings` has two ties, `BookingsTie` of the crate `bookings-",
        also: &[],
    },
    Mistake {
        what: "a context with a fact a tie states, driven alone: carried, and executed by a store of the application's own",
        edits: &[(
            "application/src/lib.rs",
            "/// The tool hire's working set over the ports that hold each context in memory.",
            "pub mod lone;\n\n/// The tool hire's working set over the ports that hold each context in memory.",
        )],
        added: &[("application/src/lone.rs", LONE)],
        package: "hire-application",
        proved: false,
        first: "is not a whole bounded context that a store drives alone",
        also: &[],
    },
    Mistake {
        what: "a tied context beside an untied one, in a pair of the application's own with `Untied`",
        edits: &[(
            "application/src/lib.rs",
            "/// The tool hire's working set over the ports that hold each context in memory.",
            "pub mod mine;\n\n/// The tool hire's working set over the ports that hold each context in memory.",
        )],
        added: &[("application/src/mine.rs", UNTIED_PAIR)],
        package: "hire-application",
        proved: false,
        first: "`bookings::BookingsWorking<BookingsInMemory>` is not a whole bounded context that a store drives alone",
        also: &[
            "required for `Untied` to implement `Knit<bookings::BookingsWorking<BookingsInMemory>, RacksWorking<RacksInMemory>>`",
            "beside them in a pair with its own tie, never `Untied` and never on the right of a pair",
        ],
    },
    Mistake {
        what: "a tied context on the right of a pair of the application's own",
        edits: &[(
            "application/src/lib.rs",
            "/// The tool hire's working set over the ports that hold each context in memory.",
            "pub mod turned;\n\n/// The tool hire's working set over the ports that hold each context in memory.",
        )],
        added: &[("application/src/turned.rs", TURNED_PAIR)],
        package: "hire-application",
        proved: false,
        first: "`bookings::BookingsWorking<BookingsInMemory>` is not a whole bounded context that a store drives alone",
        also: &[
            "required for `BothWorking<RacksWorking<RacksInMemory>, bookings::BookingsWorking<BookingsInMemory>, Untied>` to implement `Whole`",
            "beside them in a pair with its own tie, never `Untied` and never on the right of a pair",
        ],
    },
    Mistake {
        what: "a real tie with the wrong sides, in a pair of the application's own",
        edits: &[
            (
                "application/src/lib.rs",
                "/// The tool hire's working set over the ports that hold each context in memory.",
                "pub mod wrong;\n\n/// The tool hire's working set over the ports that hold each context in memory.",
            ),
            (
                "application/Cargo.toml",
                "bookings.workspace = true\n",
                "bookings.workspace = true\nbookings-tie.workspace = true\n",
            ),
        ],
        added: &[("application/src/wrong.rs", WRONG_SIDES)],
        package: "hire-application",
        proved: false,
        first: "<Last as Locates<RacksWorking<RacksInMemory>>>::Found ==",
        also: &[
            "the tie's locator `Last` does not find",
            "a tie stands in a pair only beside the contexts it names after `to`",
        ],
    },
    Mistake {
        what: "a fact left out",
        edits: &[(
            "bookings-tie/src/lib.rs",
            "    facts {\n        /// Whether the member asking joined, as the command says: the fact reads one member by\n        /// their key.\n        Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n    }",
            "    facts: none,",
        )],
        added: &[],
        package: "bookings-tie",
        proved: false,
        first: "`Ask` of `Bookings` says that a tie states its fact (`facts: tied`), and this tie states none",
        also: &[],
    },
    Mistake {
        what: "a table not opened",
        edits: &[(
            "members/src/lib.rs",
            "        tables: members,",
            "        tables: none,",
        )],
        added: &[],
        package: "bookings-tie",
        proved: false,
        first: "`members` is a table of `Members` that it does not open",
        also: &[],
    },
    Mistake {
        what: "contexts joined in the wrong order",
        edits: &[(
            "hire/src/lib.rs",
            "        Courses tied by CoursesTie,\n        Racks untied,\n        Members,",
            "        Members untied,\n        Courses tied by CoursesTie,\n        Racks,",
        )],
        added: &[],
        package: "hire",
        proved: false,
        first: "`CoursesTie` ties `Courses` to `Members`, which stands before it in `Hire`",
        also: &[],
    },
    Mistake {
        what: "a tie left out",
        edits: &[(
            "hire/src/lib.rs",
            "        Bookings tied by BookingsTie,",
            "        Bookings untied,",
        )],
        added: &[],
        package: "hire",
        proved: false,
        first: "`Bookings` is `untied`, and its command `Ask` says a tie states its fact",
        also: &[],
    },
    Mistake {
        what: "nothing issued",
        edits: &[(
            "bookings-tie/src/lib.rs",
            "    policies {\n        Booking(id) {\n            Collect::Collected { member } => now Reward(member);\n        }\n    }",
            "    policies: none,",
        )],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "`Members` opens the entry `Reward`, and no tie issues it",
        also: &[],
    },
    Mistake {
        what: "an entry not admitted where it is issued",
        edits: &[(
            "members/src/lib.rs",
            "            /// Rewards a member who joined.\n            Reward(id) where match members.get(id) {\n                Some(Joined) | Some(Rewarded) => true,\n                Some(NotJoined) | None => false,\n            };",
            "            /// Rewards a member who joined.\n            Reward(id) where match members.get(id) {\n                Some(Joined) => true,\n                Some(Rewarded) | Some(NotJoined) | None => false,\n            };",
        )],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "the entry `Reward` is not shown admitted where `Collect::Collected` issues it",
        also: &[],
    },
    Mistake {
        what: "an invariant across broken by a command of the other context",
        edits: &[
            (
                "members/src/lib.rs",
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,",
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,\n        Rewarded(before) => Joined(after): after.by == before.by,",
            ),
            // The new event builds a joined member in code, so the plain build imports it too:
            // the rules of `members`, which the tie rests on, are read under `-p bookings-tie`.
            (
                "members/src/rewards.rs",
                "#[cfg(verus_only)]\nuse crate::JoinedMember;\nuse crate::{Member, MemberEvent, RewardedMember};",
                "use crate::{JoinedMember, Member, MemberEvent, RewardedMember};",
            ),
            (
                "members/src/rewards.rs",
                "        Rewarded => nothing,\n    }\n\n    examples {\n        Certified: given Joined { by: StaffId(2) }, when Certify;",
                "        Rewarded => Recertified,\n    }\n\n    examples {\n        Certified: given Joined { by: StaffId(2) }, when Certify;\n        Recertified: given Rewarded { by: StaffId(2) }, when Certify;",
            ),
            (
                "members/src/rewards.rs",
                "        Certified: Joined(member) => Rewarded { by: member.by },\n    }",
                "        Certified: Joined(member) => Rewarded { by: member.by },\n        /// The member was rewarded before, and stands joined again.\n        Recertified: Rewarded(member) => Joined { by: member.by },\n    }",
            ),
            (
                "members/src/rewards.rs",
                "            Certify::Certified => nothing;",
                "            Certify::Certified => nothing;\n            Certify::Recertified => nothing;",
            ),
        ],
        added: &[],
        package: "bookings-tie",
        proved: true,
        first: "the invariant across `collected_are_rewarded` is not kept by `Members::Certify`",
        also: &[],
    },
    Mistake {
        what: "a context refused that keeps the invariant",
        edits: &[
            (
                "courses-tie/src/lib.rs",
                "refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, rest: empty },",
                "refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, members: { MemberId(1) => Member::Joined { by: StaffId(2) } }, rest: empty },",
            ),
            (
                "courses-tie/src/lib.rs",
                "#[cfg(verus_only)]\nuse hire_values::{MemberId, SeatId};",
                "#[cfg(verus_only)]\nuse hire_values::{MemberId, SeatId, StaffId};",
            ),
        ],
        added: &[],
        package: "courses-tie",
        proved: true,
        first: "the contexts written after `refuses` keep `seats_are_taken_by_members`",
        also: &[],
    },
];

#[test]
fn each_mistake_of_a_tie_or_a_joins_gives_its_message_first() -> Result<()> {
    let _alone = ONE_AT_A_TIME.lock();
    let dir = tempfile::tempdir()?;
    copy_hire(dir.path())?;
    let mut failed = Vec::new();
    for mistake in MISTAKES {
        let mut before: Vec<(PathBuf, String)> = Vec::new();
        for (file, from, to) in mistake.edits {
            let path = dir.path().join(file);
            if !before.iter().any(|(p, _)| *p == path) {
                before.push((path.clone(), std::fs::read_to_string(&path)?));
            }
            let text = std::fs::read_to_string(&path)?;
            assert!(
                text.contains(from),
                "{}: `{from}` is not in {file}",
                mistake.what
            );
            std::fs::write(&path, text.replacen(from, to, 1))?;
        }
        let mut new_dirs: Vec<PathBuf> = Vec::new();
        for (file, text) in mistake.added {
            let top = dir.path().join(file.split('/').next().unwrap_or(file));
            if !top.exists() {
                new_dirs.push(top);
            }
            let path = dir.path().join(file);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent)?;
            }
            std::fs::write(&path, text)?;
        }
        let said = if mistake.proved {
            trustbelt(dir.path(), &["verify", "-p", mistake.package])?.0
        } else {
            build(dir.path(), mistake.package)?
        };
        for (path, text) in &before {
            std::fs::write(path, text)?;
        }
        for (file, _) in mistake.added {
            let path = dir.path().join(file);
            if path.exists() {
                std::fs::remove_file(&path)?;
            }
        }
        for top in new_dirs {
            if top.exists() {
                std::fs::remove_dir_all(&top)?;
            }
        }
        let first = first_error(&said);
        if !first.contains(mistake.first) {
            failed.push(format!(
                "{}: the first message is `{first}`, not `{}`\n{said}",
                mistake.what, mistake.first
            ));
        }
        for also in mistake.also {
            if !said.contains(also) {
                failed.push(format!(
                    "{}: nothing printed says `{also}`\n{said}",
                    mistake.what
                ));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
    Ok(())
}
