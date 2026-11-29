//! The tool hire, a domain of several bounded contexts each its own crate, tied and joined, in a
//! workspace of its own (`example/hire`): copied with the frame beside it into a temporary
//! directory, its documents written there, it passes every gate of `trustbelt check`; and each
//! mistake an author makes of a tie or a `joins` there gives the message it must, first. The test
//! needs the pinned Verus from `trustbelt setup`, and reads the repository this crate is developed
//! in, so it is left out of the published package.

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
    let manifest = to.join("Cargo.toml");
    let text = std::fs::read_to_string(&manifest)?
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
            "trustbelt-domain = { path = \"crates/trustbelt-domain\", version = \"=0.2.0\" }\n\
             trustbelt-dsl = { path = \"crates/trustbelt-dsl\", version = \"=0.2.0\" }",
        )
        .replace(
            "trustbelt-application = { path = \"crates/trustbelt-application\" }",
            "trustbelt-application = { path = \"crates/trustbelt-application\", version = \
             \"=0.2.0\" }",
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
    documents(dir.path())?;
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
}

/// A crate of a second tie of the bookings, to the racks: its manifest.
const SECOND_TIE_MANIFEST: &str = "[package]\nname = \"bookings-racks\"\ndescription = \"A second tie of the bookings\"\nversion.workspace = true\nedition.workspace = true\npublish.workspace = true\n\n[dependencies]\nvstd.workspace = true\ntrustbelt-domain.workspace = true\ntrustbelt-macros.workspace = true\nhire-values.workspace = true\nbookings.workspace = true\nracks.workspace = true\n\n[package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n";

/// Its one file: a tie that states the fact of `Ask` weaker than the tie of the bookings does.
const SECOND_TIE: &str = "//! A second tie of the bookings.\n\nuse bookings::Bookings;\nuse hire_values::Membership;\nuse racks::Racks;\nuse trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What ties the bookings to the racks.\n    tie of Bookings to Racks;\n\n    facts {\n        /// Whether the member asking joined, as the command says.\n        Ask(id): command.membership == Membership::Member;\n    }\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}\n";

/// A crate of a tie of the members, to the racks: its manifest.
const MEMBERS_TIE_MANIFEST: &str = "[package]\nname = \"members-tie\"\ndescription = \"A tie of the members\"\nversion.workspace = true\nedition.workspace = true\npublish.workspace = true\n\n[dependencies]\nvstd.workspace = true\ntrustbelt-domain.workspace = true\ntrustbelt-macros.workspace = true\nmembers.workspace = true\nracks.workspace = true\n\n[package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n";

/// Its one file: a tie of the members to the racks that states nothing yet.
const MEMBERS_TIE: &str = "//! A tie of the members.\n\nuse members::Members;\nuse racks::Racks;\nuse trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// What ties the members to the racks.\n    tie of Members to Racks;\n\n    facts: none,\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}\n";

const MISTAKES: &[Mistake] = &[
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
        first: "`Bookings` has a tie already, in the crate `bookings-",
    },
    Mistake {
        what: "a context with a fact a tie states, driven alone",
        edits: &[(
            "application/src/lib.rs",
            "/// The tool hire's working set over the ports that hold each context in memory.",
            "/// The bookings alone, in the reference store: refused, since a tie states a fact of them.\npub fn alone(store: &trustbelt_application::memory::Memory<bookings::BookingsWorking<BookingsInMemory>>) -> &trustbelt_application::memory::Memory<bookings::BookingsWorking<BookingsInMemory>> {\n    store\n}\n\n/// The tool hire's working set over the ports that hold each context in memory.",
        )],
        added: &[],
        package: "hire-application",
        proved: false,
        first: "is not a whole bounded context that a store drives alone",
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
    },
    Mistake {
        what: "an invariant across broken by a command of the other context",
        edits: &[
            (
                "members/src/lib.rs",
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,",
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,\n        Rewarded(before) => Joined(after): after.by == before.by,",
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
        for (file, text) in mistake.added {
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
            let crate_dir = dir.path().join(file.split('/').next().unwrap_or(file));
            if crate_dir.exists() {
                std::fs::remove_dir_all(&crate_dir)?;
            }
        }
        let first = first_error(&said);
        if !first.contains(mistake.first) {
            failed.push(format!(
                "{}: the first message is `{first}`, not `{}`\n{said}",
                mistake.what, mistake.first
            ));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n\n"));
    Ok(())
}
