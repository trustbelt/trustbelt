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

/// A mistake an author makes in a crate of the tool hire: the file, what is replaced by what, the
/// crate whose build or proof gives the message, whether Verus gives it, and the message.
struct Mistake {
    what: &'static str,
    file: &'static str,
    edits: &'static [(&'static str, &'static str)],
    package: &'static str,
    proved: bool,
    first: &'static str,
}

const MISTAKES: &[Mistake] = &[
    Mistake {
        what: "a fact left out",
        file: "bookings-tie/src/lib.rs",
        edits: &[(
            "    facts {\n        /// Whether the member asking joined, as the command says: the fact reads one member by\n        /// their key.\n        Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n    }",
            "    facts: none,",
        )],
        package: "bookings-tie",
        proved: false,
        first: "`Ask` of `Bookings` says that a tie states its fact (`facts: tied`), and this tie states none",
    },
    Mistake {
        what: "a table not opened",
        file: "members/src/lib.rs",
        edits: &[("        tables: members,", "        tables: none,")],
        package: "bookings-tie",
        proved: false,
        first: "`members` is a table of `Members` that it does not open",
    },
    Mistake {
        what: "contexts joined in the wrong order",
        file: "hire/src/lib.rs",
        edits: &[(
            "        Courses tied by CoursesTie,\n        Racks untied,\n        Members,",
            "        Members untied,\n        Courses tied by CoursesTie,\n        Racks,",
        )],
        package: "hire",
        proved: false,
        first: "`CoursesTie` ties `Courses` to `Members`, which stands before it in `Hire`",
    },
    Mistake {
        what: "a tie left out",
        file: "hire/src/lib.rs",
        edits: &[(
            "        Bookings tied by BookingsTie,",
            "        Bookings untied,",
        )],
        package: "hire",
        proved: false,
        first: "`Bookings` is `untied`, and its command `Ask` says a tie states its fact",
    },
    Mistake {
        what: "nothing issued",
        file: "bookings-tie/src/lib.rs",
        edits: &[(
            "    policies {\n        Booking(id) {\n            Collect::Collected { member } => now Reward(member);\n        }\n    }",
            "    policies: none,",
        )],
        package: "bookings-tie",
        proved: true,
        first: "`Members` opens the entry `Reward`, and no tie issues it",
    },
    Mistake {
        what: "an entry not admitted where it is issued",
        file: "members/src/lib.rs",
        edits: &[(
            "            /// Rewards a member who joined.\n            Reward(id) where match members.get(id) {\n                Some(Joined) | Some(Rewarded) => true,\n                Some(NotJoined) | None => false,\n            };",
            "            /// Rewards a member who joined.\n            Reward(id) where match members.get(id) {\n                Some(Joined) => true,\n                Some(Rewarded) | Some(NotJoined) | None => false,\n            };",
        )],
        package: "bookings-tie",
        proved: true,
        first: "the entry `Reward` is not shown admitted where `Collect::Collected` issues it",
    },
    Mistake {
        what: "an invariant across broken by a command of the other context",
        file: "members/src/lib.rs",
        edits: &[
            (
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,",
                "        Joined(before) | Rewarded(before) => itself(after): after.by == before.by,\n        Rewarded(before) => Joined(after): after.by == before.by,",
            ),
            (
                "        Rewarded => nothing,\n    }\n\n    examples {\n        Certified: given Joined { by: StaffId(2) }, when Certify;",
                "        Rewarded => Recertified,\n    }\n\n    examples {\n        Certified: given Joined { by: StaffId(2) }, when Certify;\n        Recertified: given Rewarded { by: StaffId(2) }, when Certify;",
            ),
            (
                "        Certified: Joined(member) => Rewarded { by: member.by },\n    }",
                "        Certified: Joined(member) => Rewarded { by: member.by },\n        /// The member was rewarded before, and stands joined again.\n        Recertified: Rewarded(member) => Joined { by: member.by },\n    }",
            ),
            (
                "            Certify::Certified => nothing;",
                "            Certify::Certified => nothing;\n            Certify::Recertified => nothing;",
            ),
        ],
        package: "bookings-tie",
        proved: true,
        first: "the invariant across `collected_are_rewarded` is not kept by `Members::Certify`",
    },
    Mistake {
        what: "a context refused that keeps the invariant",
        file: "courses-tie/src/lib.rs",
        edits: &[
            (
                "refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, rest: empty },",
                "refuses { seats: { SeatId(1) => Seat::Taken { member: MemberId(1) } }, members: { MemberId(1) => Member::Joined { by: StaffId(2) } }, rest: empty },",
            ),
            (
                "#[cfg(verus_only)]\nuse hire_values::{MemberId, SeatId};",
                "#[cfg(verus_only)]\nuse hire_values::{MemberId, SeatId, StaffId};",
            ),
        ],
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
        let path = dir.path().join(mistake.file);
        let before = std::fs::read_to_string(&path)?;
        let mut text = before.clone();
        for (from, to) in mistake.edits {
            assert!(
                text.contains(from),
                "{}: `{from}` is not in {}",
                mistake.what,
                mistake.file
            );
            text = text.replacen(from, to, 1);
        }
        std::fs::write(&path, &text)?;
        let said = if mistake.proved {
            trustbelt(dir.path(), &["verify", "-p", mistake.package])?.0
        } else {
            build(dir.path(), mistake.package)?
        };
        std::fs::write(&path, &before)?;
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
