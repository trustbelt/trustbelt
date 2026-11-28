//! Command-line tool of the TrustBelt framework.

mod between;
mod blocks;
mod by_hand;
mod check;
mod compiled;
mod docs;
mod document;
mod erased;
mod expand;
mod format;
mod imports;
mod macros;
// The matrix of an author's mistakes, which the tests of the rules read in-process.
#[cfg(test)]
#[path = "../tests/matrix/mod.rs"]
mod matrix;
mod modules;
mod new;
mod parts;
mod proved;
mod record;
mod rules;
mod run;
mod setup;
mod tied;
mod verify;
mod workspace;

use clap::{CommandFactory, Parser, Subcommand};
use std::process::ExitCode;

/// TrustBelt is a framework for business applications in Rust whose domain is proved with Verus.
///
/// This tool installs the pinned Verus, writes a new domain crate, formats, checks and proves a
/// workspace, and prints what the blocks of a domain become and the document generated from them.
/// The pins of Verus and Rust are read from `[workspace.metadata.trustbelt.verus]` of the
/// workspace's root Cargo.toml.
#[derive(Parser)]
#[command(
    name = "trustbelt",
    version,
    after_help = "Read `trustbelt docs` first: what TrustBelt is, what to read first, and every \
                  form, rule and proof of this release, a small page at a time."
)]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Print the documentation of this release, a small page at a time: `trustbelt docs` is the
    /// index.
    ///
    /// A page is named by up to three words, an area, a topic and a part (`trustbelt docs proofs
    /// statement`); a page that holds others lists them, each with the command that prints it,
    /// and every page ends with where to go next. `trustbelt docs find <words>` lists the pages
    /// that hold the words, the most relevant first.
    Docs {
        /// The words of the page, or `find` and the words to look for. Example: blocks aggregate
        #[arg(
            value_name = "WORDS",
            trailing_var_arg = true,
            allow_hyphen_values = true
        )]
        words: Vec<String>,
    },
    /// Install the pinned Verus and the pinned Rust toolchain.
    ///
    /// Verus goes to $TRUSTBELT_HOME/verus/<release>/verus-<platform> (TRUSTBELT_HOME is
    /// ~/.trustbelt unless set), shared by every checkout; its archive is checked by the sha256
    /// pinned for this platform. An install there that reports the pinned release is kept; one
    /// that reports another release, or none, is replaced.
    Setup,
    /// Prove the workspace's proved crates with Verus and --no-cheating, each again only when
    /// something it was proved from changed.
    ///
    /// A proved crate (the frame, a domain crate) sets
    /// `[package.metadata.verus] verify = true`. Before anything of Verus
    /// runs, it refuses a finding of the rules, as the gate `rules` of `check` does: every rule
    /// (`trustbelt docs rules`) on the crates to prove; unparsed, plain and declared on every other
    /// plain crate; declared on every other crate; and patches and provenance on the workspace.
    /// Fails unless
    /// every crate proved reports a result with something verified and 0 errors. Where a proof the
    /// blocks write fails, Verus says what it means, in the block's words, at the author's line.
    ///
    /// Each crate proved with no error has a record of its proof under `target/trustbelt/proved/`:
    /// every file the compiler read for it and for the frame's macros, its manifest,
    /// `Cargo.lock`, what Verus wrote for it, the Verus, the toolchain and the flags, and the
    /// records of the proved crates it depends on. A crate whose record stands is not proved
    /// again, and is said `proved before, nothing changed`, with its count; a change to any of
    /// it proves the crate again, and every crate above it. The last line says how many crates
    /// were proved in this run and how many stand on a record. The proved crates a named crate
    /// depends on are proved with it. Crates that do not depend on each other are proved side
    /// by side, as many as the memory free holds. One run of `verify` or `check` proves in a
    /// workspace at a time; another waits for it, and says so.
    ///
    /// A record is trusted as `target/` and your home are: it guards against mistakes and stale
    /// state, not against whoever can write there, who can write a record that stands. A gate
    /// that must not trust the machine, a run of CI or the last check of a finished change, runs
    /// `--again`, which reads no record.
    Verify {
        /// Expand a failed condition into its parts, which names the part that broke; the blocks
        /// then write their conditions without their messages, which Verus would not open.
        #[arg(long)]
        explain: bool,
        /// Prove every crate again from a clean state, whatever stands of its proof.
        #[arg(long)]
        again: bool,
        /// A proved crate to prove, instead of all of them; repeat it for several.
        /// Example: -p desk-domain -p trustbelt-domain
        #[arg(short = 'p', long = "package", value_name = "PACKAGE")]
        packages: Vec<String>,
    },
    /// Format the workspace: the imports of each domain crate, cargo fmt outside `verus!`,
    /// verusfmt inside it in each proved crate.
    ///
    /// In a domain crate, a file imports from `crate` what another file declares and it uses,
    /// under `#[cfg(verus_only)]` what only specifications and proofs use, and `vstd::prelude::*`
    /// where code by hand stands in `verus!`; the tool writes these imports and removes those
    /// nothing uses, and leaves every other import as written. In the frame and in an application
    /// crate, written by hand, every import is left as written.
    ///
    /// The text of a block of the frame (`value_objects!`, `aggregate!`, `command!`,
    /// `bounded_context!`, `scenario!`) is left as written: its columns are laid out by hand, and
    /// neither formatter is given it.
    Fmt {
        /// Change nothing; fail and name each file that is not formatted, or whose imports are
        /// not what the tool writes.
        #[arg(long)]
        check: bool,
    },
    /// Run the six gates of a finished change in order, stopping at the first that fails:
    /// format, rules, clippy, document, test, verify.
    ///
    /// The gate verify proves each crate again only when something it was proved from changed,
    /// as `trustbelt verify` does, and the summary says how many crates stand on the record of
    /// an earlier proof. A record is trusted as `target/` and your home are: it guards against
    /// mistakes and stale state, not against whoever can write there. A run of CI, or the last
    /// check of a finished change, runs `--again`, which reads no record.
    Check {
        /// A package to check, instead of the whole workspace; repeat it for several.
        /// Example: -p desk-domain -p trustbelt-domain
        #[arg(short = 'p', long = "package", value_name = "PACKAGE")]
        packages: Vec<String>,
        /// Prove every crate again from a clean state at the gate `verify`, whatever stands of
        /// its proof.
        #[arg(long)]
        again: bool,
    },
    /// Print what the blocks of a domain crate become, as formatted Rust: what Verus is given.
    ///
    /// Each block is expanded by the frame's own macros, the same expansion the rules read, and
    /// formatted inside `verus!`. Without a name, every block of the crate, in the order of its
    /// files; with one, the block of that macro (`value_objects`) or that declares that name. A
    /// bounded context written in parts is printed gathered with its parts, at the block that
    /// declares it; a part, by its name, as the `macro_rules!` that carries its text there.
    Expand {
        /// The domain crate. Example: -p shop-domain
        #[arg(short = 'p', long = "package", value_name = "PACKAGE")]
        package: String,
        /// The block: the name it declares, or the name of its macro. Example: RecordPayment
        block: Option<String>,
    },
    /// Print the document generated from the blocks of a domain crate: Markdown with Mermaid
    /// diagrams of each aggregate, of what happens when each command is sent, and of the whole
    /// bounded context.
    ///
    /// It is a function of the blocks, as the frame's parser reads them, and of the helper
    /// formulas they call (each `spec fn` written by hand that a block calls, directly or
    /// through another, printed with its doc comment and as written), and of nothing else; it is
    /// read by people and is never an input to a proof or a rule. The crate keeps it in its
    /// directory as an index, `DOMAIN.md`, and a file for each aggregate in `DOMAIN/` beside it;
    /// printed, each file stands under a line that names it (`==> DOMAIN/order.md <==`). The gate
    /// `document` of `check` fails when a file of it is missing, is not what the blocks and their
    /// helpers give today, or is the file of no aggregate.
    Document {
        /// The domain crate. Example: -p shop-domain
        #[arg(short = 'p', long = "package", value_name = "PACKAGE")]
        package: String,
        /// Write the document to `DOMAIN.md` and `DOMAIN/` in the crate's directory instead of
        /// printing it, and remove each file of `DOMAIN/` that is the file of no aggregate.
        #[arg(long, conflicts_with = "check")]
        write: bool,
        /// Change nothing; fail when a file of the document is missing, is not what the blocks
        /// give, or is the file of no aggregate, and say how to write it.
        #[arg(long)]
        check: bool,
    },
    /// Write a new domain crate that passes every gate as written: `<name>-domain`, in
    /// `<name>/domain` under the current directory.
    ///
    /// One aggregate of two states, one external command with its event and its error, the
    /// bounded context, named for `<name>`, and a scenario from `initial`, each with its doc
    /// comments; every other name is a placeholder to rename. Its manifest sets
    /// `[package.metadata.verus] verify = true`; the crate is added to the workspace's members and
    /// its document (`DOMAIN.md`, `DOMAIN/`) written. Everything is written, or nothing. In a
    /// checkout of the TrustBelt repository the crate depends on the frame, `trustbelt-domain`,
    /// and its macros, `trustbelt-macros`, by path; in any other workspace on their release from
    /// crates.io at this tool's version, and on `vstd` at the workspace's pin. The root manifest
    /// must state the pins of Verus (`[workspace.metadata.trustbelt.verus]`) and a lint table
    /// that declares `cfg(verus_only)`: `new` shows both when one is missing. It writes no store
    /// and no application, which are plain Rust around the domain (`trustbelt docs store`,
    /// `trustbelt docs application`).
    New {
        /// The bounded context, in small words joined by `-`. Example: desk
        name: String,
        /// Write the crate `<name>` of a tie instead, of the context of this crate, to those of
        /// `--to`: `trustbelt new bookings-tie --tie-of bookings --to members`
        #[arg(long, value_name = "CRATE", requires = "to", conflicts_with = "joins")]
        tie_of: Option<String>,
        /// The crates of the contexts the tie ties to, joined by `,`
        #[arg(long, value_name = "CRATE,..", requires = "tie_of")]
        to: Option<String>,
        /// Write the crate `<name>` that joins the contexts of these crates instead, in this
        /// order, each tied by the tie of it the workspace holds: `trustbelt new hire --joins
        /// bookings,courses,members`
        #[arg(long, value_name = "CRATE,..")]
        joins: Option<String>,
    },
}

/// The crates of an option, joined by `,`.
fn listed(crates: &str) -> Vec<String> {
    crates
        .split(',')
        .map(str::trim)
        .filter(|c| !c.is_empty())
        .map(str::to_string)
        .collect()
}

fn main() -> ExitCode {
    // Run by cargo while `verify` proves, between cargo and the Verus driver.
    if let Some(code) = between::standing() {
        return code;
    }
    let cli = Cli::parse();
    let Some(command) = cli.command else {
        // `trustbelt` alone: what it is and what to read first, as `--help` says it.
        return match Cli::command().print_help() {
            Ok(()) => ExitCode::SUCCESS,
            Err(_) => ExitCode::FAILURE,
        };
    };
    let outcome = match command {
        Command::Docs { words } => docs::docs(&words),
        Command::Setup => setup::setup().map(|()| true),
        Command::Verify {
            explain,
            again,
            packages,
        } => workspace::Workspace::here()
            .and_then(|workspace| verify::verify(&workspace, &packages, explain, again)),
        Command::Fmt { check } => workspace::Workspace::here().and_then(|workspace| {
            let tools = run::Tools::new(None, &workspace.settings.verus.toolchain)?;
            let members = workspace.members();
            let domains: Vec<&cargo_metadata::Package> = members
                .iter()
                .copied()
                .filter(|p| workspace.kind(p) == Some(workspace::Kind::Domain))
                .collect();
            let held: Vec<(&cargo_metadata::Package, workspace::Kind)> = members
                .iter()
                .filter_map(|p| workspace.kind(p).map(|kind| (*p, kind)))
                .collect();
            let parsed = check::parsed(&held);
            format::format(
                &tools,
                workspace.root(),
                &members,
                &domains,
                &parsed,
                true,
                check,
            )
        }),
        Command::Check { packages, again } => workspace::Workspace::here()
            .and_then(|workspace| check::check(&workspace, &packages, again)),
        Command::Expand { package, block } => workspace::Workspace::here()
            .and_then(|workspace| expand::expand(&workspace, &package, block.as_deref())),
        Command::Document {
            package,
            write,
            check,
        } => {
            let mode = match (write, check) {
                (true, _) => document::Mode::Write,
                (false, true) => document::Mode::Check,
                (false, false) => document::Mode::Print,
            };
            workspace::Workspace::here()
                .and_then(|workspace| document::document(&workspace, &package, mode))
        }
        Command::New {
            name,
            tie_of,
            to,
            joins,
        } => match (tie_of, to, joins) {
            (Some(left), Some(to), None) => new::tie(&name, &left, &listed(&to)),
            (None, None, Some(joins)) => new::joins(&name, &listed(&joins)),
            _ => new::new(&name),
        },
    };
    match outcome {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("trustbelt: {error:#}");
            ExitCode::FAILURE
        }
    }
}
