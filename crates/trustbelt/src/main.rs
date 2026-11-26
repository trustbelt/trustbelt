//! Command-line tool of the TrustBelt framework.

mod blocks;
mod by_hand;
mod check;
mod compiled;
mod document;
mod erased;
mod expand;
mod format;
mod guides;
mod imports;
mod macros;
// The matrix of an author's mistakes, which the tests of the rules read in-process.
#[cfg(test)]
#[path = "../tests/matrix/mod.rs"]
mod matrix;
mod modules;
mod new;
mod parts;
mod record;
mod rules;
mod run;
mod setup;
mod verify;
mod workspace;

use clap::builder::PossibleValuesParser;
use clap::{Parser, Subcommand};
use std::process::ExitCode;

/// TrustBelt is a framework for business applications in Rust whose domain is proved with Verus.
///
/// The pins of Verus and Rust are read from `[workspace.metadata.trustbelt.verus]` of the
/// workspace's root Cargo.toml. `check`, `verify`, `expand` and `document` refuse a workspace
/// whose frame's macros are not the ones this tool was built with (the rule `macros`): what they
/// read would not be what the compiler builds.
///
/// The guides come with the tool: `trustbelt skill --write` writes the skill an agent follows to
/// write a domain into the repository, and `trustbelt explain` prints each block's forms, each
/// rule, writing a proof (`proofs`), what to do where Verus refuses a domain (`failures`) and
/// what each release changed (`changes`).
#[derive(Parser)]
#[command(name = "trustbelt", version)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// Install the pinned Verus and the pinned Rust toolchain.
    ///
    /// Verus goes to $TRUSTBELT_HOME/verus/<release>/verus-<platform> (TRUSTBELT_HOME is
    /// ~/.trustbelt unless set), shared by every checkout; its archive is checked by the sha256
    /// pinned for this platform. An install there that reports the pinned release is kept; one
    /// that reports another release, or none, is replaced.
    Setup,
    /// Prove the workspace's proved crates with Verus and --no-cheating, from a clean state.
    ///
    /// A proved crate (the frame, a domain crate, an application crate) sets
    /// `[package.metadata.verus] verify = true`. Before anything of Verus
    /// runs, it refuses a finding of the rules, as the gate `rules` of `check` does: every rule
    /// (`trustbelt rules`) on the crates to prove; unparsed, plain and declared on every other
    /// plain crate; declared on every other crate; and patches and provenance on the workspace.
    /// Fails unless
    /// every crate proved reports a result with something verified and 0 errors. Where a proof the
    /// blocks write fails, Verus says what it means, in the block's words, at the author's line.
    Verify {
        /// Expand a failed condition into its parts, which names the part that broke; the blocks
        /// then write their conditions without their messages, which Verus would not open.
        #[arg(long)]
        explain: bool,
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
    Check {
        /// A package to check, instead of the whole workspace; repeat it for several.
        /// Example: -p desk-domain -p trustbelt-domain
        #[arg(short = 'p', long = "package", value_name = "PACKAGE")]
        packages: Vec<String>,
    },
    /// Print every rule: its name, the kinds of crate it holds for, and what it holds.
    Rules,
    /// Print one rule with a case it accepts and a case it rejects, every form of a block, or a
    /// page of the skill.
    ///
    /// For a block (`value_objects`, `aggregate`, `command`, `bounded_context`, `part` for a part
    /// of a bounded context, `scenario`): what it is for, the block whole as `trustbelt new`
    /// writes it, each of its fields in order with what it decides and how it is written, and
    /// every other form of it, each one the block's own macro expands. A page of the skill, as
    /// `trustbelt skill --write` writes it: `proofs`, writing a proof by hand; `failures`, where
    /// Verus refuses a domain and what to do; `changes`, the forms each release renamed, removed
    /// or added, and what to write now.
    Explain {
        /// The rule, as `trustbelt rules` names it, the block, or the page. Example: wildcards,
        /// aggregate, failures
        #[arg(value_name = "RULE|BLOCK|PAGE", value_parser = PossibleValuesParser::new(rules::RULES.map(|rule| rule.name).into_iter().chain(trustbelt_dsl::reference::BLOCKS).chain(guides::PAGES)))]
        name: String,
    },
    /// Print what the blocks of a domain crate become, as formatted Rust: what Verus is given.
    ///
    /// Each block is expanded by the frame's own macros, the same expansion the rules read, and
    /// formatted inside `verus!`. Without a name, every block of the crate, in the order of its
    /// files; with one, the block of that macro (`value_objects`) or that declares that name. A
    /// bounded context written in parts is printed gathered with its parts, at the block that
    /// declares it; a part, by its name, as the `macro_rules!` that carries its text there. An
    /// application crate, written by hand, has no blocks: `expand` says so.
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
    /// helpers give today, or is the file of no aggregate. An application crate, written by hand,
    /// has no blocks and no document: `document` says so, and the gate passes it by.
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
    /// that declares `cfg(verus_only)`: `new` shows both when one is missing. It writes no
    /// application crate, which is written by hand (`[package.metadata.trustbelt] layer =
    /// "application"`): the forms of an application are not built.
    New {
        /// The bounded context, in small words joined by `-`. Example: desk
        name: String,
    },
    /// Print the skill an agent follows to write a domain, or write its directory into the
    /// repository.
    ///
    /// Printed: its page, SKILL.md. Written (`--write`): SKILL.md and the files it names beside
    /// it, each as this release carries it: forms.md, every form of every block (what `trustbelt
    /// explain <block>` prints); shop.rs, the shop, a complete domain to read first; proofs.md,
    /// failures.md and changes.md (`trustbelt explain proofs|failures|changes`). A file of the
    /// skill already there is replaced, and no other file is touched; each file written is named.
    /// Write it again after installing another release.
    Skill {
        /// Write the skill's directory instead of printing its page: DIR, or
        /// `skills/trustbelt-domain` under the current directory. Example: --write
        /// .claude/skills/trustbelt-domain
        #[arg(long, value_name = "DIR", num_args = 0..=1, default_missing_value = guides::DIRECTORY)]
        write: Option<std::path::PathBuf>,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let outcome = match cli.command {
        Command::Setup => setup::setup().map(|()| true),
        Command::Verify { explain, packages } => workspace::Workspace::here()
            .and_then(|workspace| verify::verify(&workspace, &packages, explain)),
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
        Command::Check { packages } => {
            workspace::Workspace::here().and_then(|workspace| check::check(&workspace, &packages))
        }
        Command::Rules => {
            print_rules();
            Ok(true)
        }
        Command::Explain { name } => {
            explain(&name);
            Ok(true)
        }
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
        Command::New { name } => new::new(&name),
        Command::Skill { write } => match write {
            Some(directory) => guides::write(&directory),
            None => {
                print!("{}", guides::SKILL);
                Ok(true)
            }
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

fn print_rules() {
    print!("{}", rules::listing());
}

fn explain(name: &str) {
    // The parser accepts only the names of the registry, of the blocks and of the pages.
    if let Some(rule) = rules::rule(name) {
        print!("{}", rules::explained(rule));
    } else if let Some(reference) = trustbelt_dsl::reference::explained(name) {
        print!("{reference}");
    } else if let Some(page) = guides::page(name) {
        print!("{page}");
    }
}
