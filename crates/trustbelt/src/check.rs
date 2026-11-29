//! `trustbelt check`: the gates a change passes before an agent says it is done.

use anyhow::{Context, Result};
use cargo_metadata::Package;

use crate::compiled;
use crate::document;
use crate::format;
use crate::rules;
use crate::run::{self, Tools};
use crate::verify;
use crate::workspace::{self, Kind, Workspace};

/// What every gate is given: the workspace and the packages chosen, all of them when none was
/// named.
pub struct Scope<'a> {
    pub workspace: &'a Workspace,
    pub names: &'a [String],
    pub chosen: Vec<&'a Package>,
    /// Prove every crate again from a clean state, whatever stands of its proof.
    pub again: bool,
}

impl Scope<'_> {
    fn whole(&self) -> bool {
        self.names.is_empty()
    }

    /// `-p` for each chosen package, or `--workspace`.
    fn selection(&self) -> Vec<&str> {
        if self.whole() {
            vec!["--workspace"]
        } else {
            self.chosen
                .iter()
                .flat_map(|p| ["-p", p.name.as_str()])
                .collect()
        }
    }

    fn tools(&self) -> Result<Tools> {
        Tools::new(None, &self.workspace.settings.verus.toolchain)
    }
}

/// A gate: its name, what it runs, what to do when it fails, and the gate itself.
pub struct Gate {
    pub name: &'static str,
    pub runs: &'static str,
    pub advice: &'static str,
    pub run: fn(&Scope) -> Result<Gated>,
}

/// What a gate came to: whether it passed, and what the summary says of it after its state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Gated {
    pub passed: bool,
    pub note: Option<String>,
}

impl From<bool> for Gated {
    fn from(passed: bool) -> Gated {
        Gated { passed, note: None }
    }
}

const RULE_ADVICE: &str = "change the code, not the rule; if the change contradicts a rule, stop \
                           and report it (the page of each rule found, named above, shows what \
                           it wants)";

/// The gates, in the order they run. The rules come before Clippy, so that what the tool knows
/// of the blocks is said in its own words before the compiler speaks of the code they write; the
/// files the compiler read are compared with those the rules checked once Clippy has built them.
/// The document comes after Clippy, so that it is written from blocks the compiler accepts and an
/// author is not told to write the document again before being told what is wrong with a block,
/// and before the tests and Verus, the slow gates.
pub const GATES: [Gate; 6] = [
    Gate {
        name: "format",
        runs: "the imports of each domain crate, cargo fmt --check, and verusfmt inside \
               `verus!` of each proved crate; a block's text is left as written, and a file that \
               does not parse is given to neither (rule `unparsed`)",
        advice: "run `trustbelt fmt`, then check again; a file that does not parse is first \
                 fixed by hand, at the line its finding names",
        run: format_gate,
    },
    Gate {
        name: "rules",
        runs: "the rules of each crate's kind (`trustbelt docs rules`), on what is written and on \
               what each block of a domain crate becomes",
        advice: RULE_ADVICE,
        run: rules_gate,
    },
    Gate {
        name: "clippy",
        runs: "cargo clippy --all-targets -- -D warnings, and the files the compiler read against \
               those the rules checked (rule `unverified`)",
        advice: "fix what Clippy or the rule reports; a relaxation of a lint is a person's \
                 decision",
        run: clippy_gate,
    },
    Gate {
        name: "document",
        runs: "the document of each domain crate, `DOMAIN.md` and a file for each aggregate in \
               `DOMAIN/`, against what its blocks give today (`trustbelt document`)",
        advice: "write it again with `trustbelt document -p <crate> --write`; never edit it by \
                 hand: change the blocks, and where the document cannot be written, the block \
                 the line above names",
        run: document_gate,
    },
    Gate {
        name: "test",
        runs: "cargo test",
        advice: "fix the code or the test that fails; do not delete or weaken a test to pass",
        run: test_gate,
    },
    Gate {
        name: "verify",
        runs: "Verus with --no-cheating on the proved crates, each again only when something it \
               was proved from changed (`trustbelt verify`)",
        advice: "change the code, not the rule; if the change contradicts a rule, stop and \
                 report it (`trustbelt verify --explain` names the part of a condition that broke)",
        run: verify_gate,
    },
];

fn format_gate(scope: &Scope) -> Result<Gated> {
    let domains: Vec<&Package> = held(scope)
        .into_iter()
        .filter(|(_, kind)| *kind == Kind::Domain)
        .map(|(package, _)| package)
        .collect();
    format::format(
        &scope.tools()?,
        scope.workspace.root(),
        &scope.chosen,
        &domains,
        &parsed(&held(scope)),
        scope.whole(),
        true,
    )
    .map(Gated::from)
}

/// The crates of `held` whose files the rule `unparsed` reads, which the gate `format` parses
/// before rustfmt is given them.
pub fn parsed<'a>(held: &[(&'a Package, Kind)]) -> Vec<&'a Package> {
    let applies = rules::rule("unparsed").map_or(&[][..], |rule| rule.applies);
    held.iter()
        .filter(|(_, kind)| applies.contains(kind))
        .map(|(package, _)| *package)
        .collect()
}

/// What the Clippy gate passes after the selection of packages; the comparison of the files
/// the compiler read passes the same, so that cargo finds what Clippy built fresh.
const CLIPPY: [&str; 4] = ["--all-targets", "--", "-D", "warnings"];

/// The crates the rules hold among the chosen packages, with their kinds.
fn held<'a>(scope: &Scope<'a>) -> Vec<(&'a Package, Kind)> {
    scope
        .chosen
        .iter()
        .filter_map(|p| scope.workspace.kind(p).map(|kind| (*p, kind)))
        .collect()
}

fn clippy_gate(scope: &Scope) -> Result<Gated> {
    let mut clippy = scope.tools()?.cargo(scope.workspace.root(), &["clippy"])?;
    clippy.args(scope.selection()).args(CLIPPY);
    if !run::status(clippy)?.success() {
        return Ok(false.into());
    }
    // What the compiler read for each library, from the dep-info of the build just made: part of
    // the rule `unverified`, for the kinds that rule holds for.
    let compared = rules::rule("unverified")
        .context("the rule `unverified` is missing from the registry")?
        .applies;
    let held: Vec<(&Package, Kind)> = held(scope)
        .into_iter()
        .filter(|(_, kind)| compared.contains(kind))
        .collect();
    if held.is_empty() {
        return Ok(true.into());
    }
    let root = scope.workspace.root();
    let mut args = scope.selection();
    args.extend(CLIPPY);
    let read = compiled::read_by_compiler(&scope.tools()?, root, &args)?;
    let mut count = 0;
    for (package, _) in held {
        let checked = crate::modules::files(package)?.files;
        let findings = compiled::compare(package, &read, &checked, root);
        for finding in &findings {
            println!("{finding}");
        }
        count += findings.len();
    }
    println!(
        "clippy: the files the compiler read against those the rules checked: {count} findings"
    );
    Ok((count == 0).into())
}

fn document_gate(scope: &Scope) -> Result<Gated> {
    document::gate(scope.workspace, &scope.chosen).map(Gated::from)
}

/// What the gate `rules` finds, in the order it prints it: the findings of the workspace as a
/// whole, then those of each crate held, with the crate and its kind.
pub type RulesFound<'a> = (
    Vec<rules::Finding>,
    Vec<(&'a Package, Kind, Vec<rules::Finding>)>,
);

/// The findings of the gate `rules` on the crates `held` of the workspace. Each crate is read on
/// a thread of its own, one less than the cores at a time: a crate's rules read nothing of
/// another's, and the largest domain crate alone is then what the gate waits for.
pub fn rules_findings<'a>(
    workspace: &Workspace,
    held: &[(&'a Package, Kind)],
) -> Result<RulesFound<'a>> {
    let names = workspace.domain_names();
    let whole = workspace.findings()?;
    let root = workspace.root();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let found: std::sync::Mutex<Vec<Option<Result<Vec<rules::Finding>>>>> =
        std::sync::Mutex::new((0..held.len()).map(|_| None).collect());
    let workers = std::thread::available_parallelism()
        .map_or(1, usize::from)
        .saturating_sub(1)
        .clamp(1, held.len().max(1));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some((package, kind)) = held.get(at) else {
                        break;
                    };
                    let dependencies = workspace.domain_dependencies(package);
                    let findings = rules::check_crate(package, *kind, &names, &dependencies, root);
                    if let Ok(mut found) = found.lock() {
                        found[at] = Some(findings);
                    }
                }
            });
        }
    });
    let found = found
        .into_inner()
        .map_err(|_| anyhow::anyhow!("a thread of the rules panicked"))?;
    let mut crates = Vec::new();
    for ((package, kind), findings) in held.iter().zip(found) {
        let findings = findings.context("a crate's rules were not run")??;
        crates.push((*package, *kind, findings));
    }
    Ok((whole, crates))
}

/// Prints what the gate `rules` found, as it prints it, and says how many findings there are.
pub fn print_rules(found: &RulesFound) -> usize {
    let (whole, crates) = found;
    for finding in whole {
        println!("{finding}");
    }
    println!("rules: the workspace: {} findings", whole.len());
    let mut count = whole.len();
    for (package, kind, findings) in crates {
        for finding in findings {
            println!("{finding}");
        }
        println!(
            "rules: {} ({}): {} findings",
            package.name,
            kind.name(),
            findings.len()
        );
        count += findings.len();
    }
    let mut named: Vec<&str> = Vec::new();
    for finding in whole
        .iter()
        .chain(crates.iter().flat_map(|(_, _, findings)| findings))
    {
        if !named.contains(&finding.rule) {
            named.push(finding.rule);
        }
    }
    if !named.is_empty() {
        let pages: Vec<String> = named
            .iter()
            .map(|rule| format!("`trustbelt docs rules {rule}`"))
            .collect();
        println!(
            "rules: what each rule found wants, with a case it accepts and one it rejects: {}",
            pages.join(", ")
        );
    }
    count
}

fn rules_gate(scope: &Scope) -> Result<Gated> {
    // The chosen crates and every crate of the workspace they depend on: what is checked rests on
    // all of them, so the rules read each in full.
    let mut held = held(scope);
    for (package, _) in held.clone() {
        for up in verify::upstream(scope.workspace, package) {
            if !held.iter().any(|(p, _)| p.id == up.id)
                && let Some(kind) = scope.workspace.kind(up)
            {
                held.push((up, kind));
            }
        }
    }
    let found = rules_findings(scope.workspace, &held)?;
    let count = print_rules(&found);
    if held.is_empty() {
        println!("rules: no crate the rules hold among the chosen packages");
    }
    Ok((count == 0).into())
}

fn test_gate(scope: &Scope) -> Result<Gated> {
    let mut test = scope.tools()?.cargo(scope.workspace.root(), &["test"])?;
    test.args(scope.selection());
    Ok(run::status(test)?.success().into())
}

/// Proves the chosen crates that are proved, without running again the rules the gate `rules`
/// ran; with `--again`, every one from a clean state. With packages named and none of them
/// proved, there is nothing to prove and the gate says so and passes; the whole workspace with no
/// proved crate fails. Where some crates stand on the record of an earlier proof, the summary
/// says how many.
fn verify_gate(scope: &Scope) -> Result<Gated> {
    let proved = |names: &[String]| -> Result<Gated> {
        let outcome = verify::prove(scope.workspace, names, false, scope.again)?;
        Ok(Gated {
            passed: outcome.passed,
            note: outcome.on_record(),
        })
    };
    if scope.whole() {
        return proved(&[]);
    }
    let names: Vec<String> = scope
        .chosen
        .iter()
        .filter(|p| workspace::proved(p))
        .map(|p| p.name.to_string())
        .collect();
    if names.is_empty() {
        println!(
            "verify: no proved crate among the chosen packages ({}), so nothing to prove here",
            scope
                .chosen
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
        return Ok(true.into());
    }
    proved(&names)
}

/// Runs the gates in order and stops at the first that fails, holding the workspace while it runs
/// (`verify::hold`). Says whether all passed.
pub fn check(workspace: &Workspace, names: &[String], again: bool) -> Result<bool> {
    let _held = verify::hold(workspace, "check")?;
    let scope = Scope {
        workspace,
        names,
        chosen: workspace.chosen(names)?,
        again,
    };
    workspace.refuse_unsafe_layout()?;
    workspace.refuse_other_macros()?;
    let mut passed: Vec<(&str, Option<String>)> = Vec::new();
    for (index, gate) in GATES.iter().enumerate() {
        println!(
            "check: [{}/{}] {}: {}",
            index + 1,
            GATES.len(),
            gate.name,
            gate.runs
        );
        // Each gate on a thread of its own: what the format, the rules and the document read is
        // then given back to the system before Verus runs, and counted free when its threads are
        // chosen (`verify::apart`).
        let outcome = crate::verify::apart(|| (gate.run)(&scope));
        let gated = match outcome {
            Ok(gated) => gated,
            Err(error) => {
                println!("{}: {error:#}", gate.name);
                false.into()
            }
        };
        if !gated.passed {
            summary(&passed, Some((gate.name, gated.note)));
            println!("check: FAILED at {}: {}", gate.name, gate.advice);
            return Ok(false);
        }
        passed.push((gate.name, gated.note));
    }
    summary(&passed, None);
    println!("check: all {} gates passed", GATES.len());
    Ok(true)
}

/// The summary: each gate's state, and what the gate said of it, as the verify gate says how many
/// crates stand on the record of an earlier proof.
fn summary(passed: &[(&str, Option<String>)], failed: Option<(&str, Option<String>)>) {
    println!("check: summary");
    for gate in &GATES {
        let (state, note) = if let Some((_, note)) = passed.iter().find(|(n, _)| *n == gate.name) {
            ("passed", note.as_ref())
        } else if let Some((_, note)) = failed.as_ref().filter(|(n, _)| *n == gate.name) {
            ("FAILED", note.as_ref())
        } else {
            ("not run", None)
        };
        match note {
            Some(note) => println!("  {:<8} {state}: {note}", gate.name),
            None => println!("  {:<8} {state}", gate.name),
        }
    }
}
