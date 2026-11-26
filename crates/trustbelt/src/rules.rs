//! The rules the crates of a workspace are held to, and the scan that finds where they break them.
//!
//! Each rule is one entry of [`RULES`]: what it holds, which kinds of crate it holds for, why, a
//! case it accepts and a case it rejects. The source rules read every file of a crate through
//! `verus_syn`, including the inside of `verus!`: the files are the ones `modules::files` reaches
//! from the crate's roots by its `mod` declarations, as the compiler does. In a domain crate, a
//! call of one of the frame's blocks is also read as what it becomes, expanded with the frame's
//! own `trustbelt-dsl` (see `blocks`); a bounded context written in parts is read once, gathered
//! with its parts from the files of the crate at the block that declares it (see `parts` and
//! `gathered`), and a finding in a part's text is reported in the part's file. Part of `hidden`
//! reads the files together; the manifest rules read the crate's manifest.

use cargo_metadata::{DependencyKind, Package, TargetKind};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use verus_syn::punctuated::Punctuated;
use verus_syn::spanned::Spanned;
use verus_syn::visit::{self, Visit};
use verus_syn::{Attribute, Expr, File, ImplItem, Item, Meta, Pat, Token};

use crate::workspace::Kind;

/// A rule.
pub struct Rule {
    pub name: &'static str,
    /// What the rule holds, in one or two sentences: what `trustbelt rules` prints.
    pub holds: &'static str,
    /// The rest of what it holds, which `trustbelt explain` alone prints; empty where `holds` says
    /// it all.
    pub fine: &'static str,
    /// The kinds of crate the rule holds for; none for a rule of the workspace as a whole.
    pub applies: &'static [Kind],
    /// Why, in one sentence.
    pub why: &'static str,
    /// What the rule reads: a source file or a manifest.
    pub reads: Reads,
    /// A case the rule accepts.
    pub accepted: &'static str,
    /// A case the rule rejects.
    pub rejected: &'static str,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reads {
    /// Each `.rs` file on its own.
    Source,
    Manifest,
    /// The workspace's root `Cargo.toml`.
    RootManifest,
    /// Every `.rs` file of the crate together.
    Crate,
    /// The workspace's `Cargo.lock`.
    Lockfile,
    /// What each block of a domain crate becomes, as `trustbelt expand` prints it.
    Expansion,
    /// The files of the frame's macros the workspace builds on, where cargo builds them from.
    Macros,
}

/// Where a rule is broken, and what to write instead.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub rule: &'static str,
    pub path: PathBuf,
    pub line: usize,
    pub message: String,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: {}:{}: {}",
            self.rule,
            self.path.display(),
            self.line,
            self.message
        )
    }
}

/// The `verifier::` attributes a proved crate may use. They tune a proof, or word its failure
/// (`custom_err`, the message Verus prints where the condition it stands on fails, which the
/// blocks write at the author's line); none of them makes Verus trust instead of prove. Every
/// other `verifier::` attribute is refused.
pub const ALLOWED_VERIFIER: [&str; 8] = [
    "accept_recursive_types",
    "custom_err",
    "loop_isolation",
    "opaque",
    "reject_recursive_types",
    "rlimit",
    "spinoff_prover",
    "type_invariant",
];

/// The attributes a proved crate may write, besides `verifier::` with one of [`ALLOWED_VERIFIER`].
/// Each is written as one name, never with a path. `cfg` and `cfg_attr` are held by `hidden`;
/// every other attribute is refused, so that none can make Verus trust instead of prove, whatever
/// path it is written with. None of [`TEST_ATTRIBUTES`] is here: a proved crate holds no test, and
/// none of [`LOOSENING`]: the lints start at their tightest.
pub const ALLOWED_ATTRIBUTES: [&str; 7] = [
    "cfg", "cfg_attr", "deny", "derive", "doc", "forbid", "trigger",
];

/// The attributes that loosen a lint, which `escapes` refuses with its own message: loosening a
/// lint is a person's decision, made in the workspace's lint table where it is seen.
pub const LOOSENING: [&str; 3] = ["allow", "expect", "warn"];

/// The attributes the frame alone may write besides [`ALLOWED_ATTRIBUTES`], each with its path.
/// `diagnostic::on_unimplemented` is the message the compiler prints when a type does not
/// implement a trait; it changes no code and nothing Verus proves, and every frame trait carries
/// one, which says which block writes the trait. A domain crate declares no trait, so it needs none.
pub const FRAME_ATTRIBUTES: [&str; 1] = ["diagnostic::on_unimplemented"];

/// The attributes that make or mark a test, known by the last segment of their path. `escapes`
/// refuses them as it refuses every attribute not allowed, and says what to write instead.
pub const TEST_ATTRIBUTES: [&str; 4] = ["bench", "ignore", "should_panic", "test"];

/// What a test in a domain crate is written as instead, the end of every refusal of one.
pub const SCENARIO: &str = "state what it would show as a `scenario!`, in which an actor sends a \
                            command to a bounded context and the block states the context it \
                            ends in, its events, its requests and its reply (`trustbelt explain \
                            scenario` shows its forms)";

/// The refusal of a test in a proved crate of a kind, after what is refused: in a domain crate a
/// scenario stands for it; in a crate written by hand, a plain crate that depends on it holds it.
fn no_test(kind: Kind) -> String {
    match kind {
        Kind::Application => "an application crate holds no test, since what it does is \
                              proved: delete it, and test what the proofs leave open in a plain \
                              crate that depends on it"
            .into(),
        Kind::Domain | Kind::Frame | Kind::Plain | Kind::Macros => {
            format!("a domain crate holds no test: delete it, and {SCENARIO}")
        }
    }
}

/// How the tool names a crate of a kind in a message: `a domain crate`.
fn crate_called(kind: Kind) -> &'static str {
    match kind {
        Kind::Domain => "a domain crate",
        Kind::Application => "an application crate",
        Kind::Plain => "a plain crate",
        Kind::Frame => "the frame",
        Kind::Macros => "a crate of the frame's macros",
    }
}

/// What a crate of a kind that may not implement a trait of the frame is told to do with an
/// implementation of it: where it is written, and what the crate implements of the frame's
/// traits.
fn implemented_elsewhere(kind: Kind, name: &str) -> String {
    match kind {
        Kind::Application => format!(
            "the domain is written in the blocks of a domain crate, which write every \
             implementation of the frame's traits but {}: write the aggregate, command or bounded \
             context in its block there, and let this crate depend on it",
            APPLICATION_TRAITS
                .map(|name| format!("`{name}`"))
                .join(" and ")
        ),
        Kind::Plain if APPLICATION_TRAITS.contains(&name) => format!(
            "move it into an application crate, a proved crate whose manifest says\n{}\n\
             where Verus proves it; of the frame's traits a plain crate implements only {}, and \
             beside them the port a `bounded_context!` writes (`ShopPort`) and the ports an \
             application crate declares",
            application_lines(),
            PLAIN_TRAITS.map(|name| format!("`{name}`")).join(", ")
        ),
        Kind::Plain | Kind::Domain | Kind::Frame | Kind::Macros => move_to_domain(),
    }
}

/// The lines of the manifest of an application crate, each indented as a message shows them.
fn application_lines() -> String {
    crate::workspace::APPLICATION_LINES
        .lines()
        .map(|line| {
            if line.is_empty() {
                String::new()
            } else {
                format!("    {line}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// What an application crate is told of a block of the frame, after what names it.
fn no_block_in_the_application() -> String {
    "an application crate is written by hand, and the forms of an application are not built; a \
     block writes the domain, which stands in a domain crate: write the block there, and let this \
     crate depend on it"
        .into()
}

/// The macros that make code depend on how it is built: each can give Verus one program and the
/// plain build another. The rule `hidden` refuses them, with any path and under any name a `use`
/// gives them, and also `is_<arch>_feature_detected!` for every processor.
pub const BUILD_MACROS: [&str; 12] = [
    "cfg",
    "cfg_match",
    "cfg_select",
    "column",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
    "env",
    "file",
    "line",
    "module_path",
    "option_env",
];

/// The macros that bring in code or text from elsewhere, or build code the rules cannot read as
/// written. The rule `unverified` refuses them, with any path and under any name a `use` gives
/// them.
pub const INCLUSION_MACROS: [&str; 4] =
    ["concat_idents", "include", "include_bytes", "include_str"];

/// The crates of the standard library, which hold the macros above. A domain crate may neither
/// rename one nor import everything from one with `*`, so that each of these macros keeps its name.
pub const STANDARD_CRATES: [&str; 3] = ["alloc", "core", "std"];

/// Whether `hidden` refuses a call of the macro so named.
fn build_macro(name: &str) -> bool {
    BUILD_MACROS.contains(&name)
        || (name.starts_with("is_") && name.ends_with("_feature_detected") && name.len() > 20)
}

/// Why a call of a macro `hidden` refuses lets the shipped build differ from the proved one.
fn build_reason(name: &str) -> String {
    match name {
        "debug_assert" | "debug_assert_eq" | "debug_assert_ne" => format!(
            "`{name}!` runs in a debug build and not in a release build, and Verus proves neither; \
             state the fact as a condition Verus proves, or delete it"
        ),
        "file" | "line" | "column" | "module_path" => format!(
            "`{name}!` gives where the code was built from, which no proof sees and a move of a \
             file changes; delete it"
        ),
        _ if name.ends_with("_feature_detected") => format!(
            "`{name}!` asks the processor the code runs on, so the shipped build can take a path \
             Verus did not prove; delete it"
        ),
        _ => format!(
            "`{name}!` makes the code depend on how it is built, so Verus can prove one path and \
             the plain build run another; delete it"
        ),
    }
}

/// Why a call of a macro `unverified` refuses brings in what no rule reads.
fn inclusion_reason(name: &str) -> String {
    match name {
        "include" => "`include!` brings in code from a file the rules do not read as a module; \
                      write the code in a module declared with `mod name;`"
            .into(),
        "concat_idents" => "`concat_idents!` builds a name the rules cannot read as written; \
                            write the name out"
            .into(),
        _ => format!(
            "`{name}!` brings in the content of a file no rule reads; write what the crate needs \
             in its code"
        ),
    }
}

/// The traits of the frame. The tool knows a frame trait by its name, so a domain crate may
/// neither rename an item to or from one of these names nor declare an item of its own so named.
/// A test of the tool reads the frame's source and fails when a trait of the frame is missing
/// here, or a name here is no trait of the frame.
pub const FRAME_TRAITS: [&str; 25] = [
    "Aggregate",
    "BoundedContext",
    "Chained",
    "Changes",
    "ChoiceOfTwo",
    "Commands",
    "Creates",
    "Decider",
    "FieldsFromFacts",
    "Happens",
    "Key",
    "Meets",
    "NoFact",
    "NoFieldFromFacts",
    "Outside",
    "Over",
    "Process",
    "ReadsFacts",
    "Said",
    "Sound",
    "Step",
    "Store",
    "Stored",
    "Whole",
    "Working",
];

/// The frame's traits a plain crate may implement; it implements none of the others.
///
/// A plain crate is not verified, so the obligations of a trait it implements are erased and
/// nothing proves them. Every other trait of the frame is a block of a domain, or carries a proof
/// (a decider's events, a bounded context's reaction and soundness, a key's uniqueness, a working
/// set's view), and is written by a block of a domain crate. `Store` alone
/// is the contract the proofs assume of code they do not see: its conditions are what `execute`
/// relies on, and an adapter that keeps a bounded context in a database implements it, with
/// `Stored`, which says what the store holds and is the part of that contract `Store` stands on.
/// Its `Working` is a type of a domain crate, the working set `bounded_context!` writes over the
/// context's port (`ShopWorking<R: ShopPort>`); the port is a trait of the domain crate, not of
/// the frame, and the adapter implements it too, a body for each named method; a command's
/// identifier is the frame's own `store::CommandId`.
pub const PLAIN_TRAITS: [&str; 2] = ["Store", "Stored"];

/// The frame's traits an application crate implements; it implements none of the others.
///
/// `application::Said` is what a sender says of an external command, and `application::Outside`
/// the application's side of the systems outside a bounded context and of the clock: the two
/// traits of the layer above the domain, whose obligations Verus proves in the application
/// crate. Every other trait of the frame is the domain's, written by a block of a domain crate,
/// or the store's contract, which an adapter implements in a plain crate.
pub const APPLICATION_TRAITS: [&str; 2] = ["Outside", "Said"];

/// Whether a plain crate may not implement the trait of this name: a trait of the frame not in
/// [`PLAIN_TRAITS`].
fn proved_only(name: &str) -> bool {
    FRAME_TRAITS.contains(&name) && !PLAIN_TRAITS.contains(&name)
}

/// Whether an application crate may not implement the trait of this name: a trait of the frame
/// not in [`APPLICATION_TRAITS`].
fn not_the_applications(name: &str) -> bool {
    FRAME_TRAITS.contains(&name) && !APPLICATION_TRAITS.contains(&name)
}

/// Whether a crate of a kind may not implement the frame's trait of a name: [`proved_only`] for a
/// plain crate, [`not_the_applications`] for an application crate.
type Refused = fn(&str) -> bool;

/// Whether the tool knows an item of the frame by this name: a plain crate and an application
/// crate may not rename to or from one.
fn frame_known(name: &str) -> bool {
    FRAME_TRAITS.contains(&name)
}

/// The packages a domain crate may depend on, besides the domain crates of its workspace: `vstd`,
/// the frame and the frame's macros.
pub const ALLOWED_DEPENDENCIES: [&str; 3] = [
    "vstd",
    crate::workspace::FRAME,
    crate::workspace::BLOCK_MACROS,
];

/// The packages an application crate may depend on, besides the domain crates of its workspace:
/// `vstd` and the frame. It is written by hand, so not on the frame's macros.
pub const APPLICATION_DEPENDENCIES: [&str; 2] = ["vstd", crate::workspace::FRAME];

/// The packages the frame's macros may depend on outside the frame's workspace, each pinned to
/// one version with `=`: the parser, the quoter and the tokens of procedural macros.
pub const MACRO_DEPENDENCIES: [&str; 3] = ["proc-macro2", "quote", "syn"];

/// The packages the frame may depend on.
pub const FRAME_DEPENDENCIES: [&str; 1] = ["vstd"];

/// The rules a proof depends on: with a finding of one of them, Verus proves less than the crate
/// ships or says (a part of a bounded context it never sees, kinds of event that are not the
/// events by name), a crate is treated otherwise by Verus than by the rules, or a block of a
/// domain stands where Verus does not verify it. `verify` runs every rule on the crates it
/// proves, and these on every other plain crate.
pub const PROOF_RULES: [&str; 11] = [
    "unparsed",
    "unverified",
    "blocks",
    "parts",
    "escapes",
    "hidden",
    "unstated",
    "declared",
    "plain",
    "patches",
    "provenance",
];

pub const RULES: [Rule; 22] = [
    Rule {
        name: "unparsed",
        holds: "Every .rs file of the crate parses as Verus, and in a domain crate every block \
                expands into what parses as Verus.",
        fine: "Every .rs file of the crate parses as Verus, inside and outside `verus!`, and in a \
               domain crate every block expands, with the frame's own `trustbelt-dsl`, into what \
               parses as Verus: a bounded context written in parts, gathered with its parts.",
        applies: &[Kind::Domain, Kind::Application, Kind::Plain, Kind::Frame],
        why: "A file the checker cannot read is a file it cannot check, so it is a finding and \
              never a pass.",
        reads: Reads::Source,
        accepted: UNPARSED_ACCEPTED,
        rejected: UNPARSED_REJECTED,
    },
    Rule {
        name: "unverified",
        holds: "Outside `verus!` a proved crate holds only `use`, `mod name;`, `extern crate`, \
                attributes, inner doc comments and the frame's blocks, and the compiler reads no \
                file the rules did not.",
        fine: "Outside `verus!`, a proved crate holds only `use`, `mod name;`, `extern crate`, \
               inner doc comments, attributes and, in a domain crate, the frame's blocks, so no \
               module written out in the file, not even a test module; no `mod` has `#[path]`; \
               nothing is brought in with `include!`, `include_str!` or `include_bytes!` and no \
               name is built with `concat_idents!`, with any path or under another name; no \
               `#[path]` inside a macro either; every `mod name;` names one file, and every .rs \
               file under the library's source directory is reached by a `mod` from the crate's \
               root; and the compiler read no file for the library that the rules did not check or \
               that lies outside the crate's directory (`trustbelt check` compares the dep-info of \
               the library Clippy built).",
        applies: &[Kind::Domain, Kind::Application, Kind::Frame],
        why: "Verus trusts what it does not see, so an implementation of a frame trait outside \
              the macro, or in a file the checker does not read as the compiler does, would be \
              an unproved promise; and a proved crate holds no test, because what a test would \
              show is proved, in a domain crate as a scenario.",
        reads: Reads::Source,
        accepted: UNVERIFIED_ACCEPTED,
        rejected: UNVERIFIED_REJECTED,
    },
    Rule {
        name: "blocks",
        holds: "A domain crate is written in the five blocks, at the top of a file, and by hand \
                only in proofs, helper formulas and the code of a formula inside `verus!`; each \
                name a block declares is declared once.",
        fine: "A domain crate is written in the frame's blocks: at the top of a file stand only \
               `value_objects!`, `aggregate!`, `command!`, `bounded_context!` and `scenario!` \
               through a path that is theirs (`trustbelt_macros::aggregate!`, or `aggregate!` with \
               `use trustbelt_macros::aggregate;` in the file, never renamed, never with `*`), \
               `use` lines, `mod name;` and `verus!`; no `macro_rules!`, no `@gathered` (the form \
               the blocks write to carry the parts of a bounded context to the block that declares \
               it), no `extern crate .. as` and no `use .. as` but `as _`; and inside `verus!` \
               written by hand only `proof fn` with a body (proofs and lemmas), `spec fn` with a \
               body (helpers), an executable `fn` that is the code of a formula (its one `ensures` \
               is `out == spec_f(a, b)`, `out` its result and `a, b` its parameters in order, none \
               taken by `&mut`), and `use` lines: no `impl`, no type, no constant, no trait, no \
               module and no macro item; inside a function or any other body written by hand, \
               inside `verus!` or not, no call of a block, by any path, and none of a macro whose \
               name begins `__part_` (what a part of a bounded context becomes), also inside \
               another macro (a `verus!` there `escapes` refuses); and read over all the files of \
               the crate, each name a block declares (a type of `value_objects!`, an aggregate, a \
               command, a bounded context, a scenario) is declared by that block alone, whatever \
               kind of block the other is and however it is spelled (`r#Payment` is `Payment`; a \
               part is named with its context, and `parts` refuses two parts of one context of one \
               name).",
        applies: &[Kind::Domain],
        why: "There is one way to write a domain: the blocks write every implementation of the \
              frame's traits and the tool reads what they write, so a block written by hand, or \
              a macro of the same name from elsewhere, would be code no rule read as the blocks \
              write it. What a block cannot write is a proof, which Verus checks whoever writes \
              it, or a formula; an executable function by hand gives exactly what its formula \
              says, so it decides nothing the formula does not. A block stands at the top of a \
              file, where the rules and the document read it: called inside a function, it is \
              read by none of them. Rust tells two blocks of one name apart by their modules, \
              but the rules, `trustbelt expand` and the document know a block by its name, so \
              a second block of that name would be read for the first, and the document would \
              show one of them for both; and a name given another with `use .. as` would show a \
              decoy under the name of what is used.",
        reads: Reads::Crate,
        accepted: BLOCKS_ACCEPTED,
        rejected: BLOCKS_REJECTED,
    },
    Rule {
        name: "taken",
        holds: "No name a block writes is a name the author declares too, or one another block \
                writes.",
        fine: "Read over all the files of a domain crate, no name a block takes is a name of the \
               author's too, or a name another block takes. A block takes the names of what it \
               writes at the top of the module: a bounded context takes `Actor`, `External`, \
               `ExternalKind`, `Internal`, `DomainEvent`, `Request`, `Rejection`, `Awaited`, \
               `<Context>Working`, `<Context>Port`, `<Context>InMemory`, `<Context>Invariant` and \
               a formula of each invariant's name; an \
               aggregate takes `<Aggregate>Event`, `<Aggregate>Invariant` and the struct of each \
               state that holds something, `<State><Aggregate>` (`Open` of `Loan` is `OpenLoan`); \
               a command takes `<Command>Event`, `<Command>Kind`, `<Command>Error`, \
               `<Command>ErrorKind` and `<Command>Arrow`; a scenario takes its own name alone, for \
               its lemma and for the module beside it that holds the rest of what it writes \
               (`<scenario>::then`, `<scenario>::actor`, ..); a part, the macro it becomes. Among \
               the functions of a number of `value_objects!`, the formula of each operation, \
               `spec_<operation>`, is taken too. A name of the author's is a type of \
               `value_objects!`, a constant or an operation of a number, an aggregate, a command, \
               a bounded context, an invariant of a context, a \
               scenario, and a helper formula, a proof or the code of a formula written by hand. \
               The names come from the frame's `trustbelt-dsl`, from the functions its expansions \
               write them with; two blocks that declare one name are left to `blocks`, and two \
               functions written by hand to `named` and the compiler. A value of a crate of shared \
               values imported by its name into a file whose blocks take or declare that name, or \
               whose functions written by hand have it, is refused at the import.",
        applies: &[Kind::Domain],
        why: "Two items of one name are the compiler's \"defined multiple times\", at the block \
              that writes the second, with no word on which block takes the name or why: the \
              author meets a name they never wrote. Read before the compiler, the clash is \
              named at the author's line with the block that takes the name, what it writes \
              under it and what to rename. The rules, the document and the files of a crate \
              written in parts, which import one module's names into another, know a name of \
              the crate as one thing. The compiler refuses every such clash, so Verus never \
              proves a crate that has one, and `verify` does not run this rule.",
        reads: Reads::Crate,
        accepted: TAKEN_ACCEPTED,
        rejected: TAKEN_REJECTED,
    },
    Rule {
        name: "conditions",
        holds: "An implementation of a trait writes no `requires`, `recommends`, `ensures` or \
                `returns` on its functions.",
        fine: "The frame's traits own every condition. In a domain crate the blocks write every \
               implementation (`blocks` refuses an `impl` by hand), so there this rule reads what \
               they become, and a finding of it is a defect of a macro; in the frame and in an \
               application crate it reads the implementations written by hand.",
        applies: &[Kind::Frame, Kind::Domain, Kind::Application],
        why: "The frame's traits own every condition; Verus refuses an added `requires` but \
              accepts an added `ensures`, which would let an implementation promise what no \
              caller relies on.",
        reads: Reads::Source,
        accepted: CONDITIONS_ACCEPTED,
        rejected: CONDITIONS_REJECTED,
    },
    Rule {
        name: "escapes",
        holds: "No `assume`, `admit`, `assume_specification` or `axiom fn`, no attribute outside a \
                short list, no lint loosened, no test, and no `verus!` inside a body.",
        fine: "No `assume`, `admit`, `assume_specification` or `axiom fn`, and no attribute but \
               cfg, cfg_attr, deny, derive, doc, forbid and trigger, written as one name, and \
               `verifier::` with accept_recursive_types, custom_err, loop_isolation, opaque, \
               reject_recursive_types, rlimit, spinoff_prover or type_invariant, and in the frame \
               alone `diagnostic::on_unimplemented`; `custom_err` not on a clause of `ensures`, \
               which Verus hides from the lemmas that call it; so no `#[allow]`, `#[expect]` or \
               `#[warn]`, which loosen a lint (inside `#[cfg_attr]` the rule `hidden` refuses \
               them), and no `#[test]`, `#[bench]`, `#[should_panic]` or `#[ignore]`, with any \
               path; and no `verus!` inside a function or any other body, whose inside no rule \
               reads.",
        applies: &[Kind::Domain, Kind::Application, Kind::Frame],
        why: "Every other Verus attribute, whatever path it is written with, can make Verus \
              trust instead of prove; this backs `--no-cheating` up in the source, where a \
              reviewer reads it. A test is code no proof covers, and a proved crate holds \
              none: what it would show is proved, in a domain crate as a scenario. The frame's \
              traits carry the message the compiler prints when one is not implemented, which \
              proves nothing \
              and hides nothing; `custom_err` is the message Verus prints where the condition it \
              stands on fails, which Verus proves as it would without it, and which the blocks \
              write at the author's line. A lint starts at its tightest, and loosening one is a \
              person's decision, made in the workspace's lint table where it is seen. The rules \
              read the inside of `verus!` where it stands as an item; inside a body an `assume`, \
              an `impl` or a block would pass them unseen.",
        reads: Reads::Source,
        accepted: ESCAPES_ACCEPTED,
        rejected: ESCAPES_REJECTED,
    },
    Rule {
        name: "hidden",
        holds: "No condition of the build (`#[cfg]`, `cfg!`, `env!`, `debug_assert!`, ..) but \
                `#[cfg(verus_only)]` on what the plain build erases, and what it imports stands \
                only where the plain build erases it.",
        fine: "No `#[cfg(...)]`, `#[cfg_attr(...)]`, `cfg!`, `cfg_match!`, `cfg_select!`, `env!`, \
               `option_env!`, `debug_assert!`, `debug_assert_eq!`, `debug_assert_ne!`, `file!`, \
               `line!`, `column!`, `module_path!` or `is_..._feature_detected!`, written with any \
               path, under another name or inside other macros, except `#[cfg(verus_only)]` on a \
               `use` and on a module written inline that holds only imports, `spec fn`s and `proof \
               fn`s, which the plain build erases whole (what a `scenario!` writes beside its \
               lemma, whose `use super::*;` the plain build never reads), so no `#[cfg(test)]` on \
               anything, a block's call among them; that `#[cfg(verus_only)]` imports names \
               without `as` and never `*`, from `vstd`, the frame, a crate of shared values the \
               crate depends on (in an application crate, a domain crate it depends on), or a \
               path from `crate`: from `crate` a name the crate declares \
               once, from the others one it does not declare, in a crate with no `*` import but \
               `vstd::prelude::*` in any file; a name it imports stands, in the file's text and in \
               what the file's blocks become, only where the plain build erases it: in a `spec fn` \
               or a `proof fn`, a `requires`, `ensures`, `invariant` or `decreases`, a `proof { .. \
               }`, an `assert(..)`, a `reveal`, a `let ghost` or the value of a `Ghost(..)`, never \
               in executable code (a body, the types of an executable signature, `Ghost<..>` among \
               them, a struct, an `impl`, the arguments of a macro such as `assert!`); and no \
               `use` or `extern crate` renames `std`, `core` or `alloc`, or imports everything \
               from one with `*`.",
        applies: &[Kind::Domain, Kind::Application, Kind::Frame],
        why: "A condition of the build, or a value of how, where or on what it is built, can \
              hide code from Verus and ship it in the plain build, so what is proved would not be \
              what runs; code only a test build compiles is a test, which a proved crate does not \
              hold (what it would show is proved, in a domain crate as a scenario); and the rules \
              know these macros \
              by their names, which a renamed standard library could hide. A name imported \
              under `#[cfg(verus_only)]` is bound when Verus builds the crate and not in the \
              plain build, which finds it elsewhere, in a prelude, a `*` import or not at all: \
              where the plain build erases the code it is never looked up, and anywhere else \
              Verus could prove one function and the plain build call another.",
        reads: Reads::Source,
        accepted: HIDDEN_ACCEPTED,
        rejected: HIDDEN_REJECTED,
    },
    Rule {
        name: "wildcards",
        holds: "No `match` arm, no position of a tuple an arm matches, and no field of a variant \
                another arm names a case in, catches every remaining case: `_`, or a plain name.",
        fine: "No `match` has an arm that catches every remaining case: `_`, or a plain name such \
               as `other` or `Rest` (`None` aside, a name in a pattern is written with its path), \
               also behind `&`, in parentheses or as a tuple or slice of them; and no position of \
               a tuple an arm matches is such a pattern, whether the tuple is built on the spot or \
               not; nor is a field of a variant where another arm of the same `match` names a \
               case (`Some(Stage::Open)`, then `Some(_)`).",
        applies: &[Kind::Domain, Kind::Application, Kind::Frame],
        why: "Every case is named, so a new variant fails the build until someone decides what \
              it means.",
        reads: Reads::Source,
        accepted: WILDCARDS_ACCEPTED,
        rejected: WILDCARDS_REJECTED,
    },
    Rule {
        name: "literals",
        holds: "No bare number or text in a domain crate but in `value_objects!`, where each gets \
                its type and its name, and where the grammar of the blocks takes one, as in \
                example data (`OrderId(7)`).",
        fine: "No bare number or text in a domain crate but in `value_objects!`, where each gets \
               its type and its name, and where the grammar of the blocks takes one: an integer in \
               `steps left` of `aggregate!` (a measure, counted in `nat`), and in example data \
               (`examples` of `command!`, the value after `refuses` beside an invariant in \
               `aggregate!` and in `bounded_context!`, and `scenario!`) the one \
               number inside a \
               number of `value_objects!`, of the crate or of a crate of shared values it depends \
               on, `OrderId(7)`, and the one text inside a text, `Address(\"12 Mill Lane\")`, of \
               at most the 255 bytes a text holds; a list of example data is written with at most \
               the elements it holds (`Lines([..])`, at most 10 for `Lines(List<Line>, at most \
               10);`), since Verus reads no more of it; and by hand inside `verus!` only in a \
               `proof fn`, as an index or a fuel. `true` and `false` are no numbers, and an \
               attribute's literal is no number of the domain. Of types, the blocks themselves \
               refuse a bare one where a domain holds a value (`paid: bool`, spelled raw `r#bool` \
               too, `wrapped: Option<()>`, `attempts: u8`, `Flag(bool)`), at the type.",
        applies: &[Kind::Domain],
        why: "Every number and text of a domain has a business meaning, and two of different \
              meanings must not mix: a bare `3` in a decision says nothing of what it counts, \
              and compares with any other number. A constant of a type of `value_objects!` says \
              both, once, and the compiler keeps types apart.",
        reads: Reads::Crate,
        accepted: LITERALS_ACCEPTED,
        rejected: LITERALS_REJECTED,
    },
    Rule {
        name: "inside",
        holds: "Outside `value_objects!` and the proofs, no value is taken apart (`.0`) or built \
                from a bare number (`OrderId(n)`), but in example data.",
        fine: "Outside `value_objects!`, no value is taken apart or built from a bare number: no \
               field by its position (`.0`) in a block's text or in a helper or formula written by \
               hand, and no number, text or list of `value_objects!`, of the crate or of a crate \
               of shared values it depends on, written `T(..)` there, as a call or a pattern, with \
               anything inside but what example data writes: the one number of a number \
               (`OrderId(7)`), the one text of a text (`Address(\"12 Mill Lane\")`) and the \
               elements of a list in brackets (`Lines([..])`), which no number or text takes. A \
               `proof fn` may do both: it runs nowhere, and takes apart the frame's pairs, such as \
               the bounded context and what happened that `step` gives.",
        applies: &[Kind::Domain],
        why: "A value's number is its own: once taken out it is a bare number again, which mixes \
              with numbers of other meanings, and one built from a bare number has no meaning \
              the type checked. What a value can do is an operation of it in `value_objects!`, \
              written once as formula and as code, which Verus proves equal.",
        reads: Reads::Crate,
        accepted: INSIDE_ACCEPTED,
        rejected: INSIDE_REJECTED,
    },
    Rule {
        name: "named",
        holds: "What a block names stands in the crate and fits: a proof after `proved by` is a \
                `proof fn`, a scenario after `shown by` or `after` a `scenario!` that can stand \
                there; every proof and helper by hand is used.",
        fine: "A proof a row of `commands` of `bounded_context!` names after `proved by` \
               (`proved by lemma_..`) is a `proof fn` written by hand in the crate, where a row \
               without it names none since the block writes the lemma of its one step; so is a \
               lemma an arrow of `command!`, a command of `handles` or a row of `steps left` of \
               `aggregate!`, or an operation of `value_objects!` names after `proved by`, which \
               gives Verus an argument for the obligation the block still asserts there; a \
               scenario it names after `shown by` is a `scenario!` of the \
               crate that starts from the context before anything happened (`given: initial`) or \
               after another (`given: after <scenario>`), not from a context supposed (`given: \
               supposing ..`), and whose `when` sends the command it is named for and whose ending \
               is `then` with at least one event; a scenario `after` names is a `scenario!` of the \
               crate that ends in `then` and does not start from a context supposed, and no chain \
               of `after` comes back to where it started, so that every such chain starts from the \
               initial context; a scenario writes the key of the aggregate its command is sent to \
               (`RecordPayment(OrderId(7)) { .. }`) exactly when the context holds that aggregate \
               in a table, and none for an aggregate alone (`Adjust { .. }`); and every `proof fn` \
               written by hand is named by a block, or is a lemma that a proof a block names uses, \
               directly or through other lemmas. A `broadcast use` written outside any function is \
               a use by every block and every proof of its file, as Verus gives it to the whole \
               module. Every `spec fn` written by hand is either called by a block's text, \
               directly, through another `spec fn` or through the code of a formula, and then has \
               a doc comment, or used, directly or through another `spec fn`, by a proof that is \
               named or used so, or by the code of a formula. A `spec fn` is called wherever its \
               name stands in a block's text or a helper's, however it is written (`f(x)`, \
               `(f)(x)`, `seq![f(x)]`, passed as a value), but after `.`; each `spec fn` and code \
               of a formula written by hand has a name of its own in the crate, and no `spec fn` \
               has the name of what the crate imports from another crate. In a crate of shared \
               values every `spec fn` is offered to the contexts that depend on it, and has a doc \
               comment, whether a block of its own calls it or not; a block may call a helper of a \
               crate of shared values the crate depends on, which the document prints with that \
               crate's name. A context a `scenario!` supposes after another scenario (`rest: \
               after <scenario>`) names a scenario of the crate that ends in `then` and starts \
               from a context reached.",
        applies: &[Kind::Domain],
        why: "What a block names it relies on, and a name that stands for nothing is a build \
              error that does not say what to write; a proof that nothing relies on proves \
              nothing the domain needs, and is either a lemma whose user is missing or a proof \
              left behind. A formula a block calls is part of the block's statement, so \
              `DOMAIN.md` prints it, with its doc comment, and a change of it shows in the \
              document; a formula only proofs or its code use is a tool of those and is not \
              printed; \
              one nothing uses is either a statement whose block is missing or a formula left \
              behind. The document and this rule know a formula by its name, so a second of one \
              name, in another module, would be printed for the one a block calls. A scenario \
              that starts after another is proved reached from the endings of the scenarios \
              before it, so the one it names must give an ending, and the history must start \
              somewhere; an example that starts from a context supposed would let a command be \
              shown carried out only where no command leads, which `example_is_carried` refuses \
              in Verus's words. A scenario does not know the fields of its context, so of a \
              field left out with no `rest` the compiler says only \"missing field\", and only \
              where Verus builds the crate, and of a `rest` that covers nothing, a second way \
              to write the same context, nothing.",
        reads: Reads::Crate,
        accepted: NAMED_ACCEPTED,
        rejected: NAMED_REJECTED,
    },
    Rule {
        name: "reached",
        holds: "Every state, command, internal command and aggregate is reached, no arrow leaves a \
                terminal state, and every row of `policies` that issues something has its event in \
                a scenario's `events`.",
        fine: "In a crate that holds a `bounded_context!`, read over all its blocks: every state \
               of an aggregate is the state `initial` builds or the state an arrow of a command \
               that changes the aggregate leads to, from a state reached so from `initial`; no \
               arrow starts at a terminal state of its process; every command is carried by a \
               routed command of the bounded context; every internal command is issued by a row of \
               `policies` (`now` or `attempt`); every aggregate is held by a table or a field of \
               the bounded context; and every row of `policies` that issues something (`now`, \
               `attempt`, `outside` or `later`; not `nothing`) has its event, of that command on \
               that aggregate, in the `events` of a `scenario!` of the crate that ends in `then`, \
               wherever it starts. A context written in parts is read as the same context in one \
               block, gathered from the parts its `parts` names (the rule `parts` holds those). It \
               reads arrows that are drawn, not taken: an arrow no decision gives (which Verus \
               refuses for want of an example) or no chain of commands reaches (one walked only by \
               the `examples` of its `command!`, which write the aggregate out) still counts; and it \
               does not read the blocks of another crate. It speaks once no finding of `unparsed`, \
               `unverified`, `parts`, `known` or `named` stands in the crate: while one does, a \
               block, a file or a name it reads is not what the author meant, and what it would \
               find unreached is most often that mistake seen from elsewhere, at an earlier line.",
        applies: &[Kind::Domain],
        why: "A state, a command, a routed command or an aggregate that nothing reaches is a \
              statement that never applies: an example can walk an arrow out of a state no chain \
              reaches, an invariant no value satisfies can stand on a state nothing leads to, \
              and Verus proves them all the same, so the blocks read as if they said more than \
              they do. An arrow out of a terminal state cannot lower the steps left; the rule says so \
              at the arrow, where it is written, before Verus says it at the aggregate. An \
              invariant sees only the context, never what a command sends or puts off, so a \
              request dropped from a row of `policies` (the lender's pay-out after a loan opens) \
              passes every invariant; a scenario whose `events` names the row's event states the \
              whole chain, and Verus proves its `events`, `sent` and `later` exactly, so what the \
              row issues stands in them: a request or a command put off dropped from it fails \
              the scenario, and so does a command issued at once that gives an event there. One \
              scenario of an event is enough, whatever the event carries and \
              however many arrows it has: the row is one list, the same for all of them. A row \
              no scenario shows is still proved as written, so `verify` does not refuse it.",
        reads: Reads::Crate,
        accepted: REACHED_ACCEPTED,
        rejected: REACHED_REJECTED,
    },
    Rule {
        name: "known",
        holds: "Each name one block uses of another is one the other declares, written as it \
                declares it: an aggregate, a command, an event, a state, a field, a table, an \
                actor, a request, an operation of a value.",
        fine: "In a crate that holds a `bounded_context!`, read over all its blocks together with \
               the blocks' own parsers, each name one block uses of another is one the other \
               declares, written as it declares it: a command `creates` or `changes` an \
               `aggregate!` of the crate that names it in `handles`, and each command `handles` \
               names is a `command!` that changes it; the context routes a command that creates \
               `creates <table>` and one that changes `on <table>`; each event of a command of an \
               aggregate the context holds has its row in `policies`, and each row names a command \
               that changes the aggregate of its group, one of its events, and only fields that \
               event carries; `decide` names each state of its aggregate, or, for a command that \
               creates, its initial state alone; each state that `decide`, an arrow, an example, a \
               fact, a row of `waiting` or a context written out names is a state of the aggregate \
               there, written as it holds (in a pattern, a name bound only to a state that holds \
               something; as a value, with each field it holds and no other), a fact's `match` \
               names each state, and a \
               row reads through the name it binds only fields each of its states holds, with one \
               type; each arrow of a command is a way of `may become` of its aggregate; a command \
               written in an example, in a row of `policies` or in a scenario has each of its \
               fields and no other (by its name alone when it carries none), and `decide`, a permit or a fact reads only fields of its \
               command; each table holds an `aggregate!` of the crate (in a crate that declares \
               one; in one that declares none, the compiler says it), and each command is routed \
               to a table of the aggregate it changes; a permit that names its actor by a field of \
               the command or by its key names one of the type the actor carries, and a field it \
               names is read by the command's `decide` (in a condition, or in the value of an \
               event) or by the fact on its row, since otherwise the sender names themselves and \
               the permit holds nothing; a command that declares a field `from facts` is routed \
               `external`, with a fact that reads each of them, and no row of `policies` issues \
               it; a fact reads a field `from facts` of its command and says what each equals, in \
               one form, `(command.f == Case) == <condition>` or `command.f == <value>`, whose \
               other side reads the context and no field `from facts`, alone or under `&&`, \
               parentheses, an arm of a `match` or a branch of `if`, and that on every way \
               through it says once what each equals (no arm `true`, none that leaves out a \
               field another says), `(command.f == Case) == <condition>` only on a field whose \
               type is a choice of two variants that carry nothing; each state of an aggregate a table holds by key, but its \
               initial and its terminal ones, has a row of `waiting`, which names what it waits \
               for or says `nothing`, and no row names the initial or a terminal state, which \
               follow from the aggregate; an invariant of \
               the context reads with `.has(..)` and `.at(..)` only tables of the context, and \
               names after `.at(..) is` a state of the table's aggregate; the type of each field \
               of a state, a command, an event and an error is no aggregate, command or bounded \
               context of the crate; and a scenario's actor is an actor of the context, written \
               with a value exactly when it carries one, and one of the type it carries, its \
               command an external command of the context, under a key of its table's type, each \
               field of a context it writes out a field of the context, each key of a table of the \
               table's type and each state named with its aggregate, each line of `events` an \
               aggregate the context holds (with a key exactly when a table holds it), a command \
               that changes it, one of its events and exactly what that event carries, each \
               request of `sent` a request with one value for each type it holds, each command of \
               `later` an external command with one of the frame's reasons, the error of \
               `rejected` an error of its command with exactly what it carries, and `reply: \
               Waiting(..)` a row of `waiting` with one value for each type it holds. In any \
               crate, each operation a block calls on a value whose type the blocks state (a \
               field of the command, a field of a state, in its invariant or through the name a \
               row binds, `self` and a parameter of an operation of `value_objects!`, a closure's \
               parameter written with its type, and the result of such a call where the \
               operation's type is a value) is one the value has: an operation its number \
               declares, or the frame's of a list; a record, a choice and a text have none, and \
               inside an operation of a number, `self` stands for the integer it holds; where the \
               type is not known so, the compiler speaks. A row of \
               `policies` that names an event its command does not have is reported at the row, \
               and the events of that command are not reported as without a row, since the row is \
               most likely one of them misspelled.",
        applies: &[Kind::Domain],
        why: "A block is a macro and sees only its own text, so a mistake between two blocks \
              is found by the compiler, in its own words, often at another block than the one \
              to change and sometimes with a help the project refuses (a wildcard arm), and in \
              a scenario, which the plain build erases, only when Verus builds the crate; read \
              before the compiler, it is said at the author's line in the words of the blocks, \
              with what to write. What lies within one block the block refuses itself \
              (`bounded_context!` an actor of `sent by`, a request or a table of `waiting`, a \
              command or a request a row of `policies` issues and the reason after `because`; \
              `aggregate!` a state of `steps left` or `may become`), and what another rule holds it \
              holds (`named` the key a scenario writes and a table it leaves unnamed, `reached` \
              a command nothing routes and an aggregate nothing holds). The compiler or Verus \
              refuses a crate with any of these mistakes but one of a fact, a field `from facts` \
              the fact says nothing of, which the reading leaves as it came; so Verus proves \
              none of the others, and `verify` does not run this rule. A mistake of a fact the \
              block refuses in its own \
              words, since it writes the reading of the fact's fields, which needs a fact that \
              says what each equals on every way through it, and the compiler at the case of a \
              field that is no choice of two (`decider::ChoiceOfTwo`); but the rule says which \
              field is `from facts`, and names the variants. Each such fact would mislead: one \
              on the context alone rejects a command where no `decide`, error or example says \
              so, one that says only when a field may be a value (`command.f == Free || ..`) \
              leaves it free, and so does one that says nothing of a field in some state, or \
              says when a field of three variants is one of them, where a `decide` that accepts \
              would read a value no fact holds.",
        reads: Reads::Crate,
        accepted: KNOWN_ACCEPTED,
        rejected: KNOWN_REJECTED,
    },
    Rule {
        name: "parts",
        holds: "Every part a `parts` names is a block of the crate in the module it names, every \
                part is named by its context's `parts`, and no two parts of a context share a \
                name.",
        fine: "In a domain crate, read over all its files: every part a `parts` of a \
               `bounded_context!` names is a block of the crate, `part <name> of <Context>;`, in \
               the module its path names; every part is of a context the crate declares, and named \
               in `parts` of that context; and no two parts of one context have one name.",
        applies: &[Kind::Domain],
        why: "A part is read only by the block that declares its context, which gathers the \
              parts its `parts` names, each by its name: a part nothing names, a part of a \
              context the crate does not declare, and one of two parts of one name are text \
              that never reaches Verus, so their commands, invariants and proofs would read as \
              proved and be proved by nothing; `verify` refuses them before Verus runs for \
              that reason. A path in `parts` to no part, or to the wrong module, fails the build \
              with only \"cannot find macro\".",
        reads: Reads::Crate,
        accepted: PARTS_ACCEPTED,
        rejected: PARTS_REJECTED,
    },
    Rule {
        name: "unstated",
        holds: "In what a block becomes, the kinds the frame counts (of events, arrows, errors and \
                external commands) are those things by name, and a command `meets` the aggregate \
                `step` decides it on.",
        fine: "In what a block becomes, the variants of a `Decider`'s `type Kind`, an enum of the \
               block, are those of `type Event`, an enum of the block, by name, and `kind` gives \
               each event the kind of its own name in one arm of a `match`; `type Arrow` is an \
               enum of the block with at least one variant, none carrying anything, `arrow_kind` \
               gives each arrow in one arm the kind it is named for (`Paid` for the one arrow of \
               `Paid`, `Expired` for `ExpiredFromQuoted`), each kind is the kind of an arrow, and \
               `along` holds an arrow named for the state it starts from to start there (`before \
               is Quoted`); a decider's `type Error` is the frame's `NoError`, and then so is its \
               `type ErrorKind`, or an enum of the block with at least one variant, whose variants \
               may carry data, and then `type ErrorKind` is an enum of unit variants of the same \
               names, which `error_kind` gives each error in one arm of a `match`, of its own \
               name; and a bounded context's `type ExternalKind` is such an enum with one variant \
               for each variant of its `type External`, of the same name, which `external_kind` \
               gives each command in an arm of its own; and the `meets` of an external command's \
               `Meets` is the aggregate the arm of `step` for that command hands it to: what the \
               command's table holds under its key, the aggregate's `initial()` where the key is \
               free for a command that creates one, or the aggregate alone for a command on one \
               (`Some(self.book)`).",
        applies: &[Kind::Domain],
        why: "The frame proves that every arrow is walked, which says that every event \
              happens only when the kinds are the events by name and each kind is the kind of an \
              arrow, and that every arrow drawn is walked only when each arrow is of the kind \
              and from the state it is named for. It asks one example for each kind of error, \
              which is one for each reason to reject only when the kinds are the errors by \
              name; and one carried example for each kind of external command, which is one \
              for each command only when the kinds are the commands by name. Verus cannot state \
              these in a trait, since they are about names. A scenario that names the error its \
              command is rejected with reads it in the aggregate the command `meets`, which says \
              why the bounded context rejected it only when it is the aggregate `step` decides \
              in. The frame's `Meets` proves that `step` rejects the command exactly where the \
              decision on that aggregate does, but no decision tells the aggregate stored from \
              one made up where none is stored in which the command is always rejected, so this \
              rule also holds the table and the key `meets` reads. The blocks' grammar holds them \
              all, and this rule holds them in what Verus is given, so a defect of a macro is \
              found here and not trusted.",
        reads: Reads::Expansion,
        accepted: UNSTATED_ACCEPTED,
        rejected: UNSTATED_REJECTED,
    },
    Rule {
        name: "manifest",
        holds: "A proved crate depends on what its kind may alone (a domain crate on `vstd`, the \
                frame, its macros and crates of shared values), for every build, has one target \
                and takes the workspace's lints.",
        fine: "A domain crate depends only on `vstd`, `trustbelt-domain`, `trustbelt-macros` and \
               crates of shared values of its workspace (domain crates that hold no `aggregate!`, \
               `command!`, `bounded_context!` or `scenario!`: `value_objects!` alone, beside the \
               helper formulas over its values), each under its own name, for every build: no \
               `[dev-dependencies]` and no dependency under `[target]`; has the library as its \
               only target, with no test, bench, example or binary, no build script and no \
               features; takes its lints from the workspace with `[lints] workspace = true` and \
               nothing else; and has no key in `[package.metadata.trustbelt]` but `layer`, which \
               the rule `declared` holds, since the tool reads no other. No domain crate depends \
               on an application crate. An application crate is held to the same, but depends on \
               `vstd`, `trustbelt-domain` and the domain crates of its workspace alone, crates of \
               shared values among them, and not on `trustbelt-macros`: it is written by hand, \
               and the forms of an application are not built. The frame is held to the same, but \
               depends on `vstd` alone; the frame's macros too, but depend on `proc-macro2`, \
               `quote` and `syn` alone, each pinned with `=`, and `trustbelt-macros` on \
               `trustbelt-dsl`.",
        applies: &[Kind::Domain, Kind::Application, Kind::Frame, Kind::Macros],
        why: "A domain needs no I/O, clock or randomness, a build script, a feature or a \
              dependency of some builds only would let the build differ from what Verus proved, \
              a domain crate holds no test (what a test would show is proved as a scenario), a \
              bounded context reads nothing of another but the values both share (what one \
              wants of the other leaves as a request, which an external command of the other \
              answers), the layers stand one way, an application above the domains it connects \
              to the world and no domain on an application, so that no rule of the business rests \
              on the code that connects it, a \
              lint loosened in the crate is loosened where no one looks, and a key the tool \
              does not read promises a check that does not run.",
        reads: Reads::Manifest,
        accepted: MANIFEST_ACCEPTED,
        rejected: MANIFEST_REJECTED,
    },
    Rule {
        name: "declared",
        holds: "`[package.metadata.verus]` of a crate's manifest holds `verify` alone, as `true` \
                or `false`; the frame's sets `verify = true`, and the frame's macros' do not.",
        fine: "`[package.metadata.verus]` of a crate's manifest holds `verify` alone, as `true` or \
               `false`; the frame's sets `verify = true`, and the frame's macros' do not. The line \
               `layer` of `[package.metadata.trustbelt]`, which makes a proved crate an \
               application crate, says `\"application\"` or is not written, and stands only beside \
               `verify = true`, in a crate other than the frame and its macros.",
        applies: &[
            Kind::Domain,
            Kind::Application,
            Kind::Plain,
            Kind::Frame,
            Kind::Macros,
        ],
        why: "`cargo verus` reads this table to decide which crates it verifies, and how, and the \
              rules read the same key to decide which crates are proved; any other key (such \
              as `is-vstd` or `no-vstd`) would change what Verus does with the crate behind the \
              rules' back, and a frame that is not verified proves nothing a domain relies on. \
              The line `layer` decides which rules hold a proved crate: one that names no layer \
              the tool knows, or stands in a crate nothing proves, would promise a kind the crate \
              does not have.",
        reads: Reads::Manifest,
        accepted: DECLARED_ACCEPTED,
        rejected: DECLARED_REJECTED,
    },
    Rule {
        name: "plain",
        holds: "A plain crate implements no trait of the frame but `Store` and `Stored`, and calls \
                none of the frame's blocks, under any name or path.",
        fine: "A plain crate, one Verus does not verify that reaches the frame, implements no \
               trait of the frame but `Store` and `Stored`, and beside them the port of a \
               bounded context, the trait of named methods its `bounded_context!` writes \
               (`ShopPort`), which is the domain's and holds no proof, and the traits an \
               application crate declares, its ports to the world, the systems outside and the \
               reads; not the frame's `Said` and `Outside`, which an application crate \
               implements, where Verus proves them; it may call what a domain or an application \
               crate offers; calls no block of the frame (each \
               writes such implementations) and reaches none under any name: no dependency on \
               `trustbelt-macros`, under any name, and `trustbelt_macros` in no `use`, `extern \
               crate`, path or macro, at any depth of modules; and writes nothing that would hide \
               such an implementation from the rules: no `as` rename of an item of the frame or to \
               or from a frame trait's name, no `#[path]` on a `mod`, no `include!`, and no \
               attribute or macro that names a frame trait it may not implement.",
        applies: &[Kind::Plain],
        why: "In a crate Verus does not verify, the obligations of a trait are erased and nothing \
              proves them, so a block of the domain written there would pass for proved; `Store` \
              is the one contract the proofs assume of code they do not see, which an adapter \
              implements, with the port of its context, each named method held to its `ensures` \
              by the conformance run as the rest of the contract is, and a port an application \
              crate declares is such a contract too, which the application's proofs assume of \
              the adapter that implements it. A crate of tests, a store or an adapter may otherwise depend on the \
              frame, hold tests and depend on any crate.",
        reads: Reads::Source,
        accepted: PLAIN_ACCEPTED,
        rejected: PLAIN_REJECTED,
    },
    Rule {
        name: "application",
        holds: "An application crate implements no trait of the frame but `Said` and `Outside`, \
                and calls none of the frame's blocks, under any name or path.",
        fine: "An application crate, written by hand inside `verus!` above the domain crates it \
               depends on, implements of the frame's traits `application::Said`, what a sender \
               says of an external command, and `application::Outside`, its side of the systems \
               outside and of the clock, alone, and beside them any trait of its own, such as a \
               port it declares for the world, the systems outside or the reads, which a plain \
               crate implements; calls no block of the frame and reaches none under any name: \
               `trustbelt_macros` in no `use`, `extern crate`, path or macro, and no macro named \
               as a block (`aggregate!`) by any path, at the top of a file, inside `verus!` or in \
               a body; and writes nothing that would hide such an implementation from the rules: \
               no `as` rename of an item of the frame or to or from a frame trait's name, and no \
               attribute or macro that names a frame trait it may not implement. That it does not \
               depend on `trustbelt-macros` the rule `manifest` holds.",
        applies: &[Kind::Application],
        why: "The domain is written in the blocks of a domain crate, where the rules read every \
              implementation of the frame's traits as a block writes it and the document shows \
              it: an `impl Decider` or a block in an application crate would be a second domain, \
              which Verus proves and no rule of the domain reads and no document shows. The forms \
              of an application are not built, so it is written by hand, as the frame is, and \
              held to the rules the frame is held to; of the frame's traits `Said` and `Outside` \
              are its own, and Verus proves their obligations there.",
        reads: Reads::Source,
        accepted: APPLICATION_ACCEPTED,
        rejected: APPLICATION_REJECTED,
    },
    Rule {
        name: "patches",
        holds: "The workspace's root manifest has no `[patch]` and no `[replace]`.",
        fine: "",
        applies: &[],
        why: "Either puts another package in place of the one the manifests name, for every \
              crate of the workspace and for Verus too, and `--no-cheating` does not reach a \
              dependency: a patched `vstd` with a lemma that proves `false` passed every gate.",
        reads: Reads::RootManifest,
        accepted: PATCHES_ACCEPTED,
        rejected: PATCHES_REJECTED,
    },
    Rule {
        name: "provenance",
        holds: "In `Cargo.lock`, every package a proved crate builds on is of the workspace or \
                from crates.io with a checksum, the frame's macros are of the frame's version, and \
                `vstd` is at the pinned version.",
        fine: "In `Cargo.lock`, every package a proved crate builds on, at any depth, is a proved \
               crate of the workspace, one of the frame's macros as a member of the workspace that \
               holds the frame, or comes from crates.io with a checksum; a package named as the \
               frame's macros (`trustbelt-macros`, `trustbelt-dsl`) that comes from crates.io is \
               of the frame's version; and `vstd` is at the version pinned in \
               `[workspace.metadata.trustbelt.verus] vstd`.",
        applies: &[],
        why: "What Verus proves a domain with is what it is built with: a path, a git \
              repository or another registry can hold any code under the name `vstd`, \
              `--no-cheating` does not reach a dependency, and a version published on crates.io \
              cannot change, which its checksum holds. The frame's macros write what Verus is \
              given and the rules read what the tool's own copy of them writes: a crate of the \
              author's own under their name would write something else, and on crates.io the \
              names belong to the frame's maintainers.",
        reads: Reads::Lockfile,
        accepted: PROVENANCE_ACCEPTED,
        rejected: PROVENANCE_REJECTED,
    },
    Rule {
        name: "macros",
        holds: "The frame's macros the workspace builds its blocks with are, byte for byte, the \
                ones this tool was built with; `check`, `verify`, `expand` and `document` refuse \
                to run otherwise.",
        fine: "The frame's macros the workspace builds its blocks with are the ones this tool was \
               built with, read where cargo builds them from (a member's directory, or the source \
               of a release from crates.io that the lockfile holds with its checksum): each \
               `trustbelt-macros` of the workspace's graph is a procedural-macro library, \
               `src/lib.rs` alone, that depends on `trustbelt-dsl` alone and hands each block to \
               the function of its name there and does nothing else, its doc comments aside; and \
               the manifest and every `.rs` file of the `trustbelt-dsl` it builds on are, byte for \
               byte, the files this tool's own `trustbelt-dsl` was built from, none missing and \
               none added. `check`, `verify`, `expand` and `document` refuse to run on a workspace \
               with a finding of it.",
        applies: &[],
        why: "The rules, `trustbelt expand` and the document read what this tool's own copy of \
              the macros writes, and the compiler, and so Verus, builds what the workspace's \
              write: the two are one expansion only when they are one text, which a stale build \
              of the tool, a release of the tool other than the one the lockfile names, or \
              crates of the workspace's own under the macros' names would break, and then every \
              rule would read one block and Verus prove another.",
        reads: Reads::Macros,
        accepted: MACROS_ACCEPTED,
        rejected: MACROS_REJECTED,
    },
];

/// The rule of that name.
pub fn rule(name: &str) -> Option<&'static Rule> {
    RULES.iter().find(|rule| rule.name == name)
}

/// What `trustbelt rules` prints: every rule, the kinds of crate it holds for and what it holds,
/// and where the rest is.
pub fn listing() -> String {
    let mut out = String::new();
    for rule in &RULES {
        let kinds: Vec<&str> = rule.applies.iter().map(|kind| kind.name()).collect();
        let held = if kinds.is_empty() {
            "the workspace".to_string()
        } else {
            kinds.join(", ")
        };
        out.push_str(&format!(
            "{}\n  for:   {held}\n  holds: {}\n",
            rule.name, rule.holds
        ));
    }
    out.push_str("\n`trustbelt explain <rule>` says the rest: why, and a case it accepts and one it rejects.\n");
    out
}

/// What `trustbelt explain <rule>` prints: the rule, why, the kinds of crate it holds for, what it
/// reads, and a case it accepts and a case it rejects, each indented by four spaces.
pub fn explained(rule: &Rule) -> String {
    let reads = match rule.reads {
        Reads::Source => {
            "every file of the crate, as its `mod`s reach them from the roots of its targets, \
             inside `verus!` too, and in a domain crate what each of the frame's blocks becomes, \
             expanded by the frame's own `trustbelt-dsl`, a bounded context written in parts \
             gathered with its parts from the files of the crate"
        }
        Reads::Crate => {
            "every file of the crate together, as its `mod`s reach them from the roots of its \
             targets: the text of each block, and what is written by hand inside `verus!`"
        }
        Reads::Manifest => "the crate's Cargo.toml, as written and through cargo metadata",
        Reads::RootManifest => "the workspace's root Cargo.toml, as written",
        Reads::Lockfile => {
            "the workspace's Cargo.lock, as `cargo metadata` leaves it, from each proved crate \
             along its dependencies"
        }
        Reads::Expansion => {
            "what each block of a domain crate becomes, expanded by the frame's own \
             `trustbelt-dsl`, a bounded context written in parts gathered with its parts, as \
             `trustbelt expand` prints it"
        }
        Reads::Macros => {
            "the manifest and the `.rs` files of each `trustbelt-macros` and `trustbelt-dsl` the \
             workspace builds on, in the directory `cargo metadata` names for it, which is what \
             cargo compiles, and the manifest of each as `cargo metadata` reads it; and the files \
             this tool's `trustbelt-dsl` was built from"
        }
    };
    let kinds: Vec<&str> = rule.applies.iter().map(|kind| kind.described()).collect();
    let held = if kinds.is_empty() {
        "the workspace as a whole".to_string()
    } else {
        kinds.join("; ")
    };
    let mut out = format!("{}: {}\n\n", rule.name, rule.holds);
    if !rule.fine.is_empty() {
        out.push_str(&format!("In full: {}\n\n", rule.fine));
    }
    out.push_str(&format!(
        "Why: {}\nHolds for: {held}\nReads: {reads}\n",
        rule.why
    ));
    for (title, case) in [("Accepted", rule.accepted), ("Rejected", rule.rejected)] {
        out.push_str(&format!("\n{title}:\n\n"));
        for line in case.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                out.push_str(&format!("    {line}\n"));
            }
        }
    }
    out
}

/// A source file of a crate of a kind.
pub struct Source<'a> {
    pub path: &'a Path,
    pub text: &'a str,
    pub kind: Kind,
}

/// What the rules that read the crate together need to know of a file.
#[derive(Debug, Default)]
pub struct Facts {
    /// What the rules need of the text of each block of the frame the file calls.
    pub texts: Vec<crate::blocks::Text>,
    /// `T(..)` written by hand inside `verus!`, as a call or a pattern, with anything but one
    /// literal inside: `(line, T)`.
    pub wrapped: Vec<(usize, String)>,
    /// The proofs written by hand.
    pub proofs: Vec<Proof>,
    /// The lemmas a `broadcast use` written by hand outside any function names: Verus gives them
    /// to every proof and every block of the module, so each is used by all the file holds.
    pub broadcast: Vec<String>,
    /// What each `use` of the file binds.
    pub imports: Vec<Import>,
    /// The names of the items the file declares: modules, functions, types, traits, constants and
    /// statics.
    pub declared: Vec<String>,
    /// The module the file is, as a path from the crate's root names it (`["loan", "context"]`),
    /// when it is known: the rule `reached` holds a part to stand in the module `parts` names.
    pub module: Option<Vec<String>>,
    /// The helper formulas written by hand in a domain crate, and the formula of each code of a
    /// formula: what the document prints of them, and what the rule `named` holds.
    pub by_hand: trustbelt_dsl::document::ByHand,
    /// Each function written by hand at the top of `verus!` in a domain crate, with its line and
    /// what it is (a helper formula, a proof, the code of a formula), for the rule `taken`.
    pub hand_named: Vec<(String, usize, &'static str)>,
}

/// A proof written by hand: its line, its name, and the names its signature and body use.
pub type Proof = (usize, String, Vec<String>);

/// One name a `use` binds, or one `*`.
#[derive(Debug)]
pub struct Import {
    /// The path up to the name, as written: `["crate", "proved"]` for `use crate::proved::limit`.
    pub path: Vec<String>,
    /// The name bound, the one after `as` when renamed; `None` for `*`.
    pub name: Option<String>,
    pub renamed: bool,
    /// Under `#[cfg(verus_only)]`: bound when Verus builds the crate and not in the plain build.
    pub ghost: bool,
    pub line: usize,
}

impl Import {
    fn first(&self) -> &str {
        self.path.first().map_or("", String::as_str)
    }

    /// The import as written, for a message.
    pub fn written(&self) -> String {
        let mut parts = self.path.clone();
        parts.push(self.name.clone().unwrap_or_else(|| "*".into()));
        parts.join("::")
    }
}

/// The crates a `#[cfg(verus_only)]` import may name first: `vstd`, the frame and the crate itself.
pub const GHOST_SOURCES: [&str; 3] = ["crate", "trustbelt_domain", "vstd"];

/// What one file gives: the findings of the source rules and its facts.
pub struct Scanned {
    pub findings: Vec<Finding>,
    pub facts: Facts,
}

/// Every finding of the source rules in one file, and what the rules that read the crate together
/// need of it.
pub fn scan(source: &Source) -> Scanned {
    let mut scan = Scan {
        path: source.path,
        kind: source.kind,
        findings: Vec::new(),
        impl_of_trait: false,
        cfg_allowed: false,
        written: false,
        emitted: false,
        blocks_read: Vec::new(),
        in_proof: false,
        in_attribute: false,
        in_body: false,
        in_ensures: false,
        ghost: Vec::new(),
        facts: Facts::default(),
    };
    let file = match verus_syn::parse_file(source.text) {
        Ok(file) => file,
        Err(error) => {
            let line = error.span().start().line;
            scan.found("unparsed", line, unparsed(&error));
            return Scanned {
                findings: scan.findings,
                facts: scan.facts,
            };
        }
    };
    if source.kind == Kind::Domain {
        scan.facts.by_hand = crate::by_hand::by_hand(source.path, source.text);
    }
    // What the file imports, wherever the `use` stands: a block is the frame's only when its
    // name is imported from the frame's macros.
    let imports = file_imports(&file);
    scan.ghost = ghost_names(&imports);
    for item in &file.items {
        if source.kind == Kind::Domain
            && let Item::Macro(macro_) = item
            && !is_verus(&macro_.mac.path)
        {
            let line = item.span().start().line;
            match crate::blocks::block_call(&macro_.mac.path, &imports) {
                Some((name, Ok(()))) if name == "bounded_context" => {
                    use crate::blocks::Head;
                    match crate::blocks::head_of(&macro_.mac.tokens) {
                        // A context written in parts is read gathered, where the files of the
                        // crate are read together (`gathered`); here each block is only parsed.
                        Head::Declaring { parts, .. } if !parts.is_empty() => {
                            scan.read_block(&name, macro_, Reading::Parsed);
                        }
                        Head::Part { .. } => scan.read_block(&name, macro_, Reading::Parsed),
                        Head::Gathered => {
                            scan.found("blocks", line, gathered_by_hand());
                            // The whole context, when no part is left to visit: the compiler
                            // expands it, so it is read as what it becomes.
                            if !crate::blocks::gathered_with_paths_left(&macro_.mac.tokens) {
                                scan.read_block(&name, macro_, Reading::Whole);
                            }
                        }
                        Head::Declaring { .. } | Head::Unread => {
                            scan.read_block(&name, macro_, Reading::Whole);
                        }
                    }
                }
                Some((name, Ok(()))) => scan.read_block(&name, macro_, Reading::Whole),
                Some((_, Err(why))) => scan.found("blocks", line, why),
                None => scan.found(
                    "blocks",
                    line,
                    format!(
                        "a domain crate calls at the top of a file only the frame's blocks ({}) \
                         and `verus!`, and declares no macro of its own; delete this one, and \
                         write what it stood for in a block, or by hand inside `verus!`",
                        crate::blocks::BLOCKS.map(|b| format!("`{b}!`")).join(", ")
                    ),
                ),
            }
            continue;
        }
        if source.kind == Kind::Plain
            && let Item::Macro(macro_) = item
            && let Some(last) = macro_.mac.path.segments.last()
            && crate::blocks::is_block_name(&last.ident.to_string())
        {
            scan.found(
                "plain",
                item.span().start().line,
                format!(
                    "`{}!` is a block of the frame, which writes implementations of the frame's \
                     traits; in a plain crate Verus does not verify them, so their obligations \
                     are erased and nothing proves them; {}",
                    last.ident,
                    move_to_domain()
                ),
            );
        }
        // A block called at the top of an application crate's file is the rule `application`'s,
        // told where its macro is visited.
        let block_of_the_application = source.kind == Kind::Application
            && matches!(item, Item::Macro(macro_) if macro_.mac.path.segments.last()
                .is_some_and(|last| crate::blocks::is_block_name(&last.ident.to_string())));
        if !outside_allowed(item) && !block_of_the_application {
            let message = if marks_a_test(item) {
                format!(
                    "this test stands outside `verus!`, where Verus does not see it; {}",
                    no_test(source.kind)
                )
            } else if source.kind == Kind::Domain
                && matches!(
                    item,
                    Item::Struct(_)
                        | Item::Enum(_)
                        | Item::Union(_)
                        | Item::Type(_)
                        | Item::Impl(_)
                        | Item::Trait(_)
                        | Item::Const(_)
                        | Item::Static(_)
                )
            {
                "this item stands outside `verus!`, where Verus does not see it, and a domain \
                 crate declares no type, implementation or constant by hand, inside `verus!` or \
                 out: a number, a choice, a record, a text or a list is declared in \
                 `value_objects!`, an aggregate and its states in `aggregate!`, a command in \
                 `command!` and the bounded context in `bounded_context!`, and nothing is by \
                 default (no `Default`): write it in its block"
                    .into()
            } else {
                "this item stands outside `verus!`, where Verus does not see it; move it into \
                 `verus! { ... }`"
                    .into()
            };
            scan.found("unverified", item.span().start().line, message);
        }
    }
    scan.visit_file(&file);
    // What is written by hand inside `verus!`: the blocks are read in what they become.
    for item in &file.items {
        if let Item::Macro(macro_) = item
            && is_verus(&macro_.mac.path)
            && let Ok(inside) =
                verus_syn::parse2::<File>(verus_syn::rejoin_tokens(macro_.mac.tokens.clone()))
        {
            for (name, line, imported) in ghost_in_executable(&scan.ghost, &inside) {
                scan.found(
                    "hidden",
                    line,
                    ghost_in_executable_message(&name, imported, None),
                );
            }
        }
    }
    Scanned {
        findings: scan.findings,
        facts: scan.facts,
    }
}

/// What a file imports, wherever the `use` stands, at its top or inside `verus!`, each name with
/// whether it stands under `#[cfg(verus_only)]`.
fn file_imports(file: &File) -> Vec<Import> {
    let mut imports = Vec::new();
    let mut read = |used: &verus_syn::ItemUse| {
        let ghost = used.attrs.iter().any(|attr| is_cfg_of(attr, "verus_only"));
        imports_of(&used.tree, &mut Vec::new(), ghost, &mut imports);
    };
    for item in &file.items {
        match item {
            Item::Use(used) => read(used),
            Item::Macro(macro_) if is_verus(&macro_.mac.path) => {
                let tokens = verus_syn::rejoin_tokens(macro_.mac.tokens.clone());
                if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                    for item in &inside.items {
                        if let Item::Use(used) = item {
                            read(used);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    imports
}

/// The names imported under `#[cfg(verus_only)]`, each with the line of its `use`.
fn ghost_names(imports: &[Import]) -> Vec<(String, usize)> {
    imports
        .iter()
        .filter(|import| import.ghost)
        .filter_map(|import| import.name.clone().map(|name| (name, import.line)))
        .collect()
}

/// Each name of `ghost` that stands in executable code in `file`, which the plain build compiles
/// without the import: `(name, line, the line of its import)`, once for each name and line.
fn ghost_in_executable(ghost: &[(String, usize)], file: &File) -> Vec<(String, usize, usize)> {
    if ghost.is_empty() {
        return Vec::new();
    }
    let mut found: Vec<(String, usize, usize)> = Vec::new();
    for (name, line) in crate::erased::executable(file) {
        let Some((_, imported)) = ghost.iter().find(|(ghost, _)| *ghost == name) else {
            continue;
        };
        if !found.iter().any(|(n, l, _)| *n == name && *l == line) {
            found.push((name, line, *imported));
        }
    }
    found
}

/// The refusal of a name imported under `#[cfg(verus_only)]` (at line `imported`) that stands in
/// executable code. `from` is the file that imports it, when it is not the one the finding is
/// reported in: a part's text is read in the file that declares its context.
fn ghost_in_executable_message(name: &str, imported: usize, from: Option<&Path>) -> String {
    let importer = match from {
        None => format!("this file imports it under `#[cfg(verus_only)]` (line {imported})"),
        Some(path) => format!(
            "{}, where this text is read, imports it under `#[cfg(verus_only)]` (line {imported})",
            path.display()
        ),
    };
    format!(
        "`{name}` stands here in executable code, which the plain build compiles too, and \
         {importer}: the plain build has no such import, so it finds the name elsewhere, in a prelude, or not at all, and could run other \
         code than Verus proved; import `{name}` without the condition if executable code needs \
         it, or name it only where the plain build erases it: in a `spec fn` or a `proof fn`, a \
         `requires`, `ensures`, `invariant` or `decreases`, a `proof {{ .. }}`, an `assert(..)`, \
         or a ghost value (`let ghost`, `Ghost(..)`)"
    )
}

/// The findings of the rules that guard what Verus is given in what a block became: every source
/// rule but those of what is written by hand, and `unstated`.
pub fn scan_emitted(path: &Path, kind: Kind, file: &File) -> Vec<Finding> {
    let mut inner = Scan {
        path,
        kind,
        findings: Vec::new(),
        impl_of_trait: false,
        cfg_allowed: false,
        written: false,
        emitted: true,
        blocks_read: Vec::new(),
        in_proof: false,
        in_attribute: false,
        in_body: false,
        in_ensures: false,
        ghost: Vec::new(),
        facts: Facts::default(),
    };
    for item in &file.items {
        if !outside_allowed(item) {
            inner.found(
                "unverified",
                item.span().start().line,
                "this item stands outside `verus!`, where Verus does not see it".into(),
            );
        }
    }
    inner.visit_file(file);
    for (line, message) in crate::blocks::unstated(file) {
        inner.found("unstated", line, message);
    }
    inner.findings
}

/// Whether the plain build erases an item whole, or it binds names only: a `spec fn` or a
/// `proof fn`, or a `use`.
fn erased_whole(item: &Item) -> bool {
    match item {
        Item::Fn(function) => matches!(
            function.sig.mode,
            verus_syn::FnMode::Spec(_)
                | verus_syn::FnMode::SpecChecked(_)
                | verus_syn::FnMode::Proof(_)
        ),
        Item::Use(_) => true,
        _ => false,
    }
}

/// Whether an item may stand outside `verus!`.
fn outside_allowed(item: &Item) -> bool {
    match item {
        Item::Use(_) | Item::ExternCrate(_) => true,
        Item::Mod(module) => module.content.is_none(),
        Item::Macro(macro_) => is_verus(&macro_.mac.path),
        _ => false,
    }
}

pub fn is_verus(path: &verus_syn::Path) -> bool {
    path.segments
        .last()
        .is_some_and(|segment| segment.ident == "verus")
}

/// Whether an item is, or holds, a test: a module named `tests` or `test`, or an item that
/// carries `#[test]` or one of its kin, or a condition of the build that names `test`.
fn marks_a_test(item: &Item) -> bool {
    struct Marks(bool);
    impl<'ast> Visit<'ast> for Marks {
        fn visit_attribute(&mut self, attr: &'ast Attribute) {
            self.0 |= is_test_attribute(attr) || names_test(attr);
        }
    }
    let named =
        matches!(item, Item::Mod(module) if module.ident == "tests" || module.ident == "test");
    let mut marks = Marks(named);
    marks.visit_item(item);
    marks.0
}

/// Whether the attribute is `#[test]` or one of its kin, written with any path.
fn is_test_attribute(attr: &Attribute) -> bool {
    attr.path()
        .segments
        .last()
        .is_some_and(|segment| TEST_ATTRIBUTES.iter().any(|name| segment.ident == name))
}

/// Whether the attribute is a condition of the build, `cfg` or `cfg_attr`, that names `test`
/// anywhere in it, such as `#[cfg(any(test, verus_only))]` or `#[cfg_attr(test, ...)]`.
fn names_test(attr: &Attribute) -> bool {
    fn holds_test(tokens: proc_macro2::TokenStream) -> bool {
        tokens.into_iter().any(|token| match token {
            proc_macro2::TokenTree::Ident(ident) => ident == "test",
            proc_macro2::TokenTree::Group(group) => holds_test(group.stream()),
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => false,
        })
    }
    let conditional = attr
        .path()
        .segments
        .last()
        .is_some_and(|segment| segment.ident == "cfg" || segment.ident == "cfg_attr");
    conditional
        && match &attr.meta {
            Meta::List(list) => holds_test(list.tokens.clone()),
            Meta::Path(_) | Meta::NameValue(_) => false,
        }
}

pub fn is_cfg_of(attr: &Attribute, name: &str) -> bool {
    attr.path().is_ident("cfg")
        && attr
            .parse_args::<verus_syn::Ident>()
            .is_ok_and(|ident| ident == name)
}

/// The finding of `unparsed` for a file or a macro that does not parse: also what the gate
/// `format` prints, before rustfmt is given the file (`format::format`).
pub fn unparsed(error: &verus_syn::Error) -> String {
    format!("does not parse as Verus: {error}; fix the syntax, then check again")
}

/// How a block is read where it stands: as what it becomes, or, for a block of a context
/// written in parts, only parsed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    Whole,
    Parsed,
}

/// The refusal of `@gathered` written by hand.
fn gathered_by_hand() -> String {
    format!(
        "`@gathered [..] {{ .. }}` is the form the blocks write to carry the parts of a bounded \
         context to the block that declares it, and no author writes it: write the block that \
         declares the context with the path of each part in `parts` (`parts: \
         crate::loan::context::loans,`), and each part in a block of its own in the module the \
         path names, as in:\n    {}",
        crate::parts::part_example("loans", "Lender")
    )
}

/// The findings of the rules that guard what Verus is given, in what each bounded context written
/// in parts becomes, gathered with its parts as the compiler gathers it (`parts::gatherings`): a
/// finding the macro took from the author's text is reported in the file and at the line of that
/// text, in the declaring block or in a part; one the macro made up, at the declaring block's
/// first line. A context `parts` of which names a part no file holds is not gathered, and the
/// rule `reached` says so; nor is one whose declaring block or part is refused on its own, which
/// `unparsed` reports where it stands.
pub fn gathered(files: &[(&Path, &str)], kind: Kind) -> Vec<Finding> {
    let mut findings: Vec<Finding> = Vec::new();
    if kind != Kind::Domain {
        return findings;
    }
    for gathering in crate::parts::gatherings(files) {
        let mut found = |rule: &'static str, (path, line, message): (PathBuf, usize, String)| {
            let finding = Finding {
                rule,
                path,
                line,
                message,
            };
            if !findings.contains(&finding) {
                findings.push(finding);
            }
        };
        // A block of the context that is refused on its own is a finding where it stands
        // (`scan`), and the context cannot be gathered until it is fixed.
        if gathering
            .pieces
            .iter()
            .any(|piece| crate::blocks::expand("bounded_context", piece.tokens.clone()).is_err())
        {
            continue;
        }
        let declaring = gathering.declaring();
        let expanded = match crate::blocks::expand("bounded_context", gathering.tokens()) {
            Ok(expanded) => expanded,
            Err((line, message)) => {
                let (path, at, what, first) = match gathering.place(line) {
                    Some((piece, at)) => (piece.path.clone(), at, &piece.what, piece.first),
                    None => (
                        declaring.path.clone(),
                        declaring.first,
                        &declaring.what,
                        declaring.first,
                    ),
                };
                found(
                    "unparsed",
                    (
                        path,
                        at,
                        format!(
                            "{what} (line {first}), gathered with the other parts of `{}`: \
                             {message}",
                            gathering.context
                        ),
                    ),
                );
                continue;
            }
        };
        let file = match verus_syn::parse2::<File>(expanded) {
            Ok(file) => file,
            Err(error) => {
                let told = gathering.told(
                    "unparsed",
                    error.span().start().line,
                    &format!("it does not parse as Verus: {error}"),
                );
                found("unparsed", told);
                continue;
            }
        };
        for finding in scan_emitted(&declaring.path, kind, &file) {
            let told = gathering.told(finding.rule, finding.line, &finding.message);
            found(finding.rule, told);
        }
        // What the context becomes stands in the module of the block that declares it, so the
        // names that file imports under `#[cfg(verus_only)]` are the ones it may not name in
        // executable code, whichever part's text it comes from.
        let ghost = files
            .iter()
            .find(|(path, _)| *path == declaring.path.as_path())
            .and_then(|(_, text)| verus_syn::parse_file(text).ok())
            .map(|declared| ghost_names(&file_imports(&declared)))
            .unwrap_or_default();
        for (name, line, imported) in ghost_in_executable(&ghost, &file) {
            let elsewhere = gathering
                .place(line)
                .is_some_and(|(piece, _)| piece.path != declaring.path);
            let from = elsewhere.then_some(declaring.path.as_path());
            let message = ghost_in_executable_message(&name, imported, from);
            found("hidden", gathering.told_named(&name, line, &message));
        }
    }
    findings
}

/// Walks a file, the inside of `verus!` included.
struct Scan<'a> {
    path: &'a Path,
    kind: Kind,
    findings: Vec<Finding>,
    impl_of_trait: bool,
    /// The attribute visited is the one `cfg` its item may carry.
    cfg_allowed: bool,
    /// Inside `verus!` written by hand in a domain crate, where the rule `blocks` holds what may
    /// stand.
    written: bool,
    /// What a block became, which the rules that guard what Verus is given read, and the rules
    /// of what is written by hand do not.
    emitted: bool,
    /// The first lines of the blocks whose expansion was read: their own tokens are not read
    /// again, since what reaches Verus of them is what they became.
    blocks_read: Vec<usize>,
    /// Inside a `proof fn` written by hand, where a literal may stand: an index, a fuel.
    in_proof: bool,
    /// Inside an attribute, whose literals are no numbers of the domain.
    in_attribute: bool,
    /// Inside a body, the block of a function or any block within it, where no block of the
    /// frame may be called.
    in_body: bool,
    /// Inside the clauses of an `ensures`, where no message stands (`visit_ensures`).
    in_ensures: bool,
    /// The names this file imports under `#[cfg(verus_only)]`, each with the line of its `use`:
    /// what the blocks of the file become may name them only where the plain build erases it.
    ghost: Vec<(String, usize)>,
    facts: Facts,
}

impl Scan<'_> {
    /// The rule a construct that would hide code from the rules breaks: `plain` in a plain
    /// crate, `unverified` elsewhere.
    fn hiding_rule(&self) -> &'static str {
        match self.kind {
            Kind::Plain => "plain",
            Kind::Frame | Kind::Domain | Kind::Application | Kind::Macros => "unverified",
        }
    }

    /// Who may use what an attribute allows, as a refusal of one says: a domain, or the crate of
    /// another kind.
    fn user(&self) -> &'static str {
        match self.kind {
            Kind::Domain => "a domain",
            Kind::Application | Kind::Plain | Kind::Frame | Kind::Macros => crate_called(self.kind),
        }
    }

    /// The rule that holds which of the frame's traits the crate implements, and the traits it
    /// may not: `plain` in a plain crate, `application` in an application crate; none in a crate
    /// of another kind, where every implementation is a block's (`blocks`) or the frame's own.
    fn implementing(&self) -> Option<(&'static str, Refused)> {
        match self.kind {
            Kind::Plain => Some(("plain", proved_only)),
            Kind::Application => Some(("application", not_the_applications)),
            Kind::Frame | Kind::Domain | Kind::Macros => None,
        }
    }

    /// In a plain crate or an application crate, refuses tokens of an attribute or a macro that
    /// name a frame trait the crate may not implement: a derive or a macro could implement it out
    /// of the rules' sight.
    fn names_proved_only(&mut self, tokens: proc_macro2::TokenStream, line: usize, what: &str) {
        let Some((rule, refused)) = self.implementing() else {
            return;
        };
        let mut named = Vec::new();
        idents_in(tokens, &mut named);
        if let Some(name) = named.iter().find(|name| refused(name)) {
            let message = format!(
                "{what} names `{name}`, a trait of the frame {} may not implement, so it could \
                 implement it where the rules do not look; {}",
                crate_called(self.kind),
                implemented_elsewhere(self.kind, name)
            );
            self.found(rule, line, message);
        }
    }

    /// In a plain crate or an application crate, refuses a name of the frame's macros' crate
    /// where it stands: in a `use`, an `extern crate`, a path, or the tokens of a macro. A block
    /// under any name, or by any path, would write implementations of the frame's traits that
    /// Verus does not verify in a plain crate, and a second domain in an application crate.
    fn names_the_macros(&mut self, line: usize, what: &str) {
        let Some((rule, _)) = self.implementing() else {
            return;
        };
        let message = match self.kind {
            Kind::Application => format!(
                "{what} names `{}`, the crate of the frame's blocks; {}",
                crate::blocks::BLOCK_CRATE,
                no_block_in_the_application()
            ),
            Kind::Plain | Kind::Frame | Kind::Domain | Kind::Macros => format!(
                "{what} names `{}`, the crate of the frame's blocks; a block writes \
                 implementations of the frame's traits, which in a plain crate Verus does not \
                 verify, so their obligations are erased and nothing proves them, under any name \
                 or path; {}",
                crate::blocks::BLOCK_CRATE,
                move_to_domain()
            ),
        };
        // A block called at the top of the file is told already, at the same line.
        let told = self
            .findings
            .iter()
            .any(|f| f.rule == rule && f.line == line);
        if !told {
            self.found(rule, line, message);
        }
    }

    /// Reads what a call of one of the frame's blocks becomes, expanded by the frame's own
    /// `trustbelt-dsl`, with every rule that guards what Verus is given; and the rule `unstated`,
    /// which holds what the frame assumes of it and Verus cannot state. A finding names the block
    /// and its line in the author's file, and says whether the author's text or the macro wrote
    /// what it refuses.
    ///
    /// A block of a context written in parts (`Reading::Parsed`) is only parsed here, so that a
    /// malformed one is refused at its own line: what it becomes (a part's `macro_rules!`, the
    /// declaring block's call of its first part) carries text to where the context is gathered,
    /// and the context is read there, as a whole (`gathered`).
    fn read_block(&mut self, name: &str, node: &verus_syn::ItemMacro, reading: Reading) {
        let first = node.mac.path.span().start().line;
        let last = match &node.mac.delimiter {
            verus_syn::MacroDelimiter::Brace(brace) => brace.span.close().start().line,
            verus_syn::MacroDelimiter::Paren(paren) => paren.span.close().start().line,
            verus_syn::MacroDelimiter::Bracket(bracket) => bracket.span.close().start().line,
        };
        let input = &node.mac.tokens;
        let mut text = crate::blocks::text_of(name, input);
        text.first = first;
        self.facts.texts.push(text);
        let placed = crate::blocks::Placed {
            name,
            first,
            last,
            input,
        };
        let expanded = match crate::blocks::expand(name, input.clone()) {
            Ok(expanded) => expanded,
            Err((line, message)) => {
                let at = if (first..=last).contains(&line) {
                    line
                } else {
                    first
                };
                self.found(
                    "unparsed",
                    at,
                    format!("`{name}!` (line {first}): {message}"),
                );
                return;
            }
        };
        if reading == Reading::Parsed {
            self.blocks_read.push(first);
            return;
        }
        let file = match verus_syn::parse2::<File>(expanded) {
            Ok(file) => file,
            Err(error) => {
                let (at, message) = placed.told(
                    "unparsed",
                    error.span().start().line,
                    &format!("it does not parse as Verus: {error}"),
                );
                self.found("unparsed", at, message);
                return;
            }
        };
        // `value_objects!`, `aggregate!` and `command!` write the author's text twice, as formula
        // and as code: a finding in both is told once.
        let mut told: Vec<(&'static str, usize, String)> = Vec::new();
        for finding in scan_emitted(self.path, self.kind, &file) {
            let (at, message) = placed.told(finding.rule, finding.line, &finding.message);
            if !told.contains(&(finding.rule, at, message.clone())) {
                told.push((finding.rule, at, message));
            }
        }
        for (name, line, imported) in ghost_in_executable(&self.ghost, &file) {
            let message = ghost_in_executable_message(&name, imported, None);
            let (at, message) = placed.told_named(&name, line, &message);
            if !told.contains(&("hidden", at, message.clone())) {
                told.push(("hidden", at, message));
            }
        }
        for (rule, at, message) in told {
            self.found(rule, at, message);
        }
        self.blocks_read.push(first);
    }

    fn found(&mut self, rule: &'static str, line: usize, message: String) {
        self.findings.push(Finding {
            rule,
            path: self.path.to_path_buf(),
            line,
            message,
        });
    }

    /// The attributes of an item, with the one `cfg` the item may carry allowed.
    fn visit_attributes(&mut self, attrs: &[Attribute], allowed: &str) {
        for attr in attrs {
            self.cfg_allowed = is_cfg_of(attr, allowed);
            self.visit_attribute(attr);
            self.cfg_allowed = false;
        }
    }

    /// Refuses an `as` rename of an item of the frame, of a frame trait, or to a frame trait's
    /// name, in a `use` whose path so far is `prefix`.
    fn renames(&mut self, tree: &verus_syn::UseTree, prefix: &mut Vec<String>) {
        match tree {
            verus_syn::UseTree::Path(path) => {
                prefix.push(path.ident.to_string());
                self.renames(&path.tree, prefix);
                prefix.pop();
            }
            verus_syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.renames(tree, prefix);
                }
            }
            verus_syn::UseTree::Rename(rename) => {
                let from = rename.ident.to_string();
                let to = rename.rename.to_string();
                let line = rename.as_token.span.start().line;
                if prefix.is_empty() && STANDARD_CRATES.contains(&from.as_str()) {
                    self.found("hidden", line, standard_renamed(&from, &to));
                }
                if build_macro(&from) {
                    self.found(
                        "hidden",
                        line,
                        format!(
                            "`{from} as {to}` gives `{from}!` another name, under which the rules \
                             would not know it; {}",
                            build_reason(&from)
                        ),
                    );
                }
                if INCLUSION_MACROS.contains(&from.as_str()) {
                    // In a plain crate `include!` under another name could hide an
                    // implementation of a frame trait.
                    let rule = if from == "include" {
                        self.hiding_rule()
                    } else {
                        "unverified"
                    };
                    self.found(
                        rule,
                        line,
                        format!(
                            "`{from} as {to}` gives `{from}!` another name, under which the rules \
                             would not know it; {}",
                            inclusion_reason(&from)
                        ),
                    );
                }
                // The blocks' own crate and a crate renamed whole are told by `import_refusal`.
                let blocks_told = prefix.is_empty()
                    || prefix
                        .first()
                        .is_some_and(|first| first == crate::blocks::BLOCK_CRATE);
                if self.kind == Kind::Domain && to != "_" && !blocks_told {
                    let path = prefix.join("::");
                    self.found(
                        "blocks",
                        line,
                        format!(
                            "`use {path}::{from} as {to}` gives `{from}` another name; the rules \
                             and the document know a block, a helper formula and a type by the \
                             name it is declared with, so under another name one would be read \
                             for another (a decoy `{to}` shown, the `{from}` it stands for used): \
                             import it as it is named, `use {path}::{from};`, and write `{from}` \
                             where `{to}` stands"
                        ),
                    );
                }
                let of_frame =
                    prefix.first().map_or(from.as_str(), String::as_str) == "trustbelt_domain";
                if let Some((rule, _)) = self.implementing()
                    && (of_frame || frame_known(&from) || frame_known(&to))
                {
                    self.found(
                        rule,
                        rename.as_token.span.start().line,
                        format!(
                            "`{from} as {to}` renames {}; the rule `{rule}` knows the frame's \
                             traits by their names, so import `{from}` as it is named",
                            if of_frame {
                                "an item of the frame"
                            } else {
                                "to or from the name of a trait of the frame"
                            }
                        ),
                    );
                }
            }
            verus_syn::UseTree::Glob(glob) => {
                if let Some(first) = prefix.first()
                    && STANDARD_CRATES.contains(&first.as_str())
                {
                    self.found(
                        "hidden",
                        glob.star_token.span.start().line,
                        format!(
                            "`use {}::*` imports everything from `{first}`, so a name the rules \
                             know could stand for something else; import each name the crate \
                             needs by its name",
                            prefix.join("::")
                        ),
                    );
                }
            }
            verus_syn::UseTree::Name(_) => {}
        }
    }
}

impl<'ast> Visit<'ast> for Scan<'_> {
    /// A message on a clause of `ensures` is not given, with the clause, to the lemmas that call
    /// this one in the pinned Verus (`BACKLOG.md`): it can make a true proof fail, bare, in the
    /// caller, so it is refused there and stands on an assertion.
    fn visit_ensures(&mut self, node: &'ast verus_syn::Ensures) {
        let outer = std::mem::replace(&mut self.in_ensures, true);
        visit::visit_ensures(self, node);
        self.in_ensures = outer;
    }

    fn visit_item_macro(&mut self, node: &'ast verus_syn::ItemMacro) {
        if self
            .blocks_read
            .contains(&node.mac.path.span().start().line)
        {
            // What the block became is read already; an attribute on its call is not part of it,
            // and `#[cfg(..)]` there would leave the block to one build alone.
            self.visit_attributes(&node.attrs, "");
            return;
        }
        if is_verus(&node.mac.path) {
            let tokens = verus_syn::rejoin_tokens(node.mac.tokens.clone());
            match verus_syn::parse2::<File>(tokens) {
                Ok(inside) => {
                    let by_hand = self.kind == Kind::Domain && !self.emitted;
                    let outer = std::mem::replace(&mut self.written, by_hand);
                    self.visit_file(&inside);
                    self.written = outer;
                }
                Err(error) => self.found("unparsed", error.span().start().line, unparsed(&error)),
            }
        }
        visit::visit_item_macro(self, node);
    }

    fn visit_item(&mut self, node: &'ast Item) {
        // A block called as an item inside a body is told where its macro is visited.
        let block_in_body = self.in_body
            && matches!(node, Item::Macro(item) if item.mac.path.segments.last()
                .is_some_and(|s| crate::blocks::refused_in_body(&s.ident.to_string())));
        if self.written
            && !block_in_body
            && let Some(why) = crate::blocks::refused_by_hand(node)
        {
            self.found("blocks", node.span().start().line, why);
        }
        visit::visit_item(self, node);
    }

    fn visit_item_mod(&mut self, node: &'ast verus_syn::ItemMod) {
        self.facts.declared.push(node.ident.to_string());
        if crate::modules::has_path(&node.attrs) {
            let rule = self.hiding_rule();
            self.found(
                rule,
                node.ident.span().start().line,
                format!(
                    "`#[path]` on `mod {}` puts the module in a file the rules do not reach as \
                     the compiler does; delete it, and put the module in `{}.rs` beside the file \
                     that declares it",
                    node.ident, node.ident
                ),
            );
        }
        // A module written inline that holds only formulas, proofs and imports, all of which the
        // plain build erases, may stand where Verus builds the crate alone, `#[cfg(verus_only)]`:
        // it hides nothing the plain build would keep. It is what a `scenario!` writes beside its
        // lemma.
        if let Some((_, items)) = &node.content
            && items.iter().all(erased_whole)
        {
            self.visit_attributes(&node.attrs, "verus_only");
            for item in items {
                self.visit_item(item);
            }
            return;
        }
        visit::visit_item_mod(self, node);
    }

    fn visit_item_use(&mut self, node: &'ast verus_syn::ItemUse) {
        let mut named = Vec::new();
        use_names(&node.tree, &mut named);
        if named.iter().any(|n| n == crate::blocks::BLOCK_CRATE) {
            self.names_the_macros(node.span().start().line, "this `use`");
        }
        self.visit_attributes(&node.attrs, "verus_only");
        self.renames(&node.tree, &mut Vec::new());
        let ghost = node.attrs.iter().any(|attr| is_cfg_of(attr, "verus_only"));
        let mut bound = Vec::new();
        imports_of(&node.tree, &mut Vec::new(), ghost, &mut bound);
        if self.kind == Kind::Domain {
            for import in &bound {
                if let Some(why) = crate::blocks::import_refusal(import) {
                    self.found("blocks", import.line, why);
                }
            }
        }
        self.facts.imports.extend(bound);
        self.visit_use_tree(&node.tree);
    }

    fn visit_item_const(&mut self, node: &'ast verus_syn::ItemConst) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_const(self, node);
    }

    fn visit_item_static(&mut self, node: &'ast verus_syn::ItemStatic) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_static(self, node);
    }

    fn visit_item_extern_crate(&mut self, node: &'ast verus_syn::ItemExternCrate) {
        let name = node.ident.to_string();
        if name == crate::blocks::BLOCK_CRATE {
            self.names_the_macros(node.span().start().line, "this `extern crate`");
        }
        if let Some((as_token, rename)) = &node.rename
            && STANDARD_CRATES.contains(&name.as_str())
        {
            self.found(
                "hidden",
                as_token.span.start().line,
                standard_renamed(&name, &rename.to_string()),
            );
        }
        if self.kind == Kind::Domain
            && let Some((as_token, rename)) = &node.rename
        {
            self.found(
                "blocks",
                as_token.span.start().line,
                format!(
                    "`extern crate {name} as {rename}` gives a crate another name, so a path in \
                     the code could mean another crate than it says; a domain crate names its \
                     crates as they are named: delete it"
                ),
            );
        }
        if let Some((rule, _)) = self.implementing()
            && node.ident == "trustbelt_domain"
            && let Some((as_token, rename)) = &node.rename
        {
            self.found(
                rule,
                as_token.span.start().line,
                format!(
                    "`extern crate trustbelt_domain as {rename}` renames the frame; the rule \
                     `{rule}` knows its traits by their names, so use it as `trustbelt_domain`"
                ),
            );
        }
        visit::visit_item_extern_crate(self, node);
    }

    fn visit_item_trait(&mut self, node: &'ast verus_syn::ItemTrait) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_trait(self, node);
    }

    fn visit_item_struct(&mut self, node: &'ast verus_syn::ItemStruct) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_struct(self, node);
    }

    fn visit_item_type(&mut self, node: &'ast verus_syn::ItemType) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_type(self, node);
    }

    fn visit_item_union(&mut self, node: &'ast verus_syn::ItemUnion) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_union(self, node);
    }

    fn visit_item_fn(&mut self, node: &'ast verus_syn::ItemFn) {
        self.facts.declared.push(node.sig.ident.to_string());
        let proof = matches!(
            node.sig.mode,
            verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_)
        );
        if self.written && !self.in_body {
            let what = match node.sig.mode {
                verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_) => {
                    "a helper formula written by hand"
                }
                verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_) => {
                    "a proof written by hand"
                }
                verus_syn::FnMode::Exec(_) | verus_syn::FnMode::Default => {
                    "the code of a formula written by hand"
                }
            };
            let name = node.sig.ident.to_string();
            let name = name.strip_prefix("r#").map_or(name.clone(), str::to_string);
            self.facts
                .hand_named
                .push((name, node.sig.ident.span().start().line, what));
        }
        if self.written && proof {
            struct Names(Vec<String>);
            impl<'ast> Visit<'ast> for Names {
                fn visit_path(&mut self, path: &'ast verus_syn::Path) {
                    self.0.extend(
                        path.segments
                            .iter()
                            .map(|segment| segment.ident.to_string()),
                    );
                    visit::visit_path(self, path);
                }
            }
            let mut names = Names(Vec::new());
            names.visit_item_fn(node);
            self.facts.proofs.push((
                node.sig.ident.span().start().line,
                node.sig.ident.to_string(),
                names.0,
            ));
        }
        let within = self.in_proof || proof;
        let outer = std::mem::replace(&mut self.in_proof, within);
        visit::visit_item_fn(self, node);
        self.in_proof = outer;
    }

    fn visit_broadcast_use(&mut self, node: &'ast verus_syn::BroadcastUse) {
        if self.written && !self.in_proof {
            self.facts
                .broadcast
                .extend(node.paths.iter().filter_map(|path| {
                    path.path
                        .segments
                        .last()
                        .map(|segment| segment.ident.to_string())
                }));
        }
        visit::visit_broadcast_use(self, node);
    }

    fn visit_lit(&mut self, node: &'ast verus_syn::Lit) {
        let number_or_text = !matches!(node, verus_syn::Lit::Bool(_));
        if self.written && !self.in_proof && !self.in_attribute && number_or_text {
            let written = verus_syn::spanned::Spanned::span(node);
            self.found(
                "literals",
                written.start().line,
                "a bare number or text written by hand outside a proof; every number and text of \
                 a domain has a type and a name in `value_objects!` (`Attempts(u8) { const THREE \
                 = 3; }`): write the constant (`Attempts::THREE`) or an operation of the value \
                 here, which a helper formula (`spec fn`) calls by its formula, `spec_` and its \
                 name (`Total::NOTHING.spec_count()` for `count`); a literal stands by hand only \
                 inside a `proof fn`, as an index or a fuel; a helper over a list ends at the \
                 empty list, `ids =~= Seq::<LoanId>::empty()`, not at a length of 0"
                    .into(),
            );
        }
        visit::visit_lit(self, node);
    }

    fn visit_expr_field(&mut self, node: &'ast verus_syn::ExprField) {
        if self.written && !self.in_proof && matches!(node.member, verus_syn::Member::Unnamed(_)) {
            self.found(
                "inside",
                node.member.span().start().line,
                inside_by_position(),
            );
        }
        visit::visit_expr_field(self, node);
    }

    fn visit_pat_tuple_struct(&mut self, node: &'ast verus_syn::PatTupleStruct) {
        if self.written
            && !self.in_proof
            && let Some(last) = node.path.segments.last()
        {
            self.facts
                .wrapped
                .push((node.span().start().line, last.ident.to_string()));
        }
        visit::visit_pat_tuple_struct(self, node);
    }

    fn visit_item_enum(&mut self, node: &'ast verus_syn::ItemEnum) {
        self.facts.declared.push(node.ident.to_string());
        visit::visit_item_enum(self, node);
    }

    fn visit_item_impl(&mut self, node: &'ast verus_syn::ItemImpl) {
        // In a plain crate and in an application crate, a frame trait is known by the last
        // segment of its path. That is sound because `plain` and `application` refuse there an
        // `as` rename of an item of the frame or to or from a frame trait's name: the name can
        // stand for the frame's trait alone, or for a trait of another crate, which is refused
        // too.
        if let Some((_, path, _)) = &node.trait_
            && let Some(last) = path.segments.last()
            && let Some((rule, refused)) = self.implementing()
        {
            let name = last.ident.to_string();
            if refused(&name) {
                let message = match self.kind {
                    Kind::Application => format!(
                        "implements the frame's `{name}` in an application crate; {}",
                        implemented_elsewhere(self.kind, &name)
                    ),
                    Kind::Plain | Kind::Frame | Kind::Domain | Kind::Macros => format!(
                        "implements the frame's `{name}` in a plain crate, which Verus does not \
                         verify, so its obligations are erased and nothing proves them; {}",
                        implemented_elsewhere(self.kind, &name)
                    ),
                };
                self.found(rule, node.impl_token.span.start().line, message);
            }
        }
        let outer = std::mem::replace(&mut self.impl_of_trait, node.trait_.is_some());
        // An implementation of a trait that holds formulas alone, which the plain build has no
        // code of, may stand where Verus builds the crate alone, `#[cfg(verus_only)]`: it hides
        // nothing the plain build would keep. It is what `value_objects!` writes for `vstd`'s
        // specification of the order of a number, a trait the plain build does not have.
        let formulas_alone = node.trait_.is_some()
            && !node.items.is_empty()
            && node.items.iter().all(|item| {
                matches!(item, ImplItem::Fn(function) if matches!(
                    function.sig.mode,
                    verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_)
                ))
            });
        if formulas_alone {
            self.visit_attributes(&node.attrs, "verus_only");
            self.visit_generics(&node.generics);
            if let Some((_, path, _)) = &node.trait_ {
                self.visit_path(path);
            }
            self.visit_type(&node.self_ty);
            for item in &node.items {
                self.visit_impl_item(item);
            }
        } else {
            visit::visit_item_impl(self, node);
        }
        self.impl_of_trait = outer;
    }

    fn visit_impl_item(&mut self, node: &'ast ImplItem) {
        if self.impl_of_trait
            && let ImplItem::Fn(function) = node
        {
            let spec = &function.sig.spec;
            let written = [
                ("requires", spec.requires.as_ref().map(|c| c.span())),
                ("recommends", spec.recommends.as_ref().map(|c| c.span())),
                ("ensures", spec.ensures.as_ref().map(|c| c.span())),
                ("returns", spec.returns.as_ref().map(|c| c.span())),
            ];
            for (clause, span) in written {
                if let Some(span) = span {
                    let message = format!(
                        "`fn {}` of an implementation of a trait writes `{clause}`; delete it: \
                         the frame's trait states every condition, and a missing one is added \
                         to the frame, once",
                        function.sig.ident
                    );
                    self.found("conditions", span.start().line, message);
                }
            }
        }
        visit::visit_impl_item(self, node);
    }

    fn visit_signature(&mut self, node: &'ast verus_syn::Signature) {
        if let verus_syn::FnMode::ProofAxiom(axiom) = &node.mode {
            self.found(
                "escapes",
                axiom.axiom_token.span.start().line,
                format!(
                    "`axiom fn {}` is a proof Verus takes without checking it; prove the fact as \
                     a `proof fn`, or report the rule it contradicts",
                    node.ident
                ),
            );
        }
        visit::visit_signature(self, node);
    }

    fn visit_assume(&mut self, node: &'ast verus_syn::Assume) {
        self.found(
            "escapes",
            node.span().start().line,
            "`assume` makes Verus trust instead of prove; prove the fact, or report the rule \
             it contradicts"
                .into(),
        );
        visit::visit_assume(self, node);
    }

    fn visit_assume_specification(&mut self, node: &'ast verus_syn::AssumeSpecification) {
        self.found(
            "escapes",
            node.span().start().line,
            "`assume_specification` makes Verus trust a function it never proves; a domain \
             calls only what it proves"
                .into(),
        );
        visit::visit_assume_specification(self, node);
    }

    fn visit_expr_call(&mut self, node: &'ast verus_syn::ExprCall) {
        let one_literal = matches!(
            node.args.iter().collect::<Vec<_>>().as_slice(),
            [Expr::Lit(_)]
        );
        if self.written
            && !self.in_proof
            && !one_literal
            && let Expr::Path(path) = &*node.func
            && let Some(last) = path.path.segments.last()
        {
            self.facts
                .wrapped
                .push((node.span().start().line, last.ident.to_string()));
        }
        if let Expr::Path(path) = &*node.func
            && let Some(last) = path.path.segments.last()
            && (last.ident == "admit" || last.ident == "assume")
        {
            let message = format!(
                "`{}` makes Verus trust instead of prove; prove the fact, or report the rule it \
                 contradicts",
                last.ident
            );
            self.found("escapes", node.span().start().line, message);
        }
        visit::visit_expr_call(self, node);
    }

    fn visit_macro(&mut self, node: &'ast verus_syn::Macro) {
        // In an application crate, a macro named as a block, by any path, wherever it stands.
        if self.kind == Kind::Application
            && let Some(last) = node.path.segments.last()
            && crate::blocks::is_block_name(&last.ident.to_string())
        {
            self.found(
                "application",
                node.span().start().line,
                format!(
                    "`{}!` is named as a block of the frame; {}",
                    last.ident,
                    no_block_in_the_application()
                ),
            );
        }
        let mut named = Vec::new();
        idents_in(node.tokens.clone(), &mut named);
        if node
            .path
            .segments
            .iter()
            .any(|s| s.ident == crate::blocks::BLOCK_CRATE)
            || named.iter().any(|n| n == crate::blocks::BLOCK_CRATE)
        {
            self.names_the_macros(node.span().start().line, "this macro");
        }
        // The inside of `verus!` is read where it stands as an item, at the top of a file or of
        // another `verus!`; inside a body it is read by no rule.
        if self.in_body
            && !self.emitted
            && matches!(self.kind, Kind::Domain | Kind::Application | Kind::Frame)
            && is_verus(&node.path)
        {
            self.found(
                "escapes",
                node.span().start().line,
                "`verus!` is called inside a function or another body, where no rule reads what \
                 it holds (a block, an `impl`, an `assume` would pass unseen); delete the `verus!` \
                 and write what it holds in the function itself, or move it to the top of the \
                 file as `verus! { .. }`"
                    .into(),
            );
        }
        let mut called = Vec::new();
        if let Some(last) = node.path.segments.last() {
            called.push((last.ident.to_string(), node.span().start().line));
        }
        // What another macro holds is not parsed, so a macro called inside it is found in its
        // tokens; the inside of `verus!` is parsed and visited instead.
        if !is_verus(&node.path) {
            macros_in(node.tokens.clone(), &mut called);
            let line = node.span().start().line;
            self.names_proved_only(node.tokens.clone(), line, "this macro");
        }
        // Inside a body written by hand, a block of the frame, by any path, or a part's macro,
        // also inside the tokens of another macro, where a call is a name, `!` and a group.
        if self.kind == Kind::Domain && !self.emitted && self.in_body {
            let mut inside = Vec::new();
            if let Some(last) = node.path.segments.last() {
                inside.push((last.ident.to_string(), node.span().start().line));
            }
            if !is_verus(&node.path) {
                calls_in(node.tokens.clone(), &mut inside);
            }
            for (name, line) in inside {
                if crate::blocks::refused_in_body(&name) {
                    self.found("blocks", line, crate::blocks::in_body_refusal(&name));
                }
            }
        }
        for (name, line) in called {
            if build_macro(&name) {
                self.found("hidden", line, build_reason(&name));
            }
            if name == "include" {
                // In a plain crate `include!` could hide an implementation of a frame trait.
                let rule = self.hiding_rule();
                self.found(rule, line, inclusion_reason(&name));
            } else if INCLUSION_MACROS.contains(&name.as_str()) {
                self.found("unverified", line, inclusion_reason(&name));
            }
        }
        // What another macro holds is not parsed as items, so `#[path]` on a `mod` it declares
        // is found in its tokens; the files it names are not followed.
        if !is_verus(&node.path) {
            for line in paths_in(node.tokens.clone()) {
                let rule = self.hiding_rule();
                self.found(
                    rule,
                    line,
                    "`#[path]` inside a macro puts a module in a file the rules do not reach as \
                     the compiler does; declare the module with `mod name;` outside any macro, in \
                     `name.rs` beside the file that declares it"
                        .into(),
                );
            }
        }
        visit::visit_macro(self, node);
    }

    fn visit_path(&mut self, node: &'ast verus_syn::Path) {
        if node
            .segments
            .iter()
            .any(|s| s.ident == crate::blocks::BLOCK_CRATE)
        {
            self.names_the_macros(node.span().start().line, "this path");
        }
        visit::visit_path(self, node);
    }

    fn visit_attribute(&mut self, node: &'ast Attribute) {
        let line = node.span().start().line;
        if self.implementing().is_some() {
            let mut tokens: proc_macro2::TokenStream = node
                .path()
                .segments
                .iter()
                .map(|segment| proc_macro2::TokenTree::Ident(segment.ident.clone()))
                .collect();
            if let Meta::List(list) = &node.meta {
                tokens.extend(list.tokens.clone());
            }
            self.names_proved_only(tokens, line, "this attribute");
        }
        let path = node.path();
        let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
        let written = segments.join("::");
        let first = segments.first().cloned().unwrap_or_default();
        let last = segments.last().cloned().unwrap_or_default();
        let verifier = match segments.as_slice() {
            [one] if one == "verifier" => Some(
                arguments(node)
                    .first()
                    .and_then(|meta| meta.path().get_ident().map(ToString::to_string))
                    .unwrap_or_default(),
            ),
            [one, name] if one == "verifier" => Some(name.clone()),
            _ => None,
        };
        let verus_own = segments
            .iter()
            .any(|s| s == "verifier" || s.starts_with("verus") || s == "vstd" || s == "builtin");
        if let Some(name) = verifier {
            if name == "custom_err" && self.in_ensures {
                self.found(
                    "escapes",
                    line,
                    "`#[verifier::custom_err]` stands on a clause of `ensures`, which Verus then \
                     hides from the lemmas that call this one, so that a caller that relies on \
                     the clause fails in its own words: write the `ensures` without it, and put \
                     the message on an assertion of the clause at the end of the body, \
                     `#[verifier::custom_err(\"..\")] assert(..);`"
                        .to_string(),
                );
            } else if !ALLOWED_VERIFIER.contains(&name.as_str()) {
                // A failure is worded one way.
                let instead = if name == "proof_note" {
                    "write the message with `#[verifier::custom_err(\"..\")]` instead"
                } else {
                    "delete it and prove what it stood for"
                };
                let message = format!(
                    "`#[verifier::{name}]` is not one of the attributes {} may use ({}); \
                     {instead}",
                    self.user(),
                    ALLOWED_VERIFIER.join(", ")
                );
                self.found("escapes", line, message);
            }
        } else if (segments.len() == 1 && ALLOWED_ATTRIBUTES.contains(&first.as_str()))
            || (self.kind == Kind::Frame && FRAME_ATTRIBUTES.contains(&written.as_str()))
        {
        } else if segments.len() == 1 && LOOSENING.contains(&first.as_str()) {
            let message = format!(
                "`#[{written}(...)]` loosens a lint; fix what the lint reports, or ask a person \
                 to change the workspace's lint table, where the lints start at their tightest \
                 and loosening one is seen"
            );
            self.found("escapes", line, message);
        } else if TEST_ATTRIBUTES.contains(&last.as_str()) {
            let message = format!(
                "`#[{written}]` makes or marks a test; {}",
                no_test(self.kind)
            );
            self.found("escapes", line, message);
        } else if last == "path" && segments.len() == 1 {
            // `unverified` refuses `#[path]` on the `mod` it stands on.
        } else if verus_own {
            let message = format!(
                "`#[{written}]` is Verus's own attribute, which can make Verus trust instead of \
                 prove; write the code inside `verus! {{ ... }}` without it, and with \
                 `verifier::` only {}",
                ALLOWED_VERIFIER.join(", ")
            );
            self.found("escapes", line, message);
        } else {
            let message = format!(
                "`#[{written}]` is not one of the attributes {} may use ({}, and \
                 `verifier::` with {}); delete it",
                self.user(),
                ALLOWED_ATTRIBUTES.join(", "),
                ALLOWED_VERIFIER.join(", ")
            );
            self.found("escapes", line, message);
        }
        let conditional = last == "cfg" || last == "cfg_attr";
        if conditional && !self.cfg_allowed {
            let message = if names_test(node) {
                format!(
                    "`#[{written}(...)]` names `test`, so it sets code apart for a test build, \
                     which Verus never sees; {}",
                    no_test(self.kind)
                )
            } else {
                format!(
                    "`#[{written}(...)]` here can hide code from Verus and ship it in the plain \
                     build, or the reverse; delete it: only `#[cfg(verus_only)]` on a `use` of \
                     what proofs alone need, or on a module of formulas and proofs alone, or on \
                     an implementation of a trait that holds formulas alone, may stand"
                )
            };
            self.found("hidden", line, message);
        }
        let outer = std::mem::replace(&mut self.in_attribute, true);
        visit::visit_attribute(self, node);
        self.in_attribute = outer;
    }

    fn visit_block(&mut self, node: &'ast verus_syn::Block) {
        let outer = std::mem::replace(&mut self.in_body, true);
        visit::visit_block(self, node);
        self.in_body = outer;
    }

    fn visit_arm(&mut self, node: &'ast verus_syn::Arm) {
        if let Some(caught) = wild(&node.pat) {
            let message = format!(
                "`{caught}` matches every case not named above it{}; name each case, so that a \
                 new one fails the build until someone decides it",
                a_case_with_its_path(&caught)
            );
            self.found("wildcards", node.pat.span().start().line, message);
        }
        visit::visit_arm(self, node);
    }

    fn visit_expr_match(&mut self, node: &'ast verus_syn::ExprMatch) {
        // On a tuple, built on the spot or held in a value, a catch-all in one position of an arm
        // catches every case of that position, whatever the other positions name.
        for arm in &node.arms {
            if wild(&arm.pat).is_some() {
                continue;
            }
            let mut caught = None;
            for case in cases(&arm.pat) {
                if let Pat::Tuple(tuple) = case {
                    caught = caught.or_else(|| tuple.elems.iter().find_map(wild));
                }
            }
            if let Some(caught) = caught {
                let message = format!(
                    "`{caught}` in a position of a tuple an arm matches catches every case of \
                     that position{}; name each case, so that a new one fails the build until \
                     someone decides it",
                    a_case_with_its_path(&caught)
                );
                self.found("wildcards", arm.pat.span().start().line, message);
            }
        }
        // Inside the fields of a variant, a catch-all where another arm names a variant
        // (`Some(Stage::Open)`, then `Some(_)`) catches every other case of that place.
        let places: Vec<Vec<(Vec<String>, Place)>> = node
            .arms
            .iter()
            .map(|arm| {
                let mut out = Vec::new();
                places_of(&arm.pat, &mut Vec::new(), &mut out);
                out
            })
            .collect();
        for (at, arm) in node.arms.iter().enumerate() {
            let tuple_found = cases(&arm.pat).iter().any(|case| {
                matches!(case, Pat::Tuple(tuple) if tuple.elems.iter().any(|e| wild(e).is_some()))
            });
            if wild(&arm.pat).is_some() || tuple_found {
                continue;
            }
            let caught = places[at].iter().find_map(|(place, what)| {
                let Place::Wild(caught) = what else {
                    return None;
                };
                let named = places
                    .iter()
                    .enumerate()
                    .filter(|(other, _)| *other != at)
                    .find_map(|(_, others)| {
                        others.iter().find_map(|(there, what)| match what {
                            Place::Variant(variant) if there == place => Some(variant.clone()),
                            Place::Variant(_) | Place::Wild(_) => None,
                        })
                    })?;
                Some((
                    caught.clone(),
                    place.last().cloned().unwrap_or_default(),
                    named,
                ))
            });
            if let Some((caught, inside, named)) = caught {
                let message = format!(
                    "`{caught}` in a field of `{inside}` catches every case of that field, where \
                     another arm names `{named}`{}; name each case, so that a new one fails the \
                     build until someone decides it",
                    a_case_with_its_path(&caught)
                );
                self.found("wildcards", arm.pat.span().start().line, message);
            }
        }
        visit::visit_expr_match(self, node);
    }
}

/// Every name a `use` tree binds, and every `*`, after the path `prefix`.
pub fn imports_of(
    tree: &verus_syn::UseTree,
    prefix: &mut Vec<String>,
    ghost: bool,
    out: &mut Vec<Import>,
) {
    let line = tree.span().start().line;
    match tree {
        verus_syn::UseTree::Path(path) => {
            prefix.push(path.ident.to_string());
            imports_of(&path.tree, prefix, ghost, out);
            prefix.pop();
        }
        verus_syn::UseTree::Group(group) => {
            for tree in &group.items {
                imports_of(tree, prefix, ghost, out);
            }
        }
        verus_syn::UseTree::Name(name) => out.push(Import {
            path: prefix.clone(),
            name: Some(name.ident.to_string()),
            renamed: false,
            ghost,
            line,
        }),
        verus_syn::UseTree::Rename(rename) => out.push(Import {
            path: prefix.clone(),
            name: Some(rename.rename.to_string()),
            renamed: true,
            ghost,
            line,
        }),
        verus_syn::UseTree::Glob(_) => out.push(Import {
            path: prefix.clone(),
            name: None,
            renamed: false,
            ghost,
            line,
        }),
    }
}

/// The source of every package published on crates.io, as `Cargo.lock` writes it.
pub const CRATES_IO: &str = "registry+https://github.com/rust-lang/crates.io-index";

/// The findings of `patches` in the text of a workspace's root manifest at `path`.
pub fn patches(path: &Path, text: &str) -> Vec<Finding> {
    let document = match text.parse::<toml_edit::Document<String>>() {
        Ok(document) => document,
        Err(error) => {
            return vec![Finding {
                rule: "patches",
                path: path.to_path_buf(),
                line: 1,
                message: format!("the root manifest does not parse as TOML: {error}"),
            }];
        }
    };
    ["patch", "replace"]
        .into_iter()
        .filter(|table| document.contains_key(table))
        .map(|table| Finding {
            rule: "patches",
            path: path.to_path_buf(),
            line: text
                .lines()
                .position(|line| {
                    let line = line.trim_start();
                    line.starts_with(&format!("[{table}")) || line.starts_with(table)
                })
                .map_or(1, |index| index + 1),
            message: format!(
                "the root manifest has `[{table}]`, which puts another package in place of the \
                 one the manifests name, for Verus too; delete it, and depend on what a proved \
                 crate needs from crates.io"
            ),
        })
        .collect()
}

/// One `[[package]]` of a lockfile.
struct Locked {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
    dependencies: Vec<String>,
    line: usize,
}

/// The packages of a lockfile, or why it cannot be read.
fn locked(text: &str) -> Result<Vec<Locked>, String> {
    let document = text
        .parse::<toml_edit::Document<String>>()
        .map_err(|error| format!("does not parse as TOML: {error}"))?;
    let packages = document
        .get("package")
        .and_then(toml_edit::Item::as_array_of_tables)
        .ok_or("has no `[[package]]`")?;
    let lines: Vec<&str> = text.lines().collect();
    let mut found = Vec::new();
    let mut from = 0;
    for package in packages {
        let field = |key: &str| package.get(key).and_then(toml_edit::Item::as_str);
        let name = field("name").ok_or("has a `[[package]]` without a name")?;
        let version = field("version").ok_or("has a `[[package]]` without a version")?;
        let header = format!("name = \"{name}\"");
        let line = lines
            .iter()
            .skip(from)
            .position(|line| line.trim() == header)
            .map_or(1, |index| from + index + 1);
        from = line;
        let dependencies = package
            .get("dependencies")
            .and_then(toml_edit::Item::as_array)
            .map(|deps| deps.iter().filter_map(|d| d.as_str()).map(String::from))
            .map(Iterator::collect)
            .unwrap_or_default();
        found.push(Locked {
            name: name.to_string(),
            version: version.to_string(),
            source: field("source").map(String::from),
            checksum: field("checksum").map(String::from),
            dependencies,
            line,
        });
    }
    Ok(found)
}

/// The package a lockfile's dependency names: `name`, `name version` or `name version (source)`.
fn named<'a>(packages: &'a [Locked], dependency: &str) -> Option<&'a Locked> {
    let mut parts = dependency.splitn(3, ' ');
    let name = parts.next()?;
    let version = parts.next();
    let source = parts
        .next()
        .map(|source| source.trim_start_matches('(').trim_end_matches(')'));
    packages.iter().find(|p| {
        p.name == name
            && version.is_none_or(|version| p.version == version)
            && source.is_none_or(|source| p.source.as_deref() == Some(source))
    })
}

/// The findings of `provenance` in the text of a lockfile at `path`: every package the proved
/// crates named build on, at any depth, is one of them or comes from crates.io with a checksum,
/// and `vstd` is at the version `vstd` pins.
pub fn provenance(
    path: &Path,
    text: &str,
    vstd: &str,
    proved: &BTreeSet<&str>,
    macros: &BTreeSet<&str>,
) -> Vec<Finding> {
    let finding = |line: usize, message: String| Finding {
        rule: "provenance",
        path: path.to_path_buf(),
        line,
        message,
    };
    let packages = match locked(text) {
        Ok(packages) => packages,
        Err(why) => return vec![finding(1, format!("the lockfile {why}"))],
    };
    let is_proved = |p: &Locked| p.source.is_none() && proved.contains(p.name.as_str());
    // The frame's macros from a path are accepted where the frame is: as members of the frame's
    // own workspace.
    let is_frames_macro = |p: &Locked| p.source.is_none() && macros.contains(p.name.as_str());
    // The release of the frame the workspace builds on, which the frame's macros from crates.io
    // must be of.
    let frame_release = packages
        .iter()
        .find(|p| p.name == crate::workspace::FRAME)
        .map(|p| p.version.as_str());
    let mut next: Vec<&Locked> = packages.iter().filter(|p| is_proved(p)).collect();
    let mut seen: BTreeSet<(&str, &str, Option<&str>)> = BTreeSet::new();
    let mut findings = Vec::new();
    while let Some(package) = next.pop() {
        if !seen.insert((&package.name, &package.version, package.source.as_deref())) {
            continue;
        }
        for dependency in &package.dependencies {
            match named(&packages, dependency) {
                Some(found) => next.push(found),
                None => findings.push(finding(
                    package.line,
                    format!(
                        "`{}` depends on `{dependency}`, which the lockfile does not hold; run \
                         `cargo update -w` and check again",
                        package.name
                    ),
                )),
            }
        }
        if is_proved(package) || is_frames_macro(package) {
            continue;
        }
        let shown = format!("`{} {}`", package.name, package.version);
        let named_as_macros = crate::workspace::MACROS.contains(&package.name.as_str());
        if named_as_macros && package.source.is_none() {
            findings.push(finding(
                package.line,
                format!(
                    "{shown} is named as the frame's macros but comes from a path in a workspace \
                     that does not hold the frame, so it is a crate of this workspace's own, and \
                     what it writes is not what the rules read; depend on `{} = \"=<the \
                     frame's version>\"` from crates.io, and delete the crate of that name",
                    package.name
                ),
            ));
            continue;
        }
        if named_as_macros
            && package.source.as_deref() == Some(CRATES_IO)
            && frame_release.is_some_and(|frame| frame != package.version)
        {
            findings.push(finding(
                package.line,
                format!(
                    "{shown} is not of the frame's release, `{} {}`; the frame's macros are of \
                     the release of the frame they write for: depend on `{} = \"={}\"`",
                    crate::workspace::FRAME,
                    frame_release.unwrap_or_default(),
                    package.name,
                    frame_release.unwrap_or_default()
                ),
            ));
        }
        match package.source.as_deref() {
            Some(CRATES_IO) => {}
            Some(other) => findings.push(finding(
                package.line,
                format!(
                    "{shown}, which a proved crate builds on, comes from `{other}`, not from \
                     crates.io, so it can hold any code; depend on it from crates.io"
                ),
            )),
            None => findings.push(finding(
                package.line,
                format!(
                    "{shown}, which a proved crate builds on, comes from a path and is no proved \
                     crate of the workspace, so Verus would build on code it never proves; \
                     depend on it from crates.io, or prove it"
                ),
            )),
        }
        if package.source.as_deref() == Some(CRATES_IO) && package.checksum.is_none() {
            findings.push(finding(
                package.line,
                format!(
                    "{shown} has no checksum in the lockfile, so nothing holds it to what \
                     crates.io published; delete its entry and let cargo write it again"
                ),
            ));
        }
        if package.name == "vstd" && package.version != vstd {
            findings.push(finding(
                package.line,
                format!(
                    "{shown} is not the version pinned for the Verus this workspace proves with \
                     (`[workspace.metadata.trustbelt.verus] vstd = \"{vstd}\"`); depend on `vstd = \
                     \"={vstd}\"`, or change the pins of Verus together"
                ),
            ));
        }
    }
    findings.sort_by_key(|f| f.line);
    findings
}

/// The findings of the rules of the workspace as a whole, `patches` and `provenance`, with paths
/// relative to `root`. `proved` names the workspace's proved crates.
pub fn workspace(
    root: &Path,
    vstd: &str,
    proved: &BTreeSet<&str>,
    macros: &BTreeSet<&str>,
) -> anyhow::Result<Vec<Finding>> {
    let manifest = std::fs::read_to_string(root.join("Cargo.toml"))?;
    let mut found = patches(Path::new("Cargo.toml"), &manifest);
    let lock = Path::new("Cargo.lock");
    match std::fs::read_to_string(root.join(lock)) {
        Ok(text) => found.extend(provenance(lock, &text, vstd, proved, macros)),
        Err(error) => found.push(Finding {
            rule: "provenance",
            path: lock.to_path_buf(),
            line: 1,
            message: format!(
                "cannot read the lockfile ({error}); it says where every package comes from, \
                 and `cargo metadata` writes it: commit it"
            ),
        }),
    }
    Ok(found)
}

/// What a plain crate is told to do with a block of the domain.
fn move_to_domain() -> String {
    format!(
        "move the code into a domain crate, one that sets `[package.metadata.verus] verify = \
         true`; of the frame's traits a plain crate implements only {}, and beside them the port \
         a `bounded_context!` writes (`ShopPort`) and the ports an application crate declares",
        PLAIN_TRAITS.map(|name| format!("`{name}`")).join(", ")
    )
}

/// Every identifier in the tokens, at any depth.
/// The findings of `plain` in a plain crate's manifest: a dependency on the frame's blocks, under
/// any name, would let the crate call a block under a name the rules do not know.
pub fn plain_dependencies(package: &Package) -> Vec<Finding> {
    let path = package.manifest_path.as_std_path();
    let text = std::fs::read_to_string(path).unwrap_or_default();
    package
        .dependencies
        .iter()
        .filter(|dependency| dependency.name == "trustbelt-macros")
        .map(|dependency| {
            let written = dependency.rename.as_deref().unwrap_or("trustbelt-macros");
            Finding {
                rule: "plain",
                path: path.to_path_buf(),
                line: line_of(&text, written),
                message: format!(
                    "the crate depends on `trustbelt-macros`{}, the frame's blocks, which write \
                     implementations of the frame's traits that Verus does not verify in a plain \
                     crate; delete the dependency: {}",
                    match &dependency.rename {
                        Some(rename) => format!(" under the name `{rename}`"),
                        None => String::new(),
                    },
                    move_to_domain()
                ),
            }
        })
        .collect()
}

/// Every name a `use` writes: each segment of its paths, each name it imports, and both names of
/// each rename.
fn use_names(tree: &verus_syn::UseTree, out: &mut Vec<String>) {
    match tree {
        verus_syn::UseTree::Path(path) => {
            out.push(path.ident.to_string());
            use_names(&path.tree, out);
        }
        verus_syn::UseTree::Name(name) => out.push(name.ident.to_string()),
        verus_syn::UseTree::Rename(rename) => {
            out.push(rename.ident.to_string());
            out.push(rename.rename.to_string());
        }
        verus_syn::UseTree::Group(group) => {
            for tree in &group.items {
                use_names(tree, out);
            }
        }
        verus_syn::UseTree::Glob(_) => {}
    }
}

fn idents_in(tokens: proc_macro2::TokenStream, out: &mut Vec<String>) {
    for token in tokens {
        match token {
            proc_macro2::TokenTree::Ident(ident) => out.push(ident.to_string()),
            proc_macro2::TokenTree::Group(group) => idents_in(group.stream(), out),
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
}

/// The findings of `hidden` about `#[cfg(verus_only)]` imports, across the files of a crate. Such
/// an import binds a name when Verus builds the crate and not in the plain build, which could find
/// the same name elsewhere and run other code than was proved. So under `cfg(verus_only)` only a
/// name without `as`, from `vstd`, the frame or the crate, never `*`; a name the crate declares
/// once, when it comes from the crate, and none, when it comes from `vstd` or the frame; and in a
/// crate with no `*` import but `vstd::prelude::*`, in any file, so that no module reads another's
/// such import with `*`. That such a name stands only where the plain build erases it is held
/// where each file and what its blocks become are read (`ghost_in_executable`).
fn ghost_imports(files: &[(&Path, &Facts)], shared: &BTreeSet<String>) -> Vec<Finding> {
    let declared = |name: &str| {
        files
            .iter()
            .flat_map(|(_, facts)| facts.declared.iter())
            .filter(|declared| *declared == name)
            .count()
    };
    let any_ghost = files
        .iter()
        .any(|(_, facts)| facts.imports.iter().any(|import| import.ghost));
    let mut findings = Vec::new();
    for (path, facts) in files {
        let globs: Vec<&Import> = facts
            .imports
            .iter()
            .filter(|import| {
                !import.ghost && import.name.is_none() && import.path != ["vstd", "prelude"]
            })
            .collect();
        for import in facts.imports.iter().filter(|import| import.ghost) {
            let written = import.written();
            let under = "`#[cfg(verus_only)]` binds this name when Verus builds the crate and not \
                         in the plain build, which could find the name elsewhere and run other \
                         code than was proved";
            let why = match &import.name {
                None => Some(format!(
                    "`use {written}` imports everything under `#[cfg(verus_only)]`; {under}; \
                     import each name proofs need by its name"
                )),
                Some(_) if import.renamed => Some(format!(
                    "`use {written}` renames under `#[cfg(verus_only)]`; {under}; import the \
                     name as it is named"
                )),
                Some(_)
                    if !GHOST_SOURCES.contains(&import.first())
                        && !shared.contains(import.first()) =>
                {
                    Some(format!(
                        "`use {written}` imports from `{}` under `#[cfg(verus_only)]`; {under}; \
                         import from `vstd`, `trustbelt_domain`, a crate of shared values the \
                         crate depends on (in an application crate, a domain crate it depends \
                         on), or a path from `crate`",
                        import.first()
                    ))
                }
                Some(name) if import.first() == "crate" && declared(name) > 1 => Some(format!(
                    "`use {written}` under `#[cfg(verus_only)]` names `{name}`, which the crate \
                     declares more than once; {under}; give the items different names"
                )),
                Some(name) if import.first() != "crate" && declared(name) > 0 => Some(format!(
                    "`use {written}` under `#[cfg(verus_only)]` names `{name}`, which the crate \
                     declares too; {under}; give the crate's item another name"
                )),
                Some(_) => None,
            };
            if let Some(why) = why {
                findings.push(Finding {
                    rule: "hidden",
                    path: path.to_path_buf(),
                    line: import.line,
                    message: why,
                });
            }
        }
        if any_ghost {
            for glob in &globs {
                findings.push(Finding {
                    rule: "hidden",
                    path: path.to_path_buf(),
                    line: glob.line,
                    message: format!(
                        "`use {}` imports everything, in a crate with `#[cfg(verus_only)]` \
                         imports: a name such an import binds when Verus builds the crate, in \
                         this file or in the module this one reads with `*` (`use super::*`), \
                         could be bound by this one in the plain build, or by none, and run \
                         other code than was proved; import each name the file needs from there \
                         by its name",
                        glob.written()
                    ),
                });
            }
        }
    }
    findings
}

/// The refusal of a field taken by its position, `.0`, outside `value_objects!`.
fn inside_by_position() -> String {
    "`.0` takes a value apart outside `value_objects!`, where its number would mix with others \
     of another meaning; write what you need of it as an operation of the value in \
     `value_objects!` (`fn count(self) -> nat { self }`), and call it here"
        .into()
}

/// The refusal of `T(..)` on a number of `value_objects!` outside it, with anything but one
/// literal of example data inside.
fn inside_by_wrapper(number: &str) -> String {
    format!(
        "`{number}(..)` builds a value from a bare number, or takes one apart, outside \
         `value_objects!`; write a constant of `{number}` (`{number}::THREE`), an operation of \
         it, or, in example data alone, its number written out (`{number}(7)`)"
    )
}

/// The refusal of `T(..)` on a text of `value_objects!` outside it, with anything but its content
/// written out in example data inside.
fn inside_a_text(text: &str) -> String {
    format!(
        "`{text}(..)` builds a text, or takes one apart, outside `value_objects!`; a text arrives \
         in a command and is stored, copied and compared as it is, never made or looked into: \
         write the value that holds it (`command.address`), or, in example data alone, its \
         content written out (`{text}(\"12 Mill Lane\")`)"
    )
}

/// The refusal of `T(..)` on a list of `value_objects!` outside it, with anything but its
/// elements written out in example data inside.
fn inside_a_list(list: &str) -> String {
    format!(
        "`{list}(..)` builds a list, or takes one apart, outside `value_objects!`; a list is made \
         with its operations, `{list}::EMPTY` and `.with(..)`, changed by a condition with \
         `.without(..)` and `.replacing(..)`, and read with `all`, `any`, `has`, `sum`, `first` \
         and the rest; the application makes one with `{list}::new(&[..])`; or, in example data \
         alone, written with its elements (`{list}([..])`)"
    )
}

/// The refusal of a list of example data written with more elements than the most it holds.
fn listed_past_its_bound(list: &str, written: usize, most: usize) -> String {
    format!(
        "`{list}([..])` in example data writes {written} elements, and `{list}` holds at most \
         {most}: the list `with` makes holds no more, and the domain reads no more of one that \
         arrives longer, so Verus would read the first {most}; write at most {most} elements, or \
         raise the most `{list}` holds in `value_objects!` (`{list}(List<..>, at most {written});`), \
         at most 32"
    )
}

/// The refusal of a number or a text written in example data as a list, `OrderId([..])`.
fn listed_not_a_list(value: &str) -> String {
    format!(
        "`{value}([..])` writes `{value}` with a list of elements, which only a list of \
         `value_objects!` holds; write a number with its number (`OrderId(7)`) and a text with its \
         content (`Address(\"12 Mill Lane\")`)"
    )
}

/// The values `value_objects!` declares in a crate that example data writes with a literal
/// inside: numbers (`OrderId(7)`) and texts (`Address("12 Mill Lane")`).
struct Values<'a> {
    numbers: &'a BTreeSet<&'a str>,
    texts: &'a BTreeSet<&'a str>,
}

/// The refusal of `std`, `core` or `alloc` renamed.
fn standard_renamed(from: &str, to: &str) -> String {
    format!(
        "`{from} as {to}` renames the standard library, so a macro the rules know by its path \
         could be called by another; write `{from}` as it is named"
    )
}

/// The cases of a pattern: those joined with `|`, or the pattern itself.
fn cases(pat: &Pat) -> Vec<&Pat> {
    match pat {
        Pat::Or(or) => or.cases.iter().flat_map(cases).collect(),
        Pat::Paren(paren) => cases(&paren.pat),
        other => vec![other],
    }
}

/// What a pattern writes at a place inside an arm: a variant, or a catch-all.
enum Place {
    Variant(String),
    Wild(String),
}

/// The written path of a pattern, as `Stage::Open`.
fn written(path: &verus_syn::Path) -> String {
    path.segments
        .iter()
        .map(|segment| segment.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

/// What each place inside a pattern writes, a place being the variants and fields that lead to
/// it (`Some(Stage::Open)` writes `Stage::Open` in the first field of `Some`); a position of a
/// tuple is a place too.
fn places_of(pat: &Pat, place: &mut Vec<String>, out: &mut Vec<(Vec<String>, Place)>) {
    match pat {
        Pat::Or(or) => {
            for case in &or.cases {
                places_of(case, place, out);
            }
        }
        Pat::Paren(paren) => places_of(&paren.pat, place, out),
        Pat::Reference(reference) => places_of(&reference.pat, place, out),
        Pat::Type(typed) => places_of(&typed.pat, place, out),
        Pat::Path(path) => out.push((place.clone(), Place::Variant(written(&path.path)))),
        Pat::TupleStruct(tuple) => {
            let variant = written(&tuple.path);
            out.push((place.clone(), Place::Variant(variant.clone())));
            for (index, elem) in tuple.elems.iter().enumerate() {
                place.push(format!("{variant}.{index}"));
                place.push(variant.clone());
                places_of(elem, place, out);
                place.pop();
                place.pop();
                if matches!(elem, Pat::Rest(_)) {
                    break;
                }
            }
        }
        Pat::Struct(fields) => {
            let variant = written(&fields.path);
            out.push((place.clone(), Place::Variant(variant.clone())));
            for field in &fields.fields {
                let member = match &field.member {
                    verus_syn::Member::Named(name) => name.to_string(),
                    verus_syn::Member::Unnamed(index) => index.index.to_string(),
                };
                place.push(format!("{variant}.{member}"));
                place.push(variant.clone());
                places_of(&field.pat, place, out);
                place.pop();
                place.pop();
            }
        }
        Pat::Tuple(tuple) => {
            for (index, elem) in tuple.elems.iter().enumerate() {
                place.push(format!("().{index}"));
                place.push("()".into());
                places_of(elem, place, out);
                place.pop();
                place.pop();
            }
        }
        Pat::Ident(ident) if ident.subpat.is_none() && ident.ident == "None" => {
            out.push((place.clone(), Place::Variant("None".into())));
        }
        other => {
            if let Some(caught) = wild(other) {
                out.push((place.clone(), Place::Wild(caught)));
            }
        }
    }
}

/// The lines of each `#[path ...]` inside a stream of tokens.
fn paths_in(tokens: proc_macro2::TokenStream) -> Vec<usize> {
    let mut lines = Vec::new();
    let mut hash = false;
    for token in tokens {
        match token {
            proc_macro2::TokenTree::Group(group) => {
                let mut inside = group.stream().into_iter();
                let first = inside.next();
                if hash
                    && group.delimiter() == proc_macro2::Delimiter::Bracket
                    && let Some(proc_macro2::TokenTree::Ident(ident)) = &first
                    && ident == "path"
                {
                    lines.push(ident.span().start().line);
                }
                lines.extend(paths_in(group.stream()));
                hash = false;
            }
            proc_macro2::TokenTree::Punct(punct) => hash = punct.as_char() == '#',
            proc_macro2::TokenTree::Ident(_) | proc_macro2::TokenTree::Literal(_) => hash = false,
        }
    }
    lines
}

/// The macros called inside a stream of tokens: each name followed by `!`, with its line.
fn macros_in(tokens: proc_macro2::TokenStream, out: &mut Vec<(String, usize)>) {
    let mut previous: Option<proc_macro2::Ident> = None;
    for token in tokens {
        match token {
            proc_macro2::TokenTree::Punct(punct) if punct.as_char() == '!' => {
                if let Some(ident) = previous.take() {
                    out.push((ident.to_string(), ident.span().start().line));
                }
            }
            proc_macro2::TokenTree::Ident(ident) => previous = Some(ident),
            proc_macro2::TokenTree::Group(group) => {
                previous = None;
                macros_in(group.stream(), out);
            }
            proc_macro2::TokenTree::Punct(_) | proc_macro2::TokenTree::Literal(_) => {
                previous = None;
            }
        }
    }
}

/// The macros called inside a stream of tokens, as a call is written: a name, `!` and a group
/// (`aggregate! { .. }`, `crate::x::__part_a_of_b!()`), each with its line; `a != b` is none.
fn calls_in(tokens: proc_macro2::TokenStream, out: &mut Vec<(String, usize)>) {
    let trees: Vec<proc_macro2::TokenTree> = tokens.into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            proc_macro2::TokenTree::Ident(ident)
                if matches!(trees.get(at + 1), Some(proc_macro2::TokenTree::Punct(bang))
                    if bang.as_char() == '!')
                    && matches!(trees.get(at + 2), Some(proc_macro2::TokenTree::Group(_))) =>
            {
                out.push((ident.to_string(), ident.span().start().line));
            }
            proc_macro2::TokenTree::Group(group) => calls_in(group.stream(), out),
            proc_macro2::TokenTree::Ident(_)
            | proc_macro2::TokenTree::Punct(_)
            | proc_macro2::TokenTree::Literal(_) => {}
        }
    }
}

/// What a pattern of an arm writes to match every remaining case: `_`, `..`, a plain name such
/// as `other` or `Rest`, `x @ _`, either of them after `A |`, behind `&` or in parentheses, or a
/// tuple or slice of nothing else.
/// What a catch-all `caught` that is a plain name written as a case (`Paid`, `NotBooked`) most
/// likely is: a case written without its path, which binds whatever stands there.
fn a_case_with_its_path(caught: &str) -> String {
    if caught.starts_with(|c: char| c.is_ascii_uppercase())
        && caught
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        format!(
            ": a plain name binds whatever stands there, so a case is written with the path of \
             its type, `<Type>::{caught}`, as a state of the shop's order is `Order::Paid`"
        )
    } else {
        String::new()
    }
}

fn wild(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Wild(_) => Some("_".into()),
        Pat::Rest(_) => Some("..".into()),
        Pat::Ident(ident) => match &ident.subpat {
            Some((_, sub)) => wild(sub),
            None => {
                // A plain name is a binding whatever its case: the lints that keep bindings in
                // snake case do not reach a `spec fn`, and whether a name is a variant, a
                // constant or a unit struct is known only to the compiler. `None`, the prelude's
                // variant, is the one name taken as no binding; write any other with its path.
                let name = ident.ident.to_string();
                (name != "None").then_some(name)
            }
        },
        Pat::Or(or) => or.cases.iter().find_map(wild),
        Pat::Paren(paren) => wild(&paren.pat),
        Pat::Reference(reference) => wild(&reference.pat).map(|inner| format!("&{inner}")),
        Pat::Type(typed) => wild(&typed.pat),
        Pat::Tuple(tuple) => {
            let parts: Option<Vec<String>> = tuple.elems.iter().map(wild).collect();
            parts.map(|parts| format!("({})", parts.join(", ")))
        }
        Pat::Slice(slice) => {
            let parts: Option<Vec<String>> = slice.elems.iter().map(wild).collect();
            parts.map(|parts| format!("[{}]", parts.join(", ")))
        }
        _ => None,
    }
}

/// The arguments of an attribute such as `verifier(rlimit(10))` or `cfg_attr(test, allow(x))`.
fn arguments(attr: &Attribute) -> Vec<Meta> {
    attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
        .map(|metas| metas.into_iter().collect())
        .unwrap_or_default()
}

/// The line of a manifest that starts with the text, or the first.
fn line_of(text: &str, needle: &str) -> usize {
    text.lines()
        .position(|line| line.trim_start().starts_with(needle))
        .map_or(1, |index| index + 1)
}

/// The findings of the rule `declared` for a crate of a kind.
pub fn declared(package: &Package, kind: Kind) -> Vec<Finding> {
    let path = package.manifest_path.as_std_path();
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let line = line_of(&text, "[package.metadata.verus]");
    let mut findings = Vec::new();
    let mut found = |message: String| {
        findings.push(Finding {
            rule: "declared",
            path: path.to_path_buf(),
            line,
            message,
        });
    };
    let table = &package.metadata["verus"];
    let verify = match table {
        serde_json::Value::Null => None,
        serde_json::Value::Object(keys) => {
            for key in keys.keys().filter(|key| *key != "verify") {
                found(format!(
                    "`[package.metadata.verus]` has the key `{key}`, which changes what `cargo \
                     verus` does with the crate behind the rules' back; delete it: the table \
                     holds `verify` alone"
                ));
            }
            match &table["verify"] {
                serde_json::Value::Null => None,
                serde_json::Value::Bool(verify) => Some(*verify),
                other => {
                    found(format!(
                        "`[package.metadata.verus] verify = {other}` is no boolean; write \
                         `verify = true` for a crate Verus proves, and nothing (or `false`) for \
                         a plain crate"
                    ));
                    None
                }
            }
        }
        other => {
            found(format!(
                "`package.metadata.verus` is `{other}`, not a table; write `[package.metadata.verus] \
                 verify = true` for a crate Verus proves, and nothing for a plain crate"
            ));
            None
        }
    };
    if kind == Kind::Macros && verify == Some(true) {
        found(format!(
            "`{}` is one of the frame's macros, a procedural macro Verus does not verify; what it \
             writes is proved where a domain calls it. Delete `verify = true`",
            package.name
        ));
    }
    if kind == Kind::Frame && verify != Some(true) {
        found(format!(
            "`{}` is the frame and is not proved: every domain relies on its lemmas; write \
             `[package.metadata.verus] verify = true`",
            crate::workspace::FRAME
        ));
    }
    findings.extend(layer(package, kind, path, &text));
    findings
}

/// The findings of the rule `declared` about the line `layer` of `[package.metadata.trustbelt]`,
/// which makes a proved crate an application crate: its one value is `"application"`, and it
/// stands only beside `verify = true`, in a crate other than the frame and its macros.
fn layer(package: &Package, kind: Kind, path: &Path, text: &str) -> Vec<Finding> {
    let (key, application) = crate::workspace::LAYER;
    let written = &package.metadata["trustbelt"][key];
    if written.is_null() {
        return Vec::new();
    }
    let lines = application_lines();
    let means = "the line `layer` makes a proved crate an application crate, the layer above the \
                 domain, written by hand";
    let message = match (written.as_str(), kind) {
        (Some(value), Kind::Application) if value == application => return Vec::new(),
        (Some(value), Kind::Plain) if value == application => format!(
            "`[package.metadata.trustbelt] layer = \"{application}\"` stands in a crate Verus \
             does not verify; {means}, and nothing proves this one: write both lines of an \
             application crate,\n{lines}\nor delete the line, for a plain crate"
        ),
        (Some(value), Kind::Frame | Kind::Macros) if value == application => format!(
            "`[package.metadata.trustbelt] layer = \"{application}\"` stands in `{}`, {}; \
             {means}, and this crate is none: delete the line",
            package.name,
            crate_called(kind)
        ),
        (
            Some(_) | None,
            Kind::Domain | Kind::Application | Kind::Plain | Kind::Frame | Kind::Macros,
        ) => {
            format!(
                "`[package.metadata.trustbelt] layer = {written}` names no layer the tool knows; \
                 {means}, and `\"{application}\"` is its one value: write both lines of an \
                 application crate,\n{lines}\nor delete the line"
            )
        }
    };
    vec![Finding {
        rule: "declared",
        path: path.to_path_buf(),
        line: line_of(text, key),
        message,
    }]
}

/// The findings of the manifest rule for a proved crate of a kind; `domain` names the workspace's
/// domain crates, and `applications` its application crates.
pub fn manifest(
    package: &Package,
    kind: Kind,
    domain: &BTreeSet<&str>,
    applications: &BTreeSet<&str>,
) -> Vec<Finding> {
    let path = package.manifest_path.as_std_path();
    let dir = path.parent().unwrap_or(Path::new(""));
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let line_of = |needle: &str| line_of(&text, needle);
    // The first line that holds the text, for what can be written in more than one place.
    let line_with = |needle: &str| {
        text.lines()
            .position(|line| line.contains(needle))
            .map_or(1, |index| index + 1)
    };
    let mut findings = Vec::new();
    let mut found = |line: usize, message: String| {
        findings.push(Finding {
            rule: "manifest",
            path: path.to_path_buf(),
            line,
            message,
        });
    };
    let mut for_tests = Vec::new();
    for dependency in &package.dependencies {
        let name = dependency.name.as_str();
        let key = dependency.rename.as_deref().unwrap_or(name);
        if dependency.kind == DependencyKind::Development {
            for_tests.push(key);
            continue;
        }
        // The layers stand one way: a domain crate depends on no application crate.
        if kind == Kind::Domain && applications.contains(name) {
            found(
                line_of(key),
                format!(
                    "depends on `{name}`, an application crate; the layers stand one way, the \
                     application above the domain, so that no rule of the business rests on the \
                     code that connects it to the world: delete the dependency, move what both \
                     need into this crate or a crate of shared values, and let `{name}` depend \
                     on it"
                ),
            );
            continue;
        }
        // An application crate is written by hand: it calls no block.
        if kind == Kind::Application && name == crate::workspace::BLOCK_MACROS {
            found(
                line_of(key),
                format!(
                    "depends on `{name}`, the crate of the frame's blocks; an application crate \
                     is written by hand inside `verus!`, and the forms of an application are not \
                     built: delete the dependency, and write the domain it needs in the blocks \
                     of a domain crate it depends on"
                ),
            );
            continue;
        }
        let allowed = match kind {
            Kind::Frame => FRAME_DEPENDENCIES.contains(&name),
            Kind::Domain | Kind::Plain => {
                ALLOWED_DEPENDENCIES.contains(&name) || domain.contains(name)
            }
            Kind::Application => APPLICATION_DEPENDENCIES.contains(&name) || domain.contains(name),
            Kind::Macros => {
                MACRO_DEPENDENCIES.contains(&name)
                    || (package.name.as_str() == crate::workspace::BLOCK_MACROS
                        && crate::workspace::MACROS.contains(&name)
                        && name != crate::workspace::BLOCK_MACROS)
            }
        };
        if !allowed {
            let only = match kind {
                Kind::Frame => "the frame depends only on vstd",
                Kind::Domain | Kind::Plain => {
                    "a domain crate depends only on vstd, trustbelt-domain, trustbelt-macros and \
                     the workspace's crates of shared values"
                }
                Kind::Application => {
                    "an application crate depends only on vstd, trustbelt-domain and the \
                     workspace's domain crates: let what it needs of the world arrive through a \
                     trait it declares, which a plain crate implements"
                }
                Kind::Macros => {
                    "the frame's macros depend only on proc-macro2, quote and syn, each pinned \
                     with `=`, and trustbelt-macros on trustbelt-dsl"
                }
            };
            let then = match kind {
                Kind::Application => "",
                Kind::Domain | Kind::Plain | Kind::Frame | Kind::Macros => {
                    ": let what it needs arrive as a value"
                }
            };
            found(line_of(key), format!("depends on `{name}`; {only}{then}"));
        } else if kind == Kind::Macros && MACRO_DEPENDENCIES.contains(&name) && !exact(dependency) {
            found(
                line_of(key),
                format!(
                    "depends on `{name} = \"{}\"`, which cargo may resolve to another version \
                     than the one the macros were read and tested with; pin it with `=`, as \
                     `{name} = \"=1.2.3\"`",
                    dependency.req
                ),
            );
        }
        if dependency.rename.is_some() && kind != Kind::Plain {
            found(
                line_of(key),
                format!(
                    "depends on `{name}` under the name `{key}`, so a path in the code that names \
                     `{key}` means another crate than it says; depend on it under its own name"
                ),
            );
        }
        if let Some(platform) = &dependency.target {
            let message = if platform.to_string().contains("test") {
                format!(
                    "depends on `{name}` under `[target.'{platform}'.dependencies]`, for tests; \
                     {}",
                    no_test(kind)
                )
            } else {
                format!(
                    "depends on `{name}` only under `[target.'{platform}'.dependencies]`, so \
                     one build can differ from the one proved; declare it under \
                     `[dependencies]`, for every build"
                )
            };
            found(line_with("[target."), message);
        }
    }
    if !for_tests.is_empty() || dev_dependencies(&text) {
        let named = if for_tests.is_empty() {
            String::new()
        } else {
            format!(" ({})", for_tests.join(", "))
        };
        found(
            line_with("dev-dependencies"),
            format!(
                "has `[dev-dependencies]`{named}, which only tests and examples use; {}",
                no_test(kind)
            ),
        );
    }
    let who = crate_called(kind);
    let run_from_outside = match kind {
        Kind::Domain => "the domain",
        Kind::Application | Kind::Plain | Kind::Frame | Kind::Macros => "it",
    };
    let one_target = no_test(kind);
    for target in &package.targets {
        let kind = |kind: TargetKind| target.kind.contains(&kind);
        if kind(TargetKind::CustomBuild) {
            found(
                line_of("build"),
                format!(
                    "has the build script {}, which runs code Verus never sees; delete it",
                    target.src_path
                ),
            );
            continue;
        }
        let other = [
            (TargetKind::Test, "test"),
            (TargetKind::Bench, "bench"),
            (TargetKind::Example, "example"),
            (TargetKind::Bin, "bin"),
        ]
        .into_iter()
        .find(|(of, _)| kind(of.clone()));
        let Some((of, written)) = other else {
            continue;
        };
        let instead = if of == TargetKind::Bin {
            format!(
                "{who} has the library as its only target: delete it, and run {run_from_outside} \
                 from a crate outside it"
            )
        } else {
            format!("{who} has the library as its only target; {one_target}")
        };
        let source = target.src_path.as_std_path();
        found(
            line_with(&format!("[[{written}]]")),
            format!(
                "has the {written} target `{}` ({}), which no proof covers; {instead}",
                target.name,
                source.strip_prefix(dir).unwrap_or(source).display()
            ),
        );
    }
    for feature in package.features.keys() {
        found(
            line_of(feature),
            format!(
                "has the feature `{feature}`, so one build can differ from the one proved; \
                 delete it, and state the variation as a value"
            ),
        );
    }
    if let Err(why) = lints(&text) {
        found(line_of("[lints"), why);
    }
    // The tool reads nothing of a crate's own `[package.metadata.trustbelt]`: a key there, such
    // as the `diagrams` the tool once read, would promise a setting that does not exist; the
    // document generated from the blocks is always `DOMAIN.md` and `DOMAIN/`, and no setting
    // names it.
    if let Some(keys) = package.metadata["trustbelt"].as_object() {
        // `layer` says which kind a proved crate is, and the rule `declared` holds it.
        for key in keys.keys().filter(|key| *key != crate::workspace::LAYER.0) {
            found(
                line_of("[package.metadata.trustbelt]"),
                format!(
                    "`[package.metadata.trustbelt]` has the key `{key}`, which the tool does not \
                     read: no setting names the document generated from the blocks, which is \
                     always `DOMAIN.md` and `DOMAIN/` in the crate's directory; delete it"
                ),
            );
        }
    }
    findings
}

/// Whether a dependency is pinned to one version: one comparator, `=`.
fn exact(dependency: &cargo_metadata::Dependency) -> bool {
    matches!(dependency.req.comparators.as_slice(),
        [one] if one.op == cargo_metadata::semver::Op::Exact && one.minor.is_some() && one.patch.is_some())
}

/// Whether a manifest writes a table of dependencies for tests, `[dev-dependencies]` (or
/// `dev_dependencies`), at its top or under a `[target]`, even an empty one.
fn dev_dependencies(manifest: &str) -> bool {
    let Ok(document) = manifest.parse::<toml_edit::Document<String>>() else {
        return false;
    };
    let names = ["dev-dependencies", "dev_dependencies"];
    let holds =
        |table: &dyn toml_edit::TableLike| names.iter().any(|name| table.contains_key(name));
    let targets = document
        .get("target")
        .and_then(toml_edit::Item::as_table_like)
        .map(|targets| {
            targets
                .iter()
                .any(|(_, target)| target.as_table_like().is_some_and(holds))
        });
    holds(document.as_table()) || targets.unwrap_or(false)
}

/// Whether a manifest takes its lints from the workspace and loosens none of its own:
/// `[lints] workspace = true`, and nothing else under `[lints]`.
fn lints(manifest: &str) -> Result<(), String> {
    let write = "write `[lints] workspace = true` and nothing else under `[lints]`: the lints are \
                 set once, in the workspace's lint table, where loosening one is seen";
    let document = manifest
        .parse::<toml_edit::Document<String>>()
        .map_err(|error| format!("the manifest does not parse as TOML ({error}); {write}"))?;
    let Some(lints) = document.get("lints") else {
        return Err(format!(
            "does not take its lints from the workspace; {write}"
        ));
    };
    let Some(table) = lints.as_table_like() else {
        return Err(format!("`lints` is not a table; {write}"));
    };
    let keys: Vec<&str> = table.iter().map(|(key, _)| key).collect();
    let workspace = table.get("workspace").and_then(toml_edit::Item::as_bool);
    match (keys.as_slice(), workspace) {
        (["workspace"], Some(true)) => Ok(()),
        _ => {
            let own: Vec<&str> = keys.into_iter().filter(|key| *key != "workspace").collect();
            if own.is_empty() {
                Err(format!("`[lints] workspace` is not `true`; {write}"))
            } else {
                Err(format!(
                    "sets lints of its own under `[lints]` ({}), which can loosen what the \
                     workspace denies; {write}",
                    own.join(", ")
                ))
            }
        }
    }
}

/// Every finding of the rules that hold for a crate of this kind, with paths relative to `root`.
/// The files are those `modules::files` reaches from the crate's roots, every one of them alike; a
/// file under the library's source that no `mod` reaches is a finding of its own, and the source
/// rules read it too, to say what else is wrong in it, but nothing in it counts for the rules that
/// read the crate together.
pub fn check_crate(
    package: &Package,
    kind: Kind,
    domain: &BTreeSet<&str>,
    applications: &BTreeSet<&str>,
    dependencies: &[&Package],
    root: &Path,
) -> anyhow::Result<Vec<Finding>> {
    if kind == Kind::Macros {
        // The frame's macros are plain Rust, held by their manifest: what they write is read
        // where a domain crate calls them.
        let mut found = declared(package, kind);
        found.extend(manifest(package, kind, domain, applications));
        for finding in &mut found {
            if let Ok(relative) = finding.path.strip_prefix(root) {
                finding.path = relative.to_path_buf();
            }
        }
        found.retain(|finding| rule(finding.rule).is_some_and(|rule| rule.applies.contains(&kind)));
        return Ok(found);
    }
    let files = crate::modules::files(package)?;
    let show = |path: &Path| path.strip_prefix(root).unwrap_or(path).to_path_buf();
    let read = |path: &Path| -> anyhow::Result<(PathBuf, String, Scanned)> {
        let text = std::fs::read_to_string(path)?;
        let shown = show(path);
        let mut found = scan(&Source {
            path: &shown,
            text: &text,
            kind,
        });
        found.facts.module = files
            .modules
            .iter()
            .find(|(file, _)| file == path)
            .map(|(_, module)| module.clone());
        Ok((shown, text, found))
    };
    let scanned = files
        .files
        .iter()
        .map(|path| read(path))
        .collect::<anyhow::Result<Vec<_>>>()?;
    let orphans = files
        .orphans
        .iter()
        .map(|path| read(path))
        .collect::<anyhow::Result<Vec<_>>>()?;
    let facts: Vec<(&Path, &Facts)> = scanned
        .iter()
        .map(|(shown, _, found)| (shown.as_path(), &found.facts))
        .collect();
    // The domain crates it depends on, whose values it uses as its own.
    let dependencies_read = if kind == Kind::Domain {
        dependencies
            .iter()
            .map(|dependency| read_dependency(dependency, root))
            .collect::<anyhow::Result<Vec<_>>>()?
    } else {
        Vec::new()
    };
    // An application crate imports for proofs alone from the domain crates it depends on, as a
    // domain crate does from its crates of shared values; it reads nothing else of them.
    let above: Vec<String> = match kind {
        Kind::Application => dependencies
            .iter()
            .map(|dependency| dependency.name.replace('-', "_"))
            .collect(),
        Kind::Domain | Kind::Plain | Kind::Frame | Kind::Macros => Vec::new(),
    };
    let dependencies = dependencies_read;
    let shared = Shared {
        crates: dependencies
            .iter()
            .map(|dependency| dependency.name.replace('-', "_"))
            .chain(above)
            .collect(),
        files: dependencies
            .iter()
            .flat_map(|dependency| dependency.files.iter())
            .map(|(path, facts)| (path.as_path(), facts))
            .collect(),
    };
    let mut all = together(&facts, &shared);
    let texts: Vec<(&Path, &str)> = scanned
        .iter()
        .map(|(shown, text, _)| (shown.as_path(), text.as_str()))
        .collect();
    all.extend(gathered(&texts, kind));
    for (_, _, found) in scanned.iter().chain(&orphans) {
        all.extend(found.findings.iter().cloned());
    }
    // What is wrong with the crate's files themselves (a file no `mod` reaches, a `#[path]`)
    // stands first: nothing in such a file is read, and what the other rules find missing is
    // most often in it.
    let layout: Vec<Finding> = files
        .findings
        .iter()
        .map(|finding| Finding {
            path: show(&finding.path),
            ..finding.clone()
        })
        .collect();
    let mut manifest_findings = declared(package, kind);
    match kind {
        Kind::Frame | Kind::Domain | Kind::Macros => {
            manifest_findings.extend(manifest(package, kind, domain, applications));
            manifest_findings.extend(crossing(package, &dependencies));
        }
        // An application crate stands above the domain crates it depends on, whatever they hold.
        Kind::Application => {
            manifest_findings.extend(manifest(package, kind, domain, applications));
        }
        Kind::Plain => manifest_findings.extend(plain_dependencies(package)),
    }
    for finding in &mut manifest_findings {
        if let Ok(relative) = finding.path.strip_prefix(root) {
            finding.path = relative.to_path_buf();
        }
    }
    all.extend(manifest_findings);
    all.retain(|finding| rule(finding.rule).is_some_and(|rule| rule.applies.contains(&kind)));
    // What `reached` reads is the blocks as they connect: while a block does not expand, a file
    // is not read, a part is not gathered or a name one block uses of another is not what the
    // other declares, what it finds unreached is most often that mistake seen from elsewhere,
    // and it would stand first, at an earlier line. It speaks once those are fixed.
    if all
        .iter()
        .chain(&layout)
        .any(|finding| READ_FIRST.contains(&finding.rule))
    {
        all.retain(|finding| finding.rule != "reached");
    }
    all.sort_by(|a, b| (&a.path, a.line).cmp(&(&b.path, b.line)));
    let mut layout = layout;
    layout.retain(|finding| rule(finding.rule).is_some_and(|rule| rule.applies.contains(&kind)));
    layout.extend(all);
    Ok(layout)
}

/// The rules whose findings stand alone while `reached` waits: each says that a block, a file
/// or a name is not what `reached` would read.
const READ_FIRST: [&str; 5] = ["unparsed", "unverified", "parts", "known", "named"];

/// The blocks that make a bounded context, which a crate of shared values holds none of, and
/// which no domain crate reads of another: what crosses between two contexts is a request of one
/// that an external command of the other answers.
pub const CONTEXT_BLOCKS: [&str; 4] = ["aggregate", "command", "bounded_context", "scenario"];

/// Whether the files of a domain crate make a crate of shared values: they hold blocks, and every
/// one is `value_objects!`, beside the helper formulas and codes of formulas over its values.
pub fn of_shared_values(files: &[(&Path, &Facts)]) -> bool {
    let blocks = || files.iter().flat_map(|(_, facts)| facts.texts.iter());
    blocks().next().is_some() && blocks().all(|text| !CONTEXT_BLOCKS.contains(&text.block.as_str()))
}

/// What a domain crate reads of the crates of shared values it depends on: each crate's name as
/// a path names it (`pair_values`), and the facts of its files, its values and its helper
/// formulas, which the crate uses as its own.
#[derive(Default)]
pub struct Shared<'a> {
    pub crates: BTreeSet<String>,
    pub files: Vec<(&'a Path, &'a Facts)>,
}

/// The domain crates a domain crate depends on, read: each with its name, the name a path gives
/// it, and its files scanned, with paths relative to the root.
struct Dependency {
    name: String,
    files: Vec<(PathBuf, Facts)>,
}

fn read_dependency(package: &Package, root: &Path) -> anyhow::Result<Dependency> {
    let files = crate::modules::files(package)?;
    let mut read = Vec::new();
    for path in &files.files {
        let text = std::fs::read_to_string(path)?;
        let shown = path.strip_prefix(root).unwrap_or(path).to_path_buf();
        let mut found = scan(&Source {
            path: &shown,
            text: &text,
            kind: Kind::Domain,
        });
        found.facts.module = files
            .modules
            .iter()
            .find(|(file, _)| file == path)
            .map(|(_, module)| module.clone());
        read.push((shown, found.facts));
    }
    Ok(Dependency {
        name: package.name.to_string(),
        files: read,
    })
}

/// The findings of `manifest` about the domain crates a domain crate depends on: each is a crate
/// of shared values. A bounded context does not read another's aggregates, commands or context,
/// and a scenario of another crate proves nothing here.
fn crossing(package: &Package, dependencies: &[Dependency]) -> Vec<Finding> {
    let path = package.manifest_path.as_std_path();
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut findings = Vec::new();
    for dependency in dependencies {
        let held: Vec<String> = dependency
            .files
            .iter()
            .flat_map(|(path, facts)| facts.texts.iter().map(move |text| (path, text)))
            .filter(|(_, text)| CONTEXT_BLOCKS.contains(&text.block.as_str()))
            .map(|(path, text)| {
                format!(
                    "{} at {}:{}",
                    block_called(text),
                    path.display(),
                    text.first
                )
            })
            .collect();
        let Some(first) = held.first() else {
            continue;
        };
        let more = match held.len() {
            1 => String::new(),
            n => format!(" and {} more", n - 1),
        };
        findings.push(Finding {
            rule: "manifest",
            path: path.to_path_buf(),
            line: line_of(&text, &dependency.name),
            message: format!(
                "depends on `{}`, a domain crate that holds {first}{more}: a bounded context does \
                 not read another's aggregates, commands, context or scenarios. Two contexts \
                 share values alone: move the values both use (`CustomerId(u64);`, `Money(u64)`) \
                 into a crate of `value_objects!` alone and depend on that; what one context wants \
                 of the other leaves as a request (`outside AskCharge(id, ..)`), which an external \
                 command of the other answers",
                dependency.name
            ),
        });
    }
    findings
}

/// The findings of the rules that read the files of a crate together: the part of `hidden` that
/// reads what `#[cfg(verus_only)]` imports; `literals` and `inside` on the blocks' text, which
/// need the numbers `value_objects!` declares anywhere in the crate; `named`; `reached`; `parts`;
/// and the part of `blocks` that holds each name a block declares to one block.
pub fn together(files: &[(&Path, &Facts)], shared: &Shared) -> Vec<Finding> {
    let mut findings = ghost_imports(files, &shared.crates);
    // The values of the crate, and those of the crates of shared values it depends on, which it
    // uses as its own.
    let valued = || files.iter().chain(&shared.files);
    let numbers: BTreeSet<&str> = valued()
        .flat_map(|(_, facts)| facts.texts.iter())
        .flat_map(|text| text.numbers.iter().map(String::as_str))
        .collect();
    let texts: BTreeSet<&str> = valued()
        .flat_map(|(_, facts)| facts.texts.iter())
        .flat_map(|text| text.texts.iter().map(String::as_str))
        .collect();
    let lists: BTreeSet<&str> = valued()
        .flat_map(|(_, facts)| facts.texts.iter())
        .flat_map(|text| text.lists.iter().map(|(list, _)| list.as_str()))
        .collect();
    let most_of = |list: &str| {
        valued()
            .flat_map(|(_, facts)| facts.texts.iter())
            .flat_map(|text| text.lists.iter())
            .find(|(declared, _)| declared == list)
            .and_then(|(_, most)| *most)
    };
    let values = Values {
        numbers: &numbers,
        texts: &texts,
    };
    for (path, facts) in files {
        let mut found = |rule: &'static str, line: usize, message: String| {
            findings.push(Finding {
                rule,
                path: path.to_path_buf(),
                line,
                message,
            });
        };
        for text in &facts.texts {
            for literal in &text.literals {
                if let Some(why) = refused_literal(literal, &values) {
                    found("literals", literal.line, why);
                }
            }
            for line in &text.positions {
                found("inside", *line, inside_by_position());
            }
        }
        let wrapped = facts
            .texts
            .iter()
            .flat_map(|text| text.wrapped.iter())
            .chain(facts.wrapped.iter());
        for (line, wrapper) in wrapped {
            if numbers.contains(wrapper.as_str()) {
                found("inside", *line, inside_by_wrapper(wrapper));
            } else if texts.contains(wrapper.as_str()) {
                found("inside", *line, inside_a_text(wrapper));
            } else if lists.contains(wrapper.as_str()) {
                found("inside", *line, inside_a_list(wrapper));
            }
        }
        for text in &facts.texts {
            for (line, wrapper, written) in &text.listed {
                if numbers.contains(wrapper.as_str()) || texts.contains(wrapper.as_str()) {
                    found("inside", *line, listed_not_a_list(wrapper));
                }
                if let Some(most) = most_of(wrapper)
                    && *written > most
                {
                    found(
                        "literals",
                        *line,
                        listed_past_its_bound(wrapper, *written, most),
                    );
                }
            }
        }
    }
    findings.extend(named_proofs(files, shared));
    findings.extend(reached(files));
    findings.extend(parts_named(files));
    findings.extend(one_name_one_block(files));
    findings.extend(names_taken(files));
    findings.extend(shared_names_taken(files, shared));
    findings.extend(known(files, shared));
    findings
}

/// The findings of `known`: what is wrong between the blocks of a domain crate, read with the
/// blocks' own parsers over all of them together (`trustbelt_dsl::across`), and each field of a
/// type that neither the crate's `value_objects!` nor a crate of shared values it depends on
/// declares (`trustbelt_dsl::undeclared_types`), and each operation called on a value that does
/// not have it (`trustbelt_dsl::missing_operations`), each at the line of the author's text in the
/// file of the block it stands in.
fn known(files: &[(&Path, &Facts)], shared: &Shared) -> Vec<Finding> {
    let placed: Vec<(&Path, &crate::blocks::Text)> = files
        .iter()
        .flat_map(|(path, facts)| facts.texts.iter().map(move |text| (*path, text)))
        .collect();
    let blocks: Vec<trustbelt_dsl::document::Block> = placed
        .iter()
        .map(|(path, text)| trustbelt_dsl::document::Block {
            macro_name: text.block.clone(),
            tokens: text.tokens.clone(),
            at: format!("{}:{}", path.display(), text.first),
        })
        .collect();
    // The values of the crates of shared values the crate depends on, which it uses as its own.
    let values: Vec<String> = shared
        .files
        .iter()
        .flat_map(|(_, facts)| facts.texts.iter())
        .filter(|text| text.block == "value_objects")
        .flat_map(|text| text.declares.iter())
        .map(|(name, _)| name.strip_prefix("r#").unwrap_or(name).to_string())
        .collect();
    let mut findings: Vec<Finding> = trustbelt_dsl::across(&blocks)
        .into_iter()
        .chain(trustbelt_dsl::undeclared_types(&blocks, &values))
        .chain(trustbelt_dsl::missing_operations(&blocks))
        .map(|crossed| Finding {
            rule: "known",
            path: placed[crossed.block].0.to_path_buf(),
            line: crossed.at.start().line,
            message: crossed.message,
        })
        .collect();
    findings.sort_by(|a, b| (&a.path, a.line, &a.message).cmp(&(&b.path, b.line, &b.message)));
    findings.dedup();
    findings
}

/// Who holds a name, for the rule `taken`: a block, which takes it as the author's own name or as
/// one it makes, or the author by hand.
struct Holder<'a> {
    path: &'a Path,
    line: usize,
    held: Held<'a>,
}

enum Held<'a> {
    /// A block: its macro and what it is called in a message (`` `aggregate!` `Loan` ``), the
    /// name as the block lists it, and whether the block declares it, so that `blocks` holds it
    /// to one block.
    Block {
        block: String,
        taken: &'a crate::blocks::TakenName,
        declared: bool,
    },
    /// A function written by hand, and what it is.
    Hand(&'static str),
}

impl Holder<'_> {
    fn made(&self) -> Option<&crate::blocks::TakenName> {
        match &self.held {
            Held::Block { taken, .. } if !taken.own => Some(taken),
            Held::Block { .. } | Held::Hand(_) => None,
        }
    }

    /// What the holder writes under the name, for a message.
    fn what(&self) -> String {
        match &self.held {
            Held::Block { block, taken, .. } => format!("{}, which {block} writes", taken.what),
            Held::Hand(what) => (*what).to_string(),
        }
    }

    fn at(&self) -> String {
        format!("{}:{}", self.path.display(), self.line)
    }
}

/// The block a text is, as a message names it: `` `aggregate!` `Loan` ``, `` `bounded_context!`
/// part `loans` of `Lender` ``.
fn block_called(text: &crate::blocks::Text) -> String {
    use crate::blocks::Head;
    match &text.head {
        Some(Head::Part { name, of }) => {
            format!("`bounded_context!` part `{}` of `{}`", name.0, of.0)
        }
        Some(Head::Declaring { .. } | Head::Gathered | Head::Unread) | None => {
            match text.declares.first() {
                Some((name, _)) if text.block != "value_objects" => {
                    format!("`{}!` `{name}`", text.block)
                }
                Some(_) | None => format!("`{}!`", text.block),
            }
        }
    }
}

/// The findings of `taken`: a name a block takes (an item it writes at the top of the module, or
/// a function of a number of `value_objects!`) that is also a name of the author's, in a block
/// or written by hand, or that another block takes too. A name of the author's is refused at its
/// own line; a name two blocks make, at the later. Two blocks that declare one name are left to
/// `blocks`, and two functions written by hand of one name to `named` and to rustc.
fn names_taken(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    let mut holders: BTreeMap<(Option<&str>, &str), Vec<Holder>> = BTreeMap::new();
    for (path, facts) in files {
        for text in facts.texts.iter().filter(|text| !text.unshaped) {
            let block = block_called(text);
            for taken in &text.taken {
                let key = (taken.within.as_deref(), taken.name.as_str());
                let here = holders.entry(key).or_default();
                // The pieces of one context in parts take the enum of its invariants each.
                let again = here.iter().any(|holder| {
                    matches!(&holder.held, Held::Block { taken: other, .. }
                        if !other.own && !taken.own && other.what == taken.what)
                });
                if again {
                    continue;
                }
                let declared = taken.own
                    && taken.within.is_none()
                    && text.declares.iter().any(|(name, line)| {
                        name.strip_prefix("r#").unwrap_or(name) == taken.name && *line == taken.line
                    });
                here.push(Holder {
                    path,
                    line: taken.line,
                    held: Held::Block {
                        block: block.clone(),
                        taken,
                        declared,
                    },
                });
            }
        }
        for (name, line, what) in &facts.hand_named {
            holders
                .entry((None, name.as_str()))
                .or_default()
                .push(Holder {
                    path,
                    line: *line,
                    held: Held::Hand(what),
                });
        }
    }
    let mut findings = Vec::new();
    for ((within, name), held) in &holders {
        let place = match within {
            Some(number) => format!("among the functions of `{number}`"),
            None => "at the top of the module".to_string(),
        };
        let first_made = held.iter().position(|holder| holder.made().is_some());
        let first_authors = held.iter().position(|holder| holder.made().is_none());
        for (at, holder) in held.iter().enumerate() {
            let message = match (holder.made(), first_made) {
                // A name two blocks make: refused at the later.
                (Some(taken), Some(first)) if first != at => {
                    let other = &held[first];
                    let renamed = [
                        other.made().and_then(|t| t.from.clone()),
                        taken.from.clone(),
                    ]
                    .into_iter()
                    .flatten()
                    .collect::<Vec<_>>();
                    let rename = if renamed.is_empty() {
                        "the two cannot both stand in one crate".to_string()
                    } else {
                        format!("rename {}", renamed.join(", or "))
                    };
                    Some(format!(
                        "`{name}` is taken here for {}, and at {} for {}: both are written {place} \
                         under this name, and rustc would report it defined twice, at the block, \
                         with no word on why; {rename}. For example, {}",
                        holder.what(),
                        other.at(),
                        other.what(),
                        taken.example
                    ))
                }
                (Some(_), Some(_) | None) => None,
                // A name of the author's that a block makes: refused at the author's line.
                (None, Some(first)) => {
                    let other = &held[first];
                    let Some(taken) = other.made() else {
                        continue;
                    };
                    let rename = match &taken.from {
                        Some(from) => format!("give yours another name, or rename {from}"),
                        None => "give yours another name".to_string(),
                    };
                    Some(format!(
                        "`{name}` is {} here, and {} at {} takes this name: it writes {} under it, \
                         {place}, so rustc would report the name defined twice, at the block, with \
                         no word on why; {rename}. For example, {}",
                        holder.what(),
                        match &other.held {
                            Held::Block { block, .. } => block.as_str(),
                            Held::Hand(_) => "a function written by hand",
                        },
                        other.at(),
                        taken.what,
                        taken.example
                    ))
                }
                // Two names of the author's: refused at the later, unless `blocks` or `named`
                // holds them.
                (None, None) => {
                    let first = first_authors.filter(|first| *first != at);
                    first.and_then(|first| {
                        let other = &held[first];
                        let left_to_others = match (&other.held, &holder.held) {
                            (
                                Held::Block { declared: true, .. },
                                Held::Block { declared: true, .. },
                            )
                            | (Held::Hand(_), Held::Hand(_)) => true,
                            (Held::Block { .. }, Held::Block { .. } | Held::Hand(_))
                            | (Held::Hand(_), Held::Block { .. }) => false,
                        };
                        let example = match (&other.held, &holder.held) {
                            (Held::Block { taken, .. }, _) | (_, Held::Block { taken, .. }) => {
                                taken.example
                            }
                            (Held::Hand(_), Held::Hand(_)) => "",
                        };
                        (!left_to_others).then(|| {
                            format!(
                                "`{name}` is {} here, and {} at {}: both are written {place} \
                                 under this name, so rustc would report it defined twice, at the \
                                 block, with no word on why; give one of them another name. For \
                                 example, {example}",
                                holder.what(),
                                other.what(),
                                other.at(),
                            )
                        })
                    })
                }
            };
            if let Some(message) = message {
                findings.push(Finding {
                    rule: "taken",
                    path: holder.path.to_path_buf(),
                    line: holder.line,
                    message,
                });
            }
        }
    }
    findings
}

/// The findings of `taken` across crates: a value of a crate of shared values, imported by its
/// name into a file whose blocks take that name too (a value declared again, or a name a block
/// makes, such as `Request`), or whose functions written by hand have it. rustc would report the
/// name defined twice, at the import, with no word on which block takes it.
fn shared_names_taken(files: &[(&Path, &Facts)], shared: &Shared) -> Vec<Finding> {
    let mut values: BTreeMap<&str, (&Path, usize)> = BTreeMap::new();
    for (path, facts) in &shared.files {
        for text in facts
            .texts
            .iter()
            .filter(|text| text.block == "value_objects")
        {
            for (name, line) in &text.declares {
                values
                    .entry(name.strip_prefix("r#").unwrap_or(name))
                    .or_insert((path, *line));
            }
        }
    }
    let mut findings = Vec::new();
    for (path, facts) in files {
        for import in &facts.imports {
            let Some(name) = import.name.as_deref() else {
                continue;
            };
            if import.renamed || !shared.crates.contains(import.first()) {
                continue;
            }
            let Some((there, at)) = values.get(name) else {
                continue;
            };
            let from = format!(
                "`use {}` brings in `{name}`, a value of `{}` ({}:{at})",
                import.written(),
                import.first(),
                there.display()
            );
            let mut holders: Vec<(usize, String)> = Vec::new();
            for text in facts.texts.iter().filter(|text| !text.unshaped) {
                for taken in text
                    .taken
                    .iter()
                    .filter(|taken| taken.within.is_none() && taken.name == name)
                {
                    let what = if taken.own {
                        format!("{} declares `{name}` too", block_called(text))
                    } else {
                        format!(
                            "{} takes the name: it writes {} under it",
                            block_called(text),
                            taken.what
                        )
                    };
                    holders.push((taken.line, what));
                }
            }
            for (hand, line, what) in &facts.hand_named {
                if hand == name {
                    holders.push((*line, format!("{what} written by hand has the name")));
                }
            }
            for (line, what) in holders {
                findings.push(Finding {
                    rule: "taken",
                    path: path.to_path_buf(),
                    line: import.line,
                    message: format!(
                        "{from}, and at line {line} {what}, so rustc would report the name \
                         defined twice, at the import, with no word on why; use the shared value \
                         and delete yours, or give yours another name, or rename the value in \
                         `{}`",
                        import.first()
                    ),
                });
            }
        }
    }
    findings
}

/// The findings of `blocks` over the crate: a name a block declares (a type of
/// `value_objects!`, an aggregate, a command, a bounded context, a scenario) that a block before
/// it declares too, in this file or in a file read before it, whatever kinds the two blocks are.
/// Rust knows the two by their paths, and the rules, `trustbelt expand` and the document by
/// their names alone. A part is named with its context, and `reached` refuses two parts of one
/// context of one name; a block that does not parse is reported by `unparsed`.
fn one_name_one_block(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    let mut first: BTreeMap<&str, (&Path, usize, &str)> = BTreeMap::new();
    let mut findings = Vec::new();
    for (path, facts) in files {
        for text in facts.texts.iter().filter(|text| !text.unshaped) {
            for (name, line) in &text.declares {
                // `r#Payment` is `Payment` to Rust: one name in two spellings.
                let written = name;
                let name = name.strip_prefix("r#").unwrap_or(name);
                match first.get(name) {
                    Some((there, at, block)) => findings.push(Finding {
                        rule: "blocks",
                        path: path.to_path_buf(),
                        line: *line,
                        message: format!(
                            "`{written}` is declared here by `{}!`, and by `{block}!` at {}:{at}: \
                             Rust tells the two apart by their modules, but the rules, \
                             `trustbelt expand` and the document know a block by its name, so \
                             one would be read for the other and the document would show only \
                             one. Each name is declared by one block of the crate: give this one \
                             a name of its own (`{name}` stays with the block at {}:{at}), or \
                             delete the block that is not meant",
                            text.block,
                            there.display(),
                            there.display(),
                        ),
                    }),
                    None => {
                        first.insert(name, (path, *line, &text.block));
                    }
                }
            }
        }
    }
    findings
}

/// The findings of `parts`: a part `parts` names that no file of the crate holds, or that stands
/// in another module than its path names; a part no declaring block names in `parts`, or of a
/// context the crate does not declare; and two parts of one context with one name. Nothing is
/// said when the head of a `bounded_context!` does not parse, which `unparsed` reports.
fn parts_named(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    use crate::blocks::{Head, Named};
    let heads: Vec<(&Path, Option<&Vec<String>>, &Head)> = files
        .iter()
        .flat_map(|(path, facts)| {
            facts
                .texts
                .iter()
                .filter_map(move |t| Some((*path, facts.module.as_ref(), t.head.as_ref()?)))
        })
        .collect();
    if heads
        .iter()
        .any(|(_, _, head)| matches!(head, Head::Unread))
    {
        return Vec::new();
    }
    /// A part as `parts` names it: the modules of its path, and its name.
    type PartPath = (Vec<String>, Named);
    let declared: Vec<(&Path, &Named, &Vec<PartPath>)> = heads
        .iter()
        .filter_map(|(path, _, head)| match head {
            Head::Declaring { name, parts } => Some((*path, name, parts)),
            Head::Part { .. } | Head::Gathered | Head::Unread => None,
        })
        .collect();
    let parts: Vec<(&Path, Option<&Vec<String>>, &Named, &Named)> = heads
        .iter()
        .filter_map(|(path, module, head)| match head {
            Head::Part { name, of } => Some((*path, *module, name, of)),
            Head::Declaring { .. } | Head::Gathered | Head::Unread => None,
        })
        .collect();
    let mut findings = Vec::new();
    let mut found = |path: &Path, line: usize, message: String| {
        findings.push(Finding {
            rule: "parts",
            path: path.to_path_buf(),
            line,
            message,
        });
    };
    let written = |module: &[String], name: &str| {
        let mut path = vec!["crate".to_string()];
        path.extend(module.iter().cloned());
        path.push(name.to_string());
        path.join("::")
    };
    for (path, (context, _), named) in &declared {
        for (module, (name, line)) in named.iter() {
            let held: Vec<_> = parts
                .iter()
                .filter(|(_, _, part, of)| part.0 == *name && of.0 == *context)
                .collect();
            if held.is_empty() {
                found(
                    path,
                    *line,
                    format!(
                        "`parts` of `{context}` names the part `{name}` (`{}`), and no block of \
                         the crate is `part {name} of {context};`, so the compiler would only \
                         say it cannot find a macro: write the part in the module the path \
                         names, for example:\n    {}\nor take its path out of `parts`",
                        written(module, name),
                        crate::parts::part_example(name, context)
                    ),
                );
                continue;
            }
            let elsewhere: Vec<(&Path, &Vec<String>)> = held
                .iter()
                .filter_map(|(file, there, _, _)| Some((*file, (*there)?)))
                .filter(|(_, there)| there.as_slice() != module.as_slice())
                .collect();
            if elsewhere.len() == held.len()
                && let Some((file, there)) = elsewhere.first()
            {
                found(
                    path,
                    *line,
                    format!(
                        "`parts` of `{context}` names the part `{name}` at `{}`, and `part \
                         {name} of {context};` stands in {}, the module `{}`, so the compiler \
                         would only say it cannot find a macro: a path in `parts` names the \
                         module that holds the part, from the crate's root; write `{}`",
                        written(module, name),
                        file.display(),
                        written(there, "").trim_end_matches("::"),
                        written(there, name)
                    ),
                );
            }
        }
    }
    for (at, (path, module, (name, line), (of, of_line))) in parts.iter().enumerate() {
        let declaring = declared.iter().find(|(_, (context, _), _)| context == of);
        // The path of this part, from the module its file is when that is known.
        let its_path = match module {
            Some(module) => format!("`parts: {},`", written(module, name)),
            None => format!(
                "`parts: crate::loan::context::{name},` for a part in `src/loan/context.rs`"
            ),
        };
        match declaring {
            None => match declared.first() {
                Some((_, (context, _), _)) => found(
                    path,
                    *of_line,
                    format!(
                        "the part `{name}` is of `{of}`, and the crate declares the context \
                         `{context}` and no context `{of}`, so nothing reads this part: write \
                         `part {name} of {context};`, and name it in `parts` of `{context}`"
                    ),
                ),
                None => found(
                    path,
                    *of_line,
                    format!(
                        "the crate has no `bounded_context!` that declares `{of}`, whose part \
                         this is, so nothing reads it: a part is read with the block that \
                         declares its context. Write that block, with this part in its `parts` \
                         ({its_path}), or write `part {name} of <the crate's context>;`"
                    ),
                ),
            },
            Some((_, _, named)) if !named.iter().any(|(_, (n, _))| n == name) => found(
                path,
                *line,
                format!(
                    "`parts` of `{of}` does not name the part `{name}`, so nothing reads it: add \
                     its path to `parts`, {its_path}, or delete the part"
                ),
            ),
            Some(_) => {}
        }
        if let Some((first, _, (_, first_line), _)) = parts[..at]
            .iter()
            .find(|(_, _, (earlier, _), (context, _))| earlier == name && context == of)
        {
            found(
                path,
                *line,
                format!(
                    "two parts of `{of}` are named `{name}` (the other at {}:{first_line}): \
                     `parts` names a part by its name, so give each part a name of its own, \
                     and name each in `parts`",
                    first.display()
                ),
            );
        }
    }
    findings
}

/// The findings of `reached`, in a crate that holds a `bounded_context!`: a state no arrow leads
/// to and `initial` does not build, an arrow out of a terminal state of its process, a command no
/// routed command carries, an internal command no row of `policies` issues, and an aggregate no
/// table or field of the bounded context holds. Nothing is said when a block does not parse, which
/// `unparsed` reports.
fn reached(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    use crate::blocks::named;
    use trustbelt_dsl::Shape;
    let texts: Vec<(&Path, &crate::blocks::Text)> = files
        .iter()
        .flat_map(|(path, facts)| facts.texts.iter().map(move |t| (*path, t)))
        .collect();
    if texts.iter().any(|(_, t)| t.unshaped) {
        return Vec::new();
    }
    let shapes: Vec<(&Path, &Shape)> = texts
        .iter()
        .filter_map(|(path, t)| Some((*path, t.shape.as_ref()?)))
        .collect();
    let mut held: Vec<String> = Vec::new();
    let mut commands: Vec<String> = Vec::new();
    let mut issued: Vec<String> = Vec::new();
    let mut contexts = 0;
    for (_, shape) in &shapes {
        if let Shape::BoundedContext(context) = shape {
            contexts += 1;
            held.extend(context.held.iter().map(ToString::to_string));
            commands.extend(
                context
                    .commands
                    .iter()
                    .map(|(routed, _)| routed.to_string()),
            );
            issued.extend(context.issued.iter().map(ToString::to_string));
        }
    }
    if contexts == 0 {
        return Vec::new();
    }
    // What the `events` of every scenario that ends in `then` names, and whether every scenario
    // was read: one that does not parse names nothing, and `unparsed` reports it.
    let shown: Vec<(String, String, String)> = shapes
        .iter()
        .filter_map(|(_, shape)| match shape {
            Shape::Scenario(scenario) if scenario.ends_in_then => Some(&scenario.events),
            Shape::Scenario(_)
            | Shape::Aggregate(_)
            | Shape::Command(_)
            | Shape::BoundedContext(_) => None,
        })
        .flatten()
        .map(|(aggregate, command, event)| {
            (
                aggregate.to_string(),
                command.to_string(),
                event.to_string(),
            )
        })
        .collect();
    let scenarios_read = texts
        .iter()
        .all(|(_, t)| t.block != "scenario" || t.shape.is_some());
    let internal: Vec<String> = shapes
        .iter()
        .filter_map(|(_, shape)| match shape {
            Shape::BoundedContext(context) => Some(&context.commands),
            Shape::Aggregate(_) | Shape::Command(_) | Shape::Scenario(_) => None,
        })
        .flatten()
        .filter(|(_, internal)| *internal)
        .map(|(routed, _)| routed.to_string())
        .collect();
    let commands_of = |aggregate: &str| -> Vec<&trustbelt_dsl::CommandShape> {
        shapes
            .iter()
            .filter_map(|(_, shape)| match shape {
                Shape::Command(command) if command.aggregate == aggregate => Some(command),
                Shape::Command(_)
                | Shape::Aggregate(_)
                | Shape::BoundedContext(_)
                | Shape::Scenario(_) => None,
            })
            .collect()
    };
    let mut findings = Vec::new();
    for (path, shape) in &shapes {
        let mut found = |line: usize, message: String| {
            findings.push(Finding {
                rule: "reached",
                path: path.to_path_buf(),
                line,
                message,
            });
        };
        match shape {
            Shape::Aggregate(shape) => {
                let (aggregate, line) = named(&shape.name);
                let initial = shape.initial.to_string();
                if !held.contains(&aggregate) {
                    found(
                        line,
                        format!(
                            "no table or field of the bounded context holds `{aggregate}`, so no \
                             command ever changes it: hold it in `bounded_context!` (`{}: \
                             {aggregate} by <key>,`), or delete it",
                            aggregate.to_lowercase()
                        ),
                    );
                }
                // The states reached from `initial` along the arrows of the commands that
                // change the aggregate.
                let mut reached: Vec<String> = vec![initial.clone()];
                loop {
                    let more: Vec<String> = commands_of(&aggregate)
                        .iter()
                        .flat_map(|command| command.arrows.iter())
                        .filter(|(from, to)| {
                            reached.contains(&from.to_string())
                                && !reached.contains(&to.to_string())
                        })
                        .map(|(_, to)| to.to_string())
                        .collect();
                    if more.is_empty() {
                        break;
                    }
                    reached.extend(more);
                }
                for state in &shape.states {
                    let (state, line) = named(state);
                    if reached.contains(&state) {
                        continue;
                    }
                    let led_to = commands_of(&aggregate)
                        .iter()
                        .any(|command| command.arrows.iter().any(|(_, to)| *to == state));
                    let why = if led_to {
                        format!(
                            "the arrows that lead to `{state}` start only at states that \
                             `initial` (`{initial}`) does not lead to along the arrows of the \
                             commands that change `{aggregate}`"
                        )
                    } else {
                        format!(
                            "`initial` builds `{initial}`, and no arrow of a command that \
                             changes `{aggregate}` leads to `{state}`"
                        )
                    };
                    found(
                        line,
                        format!(
                            "nothing reaches the state `{state}` of `{aggregate}`: {why}; write \
                             the event that leads there, or delete the state"
                        ),
                    );
                }
                for command in commands_of(&aggregate) {
                    for (from, _) in &command.arrows {
                        if shape.terminal.contains(from) {
                            let (from, line) = named(from);
                            found(
                                line,
                                format!(
                                    "the arrow of `{}` starts at `{from}`, a terminal state of \
                                     `{aggregate}`: a process in a terminal state takes no \
                                     further event, as no step is left there; delete the arrow, \
                                     or take `{from}` out of `terminal`",
                                    command.name
                                ),
                            );
                        }
                    }
                }
            }
            Shape::Command(shape) => {
                let (command, line) = named(&shape.name);
                if !commands.contains(&command) {
                    found(
                        line,
                        format!(
                            "no routed command of the bounded context carries `{command}`, so \
                             nothing ever decides it: name it in `commands` of `bounded_context!` \
                             (`external {command}(id) on .., sent by .., facts: .., shown by ..;` or \
                             `internal {command}(id) on ..;`), or delete the command"
                        ),
                    );
                }
            }
            Shape::BoundedContext(context) => {
                for (routed, internal) in &context.commands {
                    let (routed, line) = named(routed);
                    if *internal && !issued.contains(&routed) {
                        found(
                            line,
                            format!(
                                "no row of `policies` issues the internal command `{routed}` \
                                 (`now {routed}(..) {{ .. }}` or `attempt {routed}(..) {{ .. }}`), \
                                 and only a reaction issues an internal command, so it never \
                                 happens: issue it after an event, or delete it"
                            ),
                        );
                    }
                }
                for row in context.rows.iter().filter(|row| !row.issues.is_empty()) {
                    let (command, line) = named(&row.command);
                    let event = (
                        row.aggregate.to_string(),
                        command.clone(),
                        row.event.to_string(),
                    );
                    if scenarios_read && !shown.contains(&event) {
                        found(line, unshown_row(row, internal.contains(&command)));
                    }
                }
            }
            Shape::Scenario(_) => {}
        }
    }
    findings
}

/// The finding of `reached` at a row of `policies` that issues something and whose event no
/// scenario that ends in `then` names in its `events`, with the shape of the scenario to write.
fn unshown_row(row: &trustbelt_dsl::PolicyRowShape, internal: bool) -> String {
    let trustbelt_dsl::PolicyRowShape {
        aggregate,
        key: by,
        command,
        event,
        issues,
    } = row;
    let keyed = by.is_some();
    let happened = |key: &str| {
        if keyed {
            format!("{aggregate}({key}): {command}::{event}")
        } else {
            format!("{aggregate}: {command}::{event}")
        }
    };
    let sent: Vec<&str> = issues
        .iter()
        .filter_map(|issue| issue.strip_prefix("outside "))
        .collect();
    let later: Vec<&str> = issues
        .iter()
        .filter_map(|issue| issue.strip_prefix("later "))
        .collect();
    let among = |listed: &[&str]| {
        if listed.is_empty() {
            "[..]".to_string()
        } else {
            format!("[.., {}, ..]", listed.join(", "))
        }
    };
    let when = if internal {
        format!("<an external command whose chain issues {command}>(<key>) {{ .. }}")
    } else if keyed {
        format!("{command}(<key>) {{ .. }}")
    } else {
        format!("{command} {{ .. }}")
    };
    format!(
        "no scenario shows what the row `{command}::{event}` of `{aggregate}` issues ({}): no \
         `scenario!` of the crate that ends in `then` has `{}` in its `events`. No \
         invariant sees what a command sends or puts off, so a request or a command dropped from \
         this row would pass every gate. Write a scenario in which that event happens: Verus then \
         proves everything its chain issues, this row's among it, each request it sends in \
         `outside`, each command it puts off in `later`, and what a command it issues at once \
         gives in `events`. For example:\n    scenario! {{\n        /// <What happens, in a \
         sentence>.\n        <a_name> {{\n            given:   after <the scenario it starts \
         from>,\n            when:    <actor> sends {when},\n            then:    <what \
         changed>,\n            events:  [.., {}, ..],\n            outside: {},\n{}            \
         reply:   ..,\n        }}\n    }}",
        issues
            .iter()
            .map(|issue| format!("`{issue}`"))
            .collect::<Vec<_>>()
            .join(", "),
        happened(".."),
        happened("<key>"),
        among(&sent),
        if later.is_empty() {
            String::new()
        } else {
            format!("            later:   {},\n", among(&later))
        },
    )
}

/// The most bytes a text holds, the frame's `trustbelt_domain::text::BYTES`.
const TEXT_BYTES: usize = 255;

/// Why a literal in a block's text is refused, if it is: it stands in `value_objects!`, as an
/// integer in `steps left`, or, in example data, as the one number inside a number of
/// `value_objects!`.
fn refused_literal(literal: &crate::blocks::Literal, values: &Values<'_>) -> Option<String> {
    use crate::blocks::Region;
    let written = &literal.text;
    let integer = written.starts_with(|c: char| c.is_ascii_digit()) && !written.contains('.');
    let text = literal.text.starts_with("\"");
    let wrapper = literal.wrapped_in.as_deref();
    let of_a_value = wrapper.is_some_and(|wrapper| {
        (integer && values.numbers.contains(wrapper)) || (text && values.texts.contains(wrapper))
    });
    // The bytes of a text's content as written, escapes read; `None` for anything else.
    let bytes = text
        .then(|| verus_syn::parse_str::<verus_syn::LitStr>(written).ok())
        .flatten()
        .map(|content| content.value().len());
    match literal.region {
        Region::Values => None,
        Region::Measure if integer => None,
        Region::Example if of_a_value && bytes.is_some_and(|bytes| bytes > TEXT_BYTES) => {
            Some(format!(
                "the text {written} in example data holds {} bytes, and a text holds at most \
                 {TEXT_BYTES}, the frame's `text::BYTES`: `Text::new` refuses it, so no \
                 application sends it, and Verus would read it cut at {TEXT_BYTES}; write a \
                 content of at most {TEXT_BYTES} bytes, `{}(\"12 Mill Lane\")`",
                bytes.unwrap_or_default(),
                wrapper.unwrap_or("Address"),
            ))
        }
        Region::Example if of_a_value => None,
        Region::Measure => Some(format!(
            "`{written}` in `steps left`, which counts in `nat`: write an integer, or an operation of a \
             value that gives `nat` (`order.attempts.count() + 1`)"
        )),
        Region::Example if text => Some(format!(
            "`{written}` in example data is a bare text; write it as the content of a text of \
             `value_objects!`, `Address({written})`, which declares the text, `Address(Text);`"
        )),
        Region::Example => Some(format!(
            "`{written}` in example data is a bare number or text; write it as the number of a \
             value of `value_objects!`, `OrderId({written})`, or with a constant of one, \
             `Attempts::THREE`"
        )),
        Region::Elsewhere if text => Some(format!(
            "`{written}` is a bare text in a block; a text of a domain has no constant and is \
             never made in a block: it arrives in a command, is stored and copied as it is, and \
             compared for equality, so a decision and `initial` write the text a command or a \
             state holds (`address: command.address`), never its content; only example data \
             writes a text's content, `Address({written})`"
        )),
        Region::Elsewhere => Some(format!(
            "`{written}` is a bare number in a block; every number of a domain \
             has a type and a name in `value_objects!`: declare a constant there (`Attempts(u8) \
             {{ const THREE = 3; }}`) and write `Attempts::THREE` here, or an operation of the \
             value (`attempts.more_than_one()`)"
        )),
    }
}

/// The findings of `named`: a proof `bounded_context!` names after `proved by` is a `proof fn`
/// written by hand in the crate, a scenario it names after `shown by` is a `scenario!` of the
/// crate, and a
/// `proof fn` written by hand is named by a block or used, directly or through other lemmas, by a
/// proof a block names. A `broadcast use` outside any function is used by every block and every
/// proof of its file, as Verus gives it to the whole module.
fn named_proofs(files: &[(&Path, &Facts)], shared: &Shared) -> Vec<Finding> {
    let texts = || {
        files
            .iter()
            .flat_map(|(path, facts)| facts.texts.iter().map(move |t| (*path, t)))
    };
    let proofs: Vec<(&Path, Proof)> = files
        .iter()
        .flat_map(|(path, facts)| {
            facts.proofs.iter().map(move |(line, name, uses)| {
                let mut uses = uses.clone();
                uses.extend(facts.broadcast.iter().cloned());
                (*path, (*line, name.clone(), uses))
            })
        })
        .collect();
    let scenarios: BTreeSet<&str> = texts()
        .filter_map(|(_, text)| text.scenario.as_deref())
        .collect();
    let mut findings = Vec::new();
    for (path, text) in texts() {
        let context = text.context.as_deref().unwrap_or("the bounded context");
        for (line, lemma) in &text.proofs {
            if proofs.iter().any(|(_, (_, name, _))| name == lemma) {
                continue;
            }
            let routed = text
                .proved_commands
                .iter()
                .find(|(named, _)| named == lemma)
                .map_or("the command", |(_, routed)| routed.as_str());
            let message = match &text.scenario {
                Some(scenario) => format!(
                    "`proved by` names `{lemma}`, which is no `proof fn` written by hand in this \
                     crate; write it inside `verus! {{ .. }}` beside the blocks, `proof fn \
                     {lemma}()`, that ensures `carried({scenario}::given(), \
                     Routed::External({scenario}::command())) == Ok({scenario}::ended())`, as \
                     the tool hire's `lemma_a_voucher_of_five_postings_and_a_fee` does"
                ),
                None => format!(
                    "`proved by` names `{lemma}`, which is no `proof fn` written by hand in this \
                     crate; write it inside `verus! {{ .. }}` beside the blocks, `proof fn \
                     {lemma}(context: {context}, id: <the key of {routed}>, command: {routed})`, \
                     that requires `context.sound()` and ensures that carrying the command out \
                     keeps it sound, as the shop's \
                     `lemma_recording_a_payment_keeps_the_invariants` does"
                ),
            };
            findings.push(Finding {
                rule: "named",
                path: path.to_path_buf(),
                line: *line,
                message,
            });
        }
        for (line, lemma) in &text.arguments {
            if proofs.iter().any(|(_, (_, name, _))| name == lemma) {
                continue;
            }
            findings.push(Finding {
                rule: "named",
                path: path.to_path_buf(),
                line: *line,
                message: format!(
                    "`proved by` names `{lemma}`, which is no `proof fn` written by hand in this \
                     crate; write it inside `verus! {{ .. }}` beside the blocks, with the \
                     parameters its place gives: `proof fn {lemma}(before: <the aggregate>, \
                     after: <the aggregate>)` after an arrow of `command!`, a command of \
                     `handles` or a row of `steps left`, or `self` and each parameter of the \
                     operation, a number as the `int` it holds, after an operation of \
                     `value_objects!`; it ensures what Verus needs to see the obligation there, \
                     which the block still asserts (`trustbelt explain <block>`)"
                ),
            });
        }
        for (line, _, scenario) in &text.examples {
            if !scenarios.contains(scenario.as_str()) {
                findings.push(Finding {
                    rule: "named",
                    path: path.to_path_buf(),
                    line: *line,
                    message: format!(
                        "`shown by` names `{scenario}`, which no `scenario!` of this crate \
                         declares; write `scenario! {{ {scenario} {{ given: .., when: <actor> \
                         sends <command>(..) {{ .. }}, then: .., events: [..], outside: [..], \
                         reply: .. }} }}` in which a permitted actor sends the command and its \
                         whole chain is carried out"
                    ),
                });
            }
        }
    }
    // The proofs reached from what the blocks name, through what each proof uses.
    let mut reached: BTreeSet<&str> = texts()
        .flat_map(|(_, text)| text.names.iter().map(String::as_str))
        .collect();
    reached.extend(
        files
            .iter()
            .filter(|(_, facts)| !facts.texts.is_empty())
            .flat_map(|(_, facts)| facts.broadcast.iter().map(String::as_str)),
    );
    loop {
        let before = reached.len();
        for (_, (_, name, uses)) in &proofs {
            if reached.contains(name.as_str()) {
                reached.extend(uses.iter().map(String::as_str));
            }
        }
        if reached.len() == before {
            break;
        }
    }
    for (path, (line, name, _)) in &proofs {
        if !reached.contains(name.as_str()) {
            findings.push(Finding {
                rule: "named",
                path: path.to_path_buf(),
                line: *line,
                message: format!(
                    "no block names `{name}`, and no proof a block names uses it, so it proves \
                     nothing the domain relies on; name it after `proved by` in the row of its \
                     command in `bounded_context!` if it proves that a command keeps the \
                     invariants, or after what it gives an argument for (an arrow of \
                     `command!`, a command of `handles` or a row of `steps left` of \
                     `aggregate!`, an operation of `value_objects!`), use it in a proof that is \
                     named, or delete it"
                ),
            });
        }
    }
    findings.extend(named_helpers(files, shared, &proofs, &reached));
    findings.extend(named_starts(files));
    findings.extend(named_keys(files));
    findings
}

/// The findings of `named` about the key a scenario writes before its command: a command on a
/// table of the bounded context is sent with the key of its aggregate (`RecordPayment(OrderId(7))
/// { .. }`), and a command on an aggregate alone with none (`Adjust { .. }`). One block does not
/// see another, so without this the compiler says only that the context's variant takes another
/// number of arguments, at the whole `scenario!`, and only when Verus builds it.
fn named_keys(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    use trustbelt_dsl::Shape;
    let shapes = || {
        files.iter().flat_map(|(path, facts)| {
            facts
                .texts
                .iter()
                .filter_map(move |t| Some((*path, t.shape.as_ref()?)))
        })
    };
    // Each command of the crate's contexts, and whether it is on an aggregate alone.
    let mut keyed: Vec<(String, bool)> = Vec::new();
    for (_, shape) in shapes() {
        if let Shape::BoundedContext(context) = shape {
            keyed.extend(
                context
                    .commands
                    .iter()
                    .map(|(routed, _)| (routed.to_string(), !context.alone.contains(routed))),
            );
        }
    }
    let mut findings = Vec::new();
    for (path, shape) in shapes() {
        let Shape::Scenario(scenario) = shape else {
            continue;
        };
        let ((routed, line), key) = (crate::blocks::named(&scenario.sent.0), scenario.sent.1);
        let Some((_, on_a_table)) = keyed.iter().find(|(name, _)| *name == routed) else {
            continue;
        };
        let message = match (*on_a_table, key) {
            (true, false) => format!(
                "`{routed}` is sent to the aggregate its key names in a table of the bounded \
                 context, and the scenario writes no key: write the key before the command, \
                 `{routed}(<key>) {{ .. }}`, as in `RecordPayment(OrderId(7)) {{ payment: \
                 Payment::Succeeded }}`"
            ),
            (false, true) => format!(
                "`{routed}` changes an aggregate alone, named by no key, and the scenario writes \
                 a key: write the command alone, `{routed} {{ .. }}`"
            ),
            (true, true) | (false, false) => continue,
        };
        findings.push(Finding {
            rule: "named",
            path: path.to_path_buf(),
            line,
            message,
        });
    }
    findings
}

/// The findings of `named` about where scenarios start: a scenario `given: after` names is a
/// `scenario!` of the crate that ends in `then` and does not start from a context supposed, no
/// chain of `after` comes back to where it started, and a scenario `shown by` names starts from
/// the initial context or after another, not from a context supposed. So every chain of `after`
/// starts from the initial context. A context supposed after a scenario (`rest: after`) names one
/// that ends in `then` and starts from a context reached, whose ending is then proved reached and
/// steady.
fn named_starts(files: &[(&Path, &Facts)]) -> Vec<Finding> {
    use crate::blocks::{Named, named};
    use trustbelt_dsl::{Shape, Start};
    let texts = || {
        files
            .iter()
            .flat_map(|(path, facts)| facts.texts.iter().map(move |t| (*path, t)))
    };
    let declared: BTreeSet<&str> = texts()
        .filter_map(|(_, text)| text.scenario.as_deref())
        .collect();
    // Each scenario read: its file, its line, where it starts and whether it ends in `then`.
    let scenarios: Vec<(&Path, String, usize, &Start, bool)> = texts()
        .filter_map(|(path, text)| match &text.shape {
            Some(Shape::Scenario(scenario)) => {
                let (name, line) = named(&scenario.name);
                Some((path, name, line, &scenario.start, scenario.ends_in_then))
            }
            Some(Shape::Aggregate(_) | Shape::Command(_) | Shape::BoundedContext(_)) | None => None,
        })
        .collect();
    // Each scenario's command, with its line, and whether its ending lists an event.
    let sends: Vec<(String, Named, bool)> = texts()
        .filter_map(|(_, text)| match &text.shape {
            Some(Shape::Scenario(scenario)) => Some((
                scenario.name.to_string(),
                named(&scenario.sent.0),
                !scenario.events.is_empty(),
            )),
            Some(Shape::Aggregate(_) | Shape::Command(_) | Shape::BoundedContext(_)) | None => None,
        })
        .collect();
    let line_of = |word: &proc_macro2::Ident| word.span().start().line;
    let find = |name: &str| scenarios.iter().find(|s| s.1 == name);
    let mut findings = Vec::new();
    let mut in_cycles: BTreeSet<String> = BTreeSet::new();
    for (path, name, _, start, _) in &scenarios {
        let Start::After(earlier) = start else {
            continue;
        };
        let (earlier, line) = named(earlier);
        let mut found = |message: String| {
            findings.push(Finding {
                rule: "named",
                path: path.to_path_buf(),
                line,
                message,
            });
        };
        if !declared.contains(earlier.as_str()) {
            found(format!(
                "`{name}` starts `after {earlier}`, which no `scenario!` of this crate declares; \
                 name the scenario whose ending is the context `{name}` starts from, \
                 `given: after <scenario>,`, or start from the context before anything happened, \
                 `given: initial,`"
            ));
            continue;
        }
        if let Some((_, _, _, Start::Supposed(word), _)) = find(&earlier) {
            let word = line_of(word);
            found(format!(
                "`{name}` starts `after {earlier}`, which starts from a context supposed (`given: \
                 supposing ..`, line {word}), so the context it ends in is supposed too and no \
                 history reaches it; start `{earlier}` from `given: initial,` or `given: after \
                 <scenario>,`, or write out the context `{name}` starts from, `given: supposing \
                 <context> {{ .. }},`"
            ));
            continue;
        }
        if let Some((_, _, _, _, false)) = find(&earlier) {
            found(format!(
                "`{name}` starts `after {earlier}`, which ends in a rejection, `untrue` or \
                 `unauthorized`, not in `then`, so it gives no context to start from; name a \
                 scenario that ends in `then` (`given: after <scenario>,`), or start from \
                 `given: initial,`"
            ));
            continue;
        }
        // The chain of `after` from this scenario, until it starts from somewhere else or comes
        // back.
        let mut chain: Vec<String> = vec![name.clone()];
        let mut at = earlier.clone();
        while let Some((_, _, _, Start::After(next), _)) = find(&at) {
            if chain.contains(&at) {
                break;
            }
            chain.push(at);
            at = next.to_string();
        }
        if at == *name && !in_cycles.contains(name) {
            in_cycles.extend(chain.iter().cloned());
            let mut told: Vec<String> = chain.iter().map(|s| format!("`{s}`")).collect();
            told.push(format!("`{name}`"));
            found(format!(
                "`given: after` comes back to `{name}`: {}; a history starts from the context \
                 before anything happened: start the first scenario of it from `given: initial,`",
                told.join(" after ")
            ));
        }
    }
    // A context supposed after a scenario (`rest: after <scenario>`) holds what that scenario ends
    // in, which is reached: the scenario ends in `then` and starts from a context reached.
    for (path, text) in texts() {
        let Some(Shape::Scenario(scenario)) = &text.shape else {
            continue;
        };
        let Some(earlier) = &scenario.supposed_after else {
            continue;
        };
        let (name, _) = named(&scenario.name);
        let (earlier, line) = named(earlier);
        let message = match find(&earlier) {
            None => format!(
                "`{name}` supposes a context `rest: after {earlier}`, and no `scenario!` of this \
                 crate declares `{earlier}`; name the scenario whose ending the context holds \
                 besides what it names, or write `rest: empty`"
            ),
            Some((_, _, _, Start::Supposed(word), _)) => format!(
                "`{name}` supposes a context `rest: after {earlier}`, which starts from a context \
                 supposed too (line {}), and no history reaches it; name a scenario that starts \
                 from `given: initial,` or `given: after <scenario>,`, or write `rest: empty`",
                line_of(word)
            ),
            Some((_, _, _, _, false)) => format!(
                "`{name}` supposes a context `rest: after {earlier}`, which ends in a rejection, \
                 `untrue` or `unauthorized`, not in `then`, so it gives no context; name a \
                 scenario that ends in `then`, or write `rest: empty`"
            ),
            Some(_) => continue,
        };
        findings.push(Finding {
            rule: "named",
            path: path.to_path_buf(),
            line,
            message,
        });
    }
    for (path, text) in texts() {
        for (line, command, example) in &text.examples {
            let mut found = |message: String| {
                findings.push(Finding {
                    rule: "named",
                    path: path.to_path_buf(),
                    line: *line,
                    message,
                });
            };
            match find(example) {
                Some((_, _, _, Start::Supposed(word), _)) => found(format!(
                    "`shown by` names `{example}`, which starts from a context supposed (`given: \
                     supposing ..`, line {}); an example starts somewhere the context \
                     reaches, so that a command is shown carried out where it can be sent: write \
                     `given: initial,` in `{example}`, or `given: after <scenario>,` naming a \
                     scenario whose ending is the context it needs",
                    line_of(word)
                )),
                Some((_, _, _, _, false)) => found(format!(
                    "`shown by` names `{example}` for `{command}`, and `{example}` ends in a \
                     rejection, `untrue` or `unauthorized`, not in `then`, so it does not show \
                     `{command}` carried out; name a scenario in which a permitted actor sends \
                     `{command}` and its chain is carried out, ending in `then:`, or write one"
                )),
                Some(_) => {
                    let Some((_, (sent, sent_line), listed)) =
                        sends.iter().find(|(name, _, _)| name == example)
                    else {
                        continue;
                    };
                    if sent != command {
                        found(format!(
                            "`shown by` names `{example}` for `{command}`, and `{example}` sends \
                             `{sent}` (`when:`, line {sent_line}), so it does not show `{command}` \
                             carried out; name a scenario whose `when:` sends `{command}`, `shown \
                             by <scenario>`, or name `{example}` in the row of `{sent}`"
                        ));
                    } else if !listed {
                        found(format!(
                            "`shown by` names `{example}` for `{command}`, and `{example}` ends \
                             in `events: []`: `{command}` decides nothing there, so it is not \
                             shown carried out; name a scenario in which `{command}` gives an \
                             event, or write one"
                        ));
                    }
                }
                None => {}
            }
        }
    }
    findings
}

/// The findings of `named` about the helper formulas written by hand: a `spec fn` a block calls,
/// directly or through another helper or through the code of a formula, is a statement, which
/// the document prints, and has a doc comment; any other `spec fn` is used, directly or through
/// other helpers, by a proof that is reached (`reached`: named by a block, or used by one that
/// is) or by the code of a formula, and is a tool of that proof or that code, which the document
/// does not print.
fn named_helpers(
    files: &[(&Path, &Facts)],
    shared: &Shared,
    proofs: &[(&Path, Proof)],
    reached: &BTreeSet<&str>,
) -> Vec<Finding> {
    let mut all = trustbelt_dsl::document::ByHand::default();
    // The helpers of the crates of shared values the crate depends on: a block may call one,
    // which its own crate holds to a doc comment.
    for (_, facts) in &shared.files {
        all.helpers.extend(facts.by_hand.helpers.iter().cloned());
        all.codes.extend(facts.by_hand.codes.iter().cloned());
    }
    // In a crate of shared values, every helper is offered to the contexts that depend on it,
    // and its document prints each: each is a statement.
    let offered = of_shared_values(files);
    let mut placed: Vec<(&Path, usize, String, bool)> = Vec::new();
    for (path, facts) in files {
        for helper in &facts.by_hand.helpers {
            placed.push((
                path,
                crate::by_hand::line_of(helper),
                helper.name.clone(),
                helper.doc.is_some(),
            ));
        }
        all.helpers.extend(facts.by_hand.helpers.iter().cloned());
        all.codes.extend(facts.by_hand.codes.iter().cloned());
    }
    let called: Vec<&str> = files
        .iter()
        .flat_map(|(_, facts)| facts.texts.iter())
        .flat_map(|text| text.calls.iter().map(String::as_str))
        .collect();
    let printed = trustbelt_dsl::document::named_helpers(called, &all);
    // What the reached proofs use, and the formula of each code of a formula, which its code
    // is proved equal to; through the helpers those use.
    let mut used: BTreeSet<String> = proofs
        .iter()
        .filter(|(_, (_, name, _))| reached.contains(name.as_str()))
        .flat_map(|(_, (_, _, uses))| uses.iter().cloned())
        .chain(all.codes.iter().map(|(_, formula, _)| formula.clone()))
        .collect();
    loop {
        let before = used.len();
        for helper in &all.helpers {
            if used.contains(&helper.name) {
                used.extend(helper.calls.iter().cloned());
            }
        }
        if used.len() == before {
            break;
        }
    }
    let mut findings = Vec::new();
    // One name, one formula: the document and this rule know a helper by its name, as they know a
    // block, so a second `spec fn` of a name, in another module, or the code of a formula of it,
    // would be printed for the one a block calls, or the one a block calls for it.
    let mut first: BTreeMap<String, (&Path, usize)> = BTreeMap::new();
    for (path, facts) in files {
        let written = facts
            .by_hand
            .helpers
            .iter()
            .map(|helper| {
                (
                    helper.name.clone(),
                    crate::by_hand::line_of(helper),
                    "spec fn",
                )
            })
            .chain(
                facts
                    .by_hand
                    .codes
                    .iter()
                    .map(|(code, _, at)| (code.clone(), crate::by_hand::line_at(at), "fn")),
            );
        for (name, line, kind) in written {
            match first.get(&name) {
                Some((there, at)) => findings.push(Finding {
                    rule: "named",
                    path: path.to_path_buf(),
                    line,
                    message: format!(
                        "`{kind} {name}` is written here, and a function of the same name at \
                         {}:{at}: Rust tells the two apart by their modules, but the document \
                         and the rules know a helper formula by its name, so the one a block \
                         calls could be shown as the other. Each formula written by hand has a \
                         name of its own in the crate: rename this one, or delete the one that \
                         is not meant",
                        there.display()
                    ),
                }),
                None => {
                    first.insert(name, (path, line));
                }
            }
        }
    }
    // A helper named as what the crate imports from elsewhere: a block that calls the name in a
    // file with that import calls the import, and the document would print the helper for it.
    for (path, facts) in files {
        for helper in &facts.by_hand.helpers {
            let imported = files
                .iter()
                .flat_map(|(_, f)| f.imports.iter())
                .find(|import| {
                    import.name.as_deref() == Some(helper.name.as_str())
                        && !["crate", "self", "super"].contains(&import.first())
                });
            if let Some(import) = imported {
                findings.push(Finding {
                    rule: "named",
                    path: path.to_path_buf(),
                    line: crate::by_hand::line_of(helper),
                    message: format!(
                        "`spec fn {}` has the name of what the crate imports from elsewhere, \
                         `use {}`: where a block calls that name beside the import it calls the \
                         import, and the document would print this formula for it; give the \
                         formula a name of its own",
                        helper.name,
                        import.written()
                    ),
                });
            }
        }
    }
    for (path, line, name, documented) in placed {
        let message = if offered {
            if documented {
                continue;
            }
            trustbelt_dsl::document::undocumented_shared_helper(&name)
        } else if printed.contains(&name) {
            if documented {
                continue;
            }
            trustbelt_dsl::document::undocumented_helper(&name)
        } else if used.contains(&name) {
            continue;
        } else {
            format!(
                "no block calls `spec fn {name}`, directly or through another helper, and no \
                 proof a block names, nor the code of a formula, uses it, so it states nothing \
                 the domain relies on; call it \
                 in the condition of the block whose rule it states (the document then prints \
                 it, with its doc comment), use it in a proof that is named, or delete it"
            )
        };
        findings.push(Finding {
            rule: "named",
            path: path.to_path_buf(),
            line,
            message,
        });
    }
    findings
}

const UNPARSED_ACCEPTED: &str = r#"use trustbelt_macros::value_objects;
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const THREE = 3;
    }
}
"#;

const UNPARSED_REJECTED: &str = r#"use trustbelt_macros::value_objects;
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const THREE = 3;
    }
}

verus! {

pub open spec fn reopened(reopens: Reopens) -> bool {
    reopens == Reopens::THREE
</br>
}

} // verus!
"#;

const UNVERIFIED_ACCEPTED: &str = r#"//! The tickets of a help desk.

use trustbelt_macros::value_objects;
use vstd::prelude::*;

mod ticket;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
    }
}
"#;

const UNVERIFIED_REJECTED: &str = r#"//! The tickets of a help desk.

use trustbelt_macros::value_objects;
use vstd::prelude::*;

#[path = "../../shared/ticket.rs"]
mod ticket;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
    }
}

mod tests {
    use super::*;

    fn two_is_two() {
        assert!(Reopens::TWO == Reopens::TWO);
    }
}
"#;

const BLOCKS_ACCEPTED: &str = r#"//! The tickets of a help desk.

use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn at_most_two(self) -> bool { self <= TWO }
    }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open, with the reopens it has left.
        Open { reopens: Reopens } invariant spec_kept_by_the_desk(reopens) refuses { reopens: Reopens(3) },
        /// Closed for good.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}

verus! {

/// Whether the desk keeps a ticket with these reopens left: the helper `aggregate!` names.
pub open spec fn spec_kept_by_the_desk(reopens: Reopens) -> bool {
    reopens.spec_at_most_two()
}

/// The same, as code: its result is the formula's, and nothing else.
pub fn kept_by_the_desk(reopens: Reopens) -> (kept: bool)
    ensures
        kept == spec_kept_by_the_desk(reopens),
{
    reopens.at_most_two()
}

} // verus!
"#;

const BLOCKS_REJECTED: &str = r#"use trustbelt_macros::value_objects as numbers;
use vstd::prelude::*;

desk_macros::aggregate! {
    Ticket { Open, Closed }
}

trustbelt_macros::value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8);
}

trustbelt_macros::value_objects! {
    /// The same name, declared by a second block.
    Reopens(u8);
}

verus! {

pub struct Ticket;

impl Aggregate for Ticket {}

pub fn reopened(ticket: Ticket) -> Ticket {
    trustbelt_macros::command! { Reopen changes Ticket; }
    crate::note::__part_notes_of_desk!();
    ticket
}

} // verus!

trustbelt_macros::bounded_context! {
    @gathered [crate::note::__part_notes_of_desk] { Desk {} }
}
"#;

const TAKEN_ACCEPTED: &str = r#"//! The tickets of a help desk.

use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn at_most_two(self) -> bool { self <= TWO }
    }

    /// What a ticket was opened for: not `OpenTicket`, which is the struct of the state `Open`
    /// of `Ticket`.
    Opening { reopens: Reopens }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open, with the reopens it has left.
        Open { reopens: Reopens } invariant reopens.at_most_two() refuses { reopens: Reopens(3) },
        /// Closed for good.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}
"#;

const TAKEN_REJECTED: &str = r#"//! The tickets of a help desk.

use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn at_most_two(self) -> bool { self <= TWO }
        /// The formula of `at_most_two` is `spec_at_most_two`, which this operation would be too.
        fn spec_at_most_two(self) -> bool { self <= TWO }
    }

    /// What a ticket was opened for, under the name of the struct of the state `Open` of `Ticket`.
    OpenTicket { reopens: Reopens }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open, with the reopens it has left.
        Open { reopens: Reopens } invariant reopens.at_most_two() refuses { reopens: Reopens(3) },
        /// Closed for good.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}
"#;

const CONDITIONS_ACCEPTED: &str = r#"use vstd::prelude::*;

verus! {

/// A table is seen as the map of its rows: `View` states what `view` is, and its
/// implementation adds no condition.
impl<K: Key, S> View for Table<K, S> {
    type V = Map<K, S>;

    open spec fn view(&self) -> Map<K, S> {
        shown(self.rows@)
    }
}

impl<K: Key, S> Table<K, S> {
    /// A function of the type's own states its conditions.
    pub fn len(&self) -> (count: usize)
        ensures
            count == self.rows@.len(),
    {
        self.rows.len()
    }
}

} // verus!
"#;

const CONDITIONS_REJECTED: &str = r#"use vstd::prelude::*;

verus! {

/// A list is copied whole; the implementation of `Clone` promises what no caller of `Clone`
/// relies on.
impl<T: Copy> Clone for List<T> {
    fn clone(&self) -> (copied: Self)
        ensures
            copied == *self,
    {
        *self
    }
}

} // verus!
"#;

const ESCAPES_ACCEPTED: &str = r#"use crate::ticket::Reopens;
use vstd::prelude::*;

verus! {

/// Whether the desk keeps a ticket with these reopens left.
pub open spec fn spec_kept_by_the_desk(reopens: Reopens) -> bool {
    reopens.spec_at_most_two()
}

/// The same, as code: its result is the formula's, proved.
pub fn kept_by_the_desk(reopens: Reopens) -> (kept: bool)
    ensures
        kept == spec_kept_by_the_desk(reopens),
{
    let kept = reopens.at_most_two();
    #[verifier::custom_err("`kept_by_the_desk` does not give what its formula says")]
    assert(kept == spec_kept_by_the_desk(reopens));
    kept
}

} // verus!
"#;

const ESCAPES_REJECTED: &str = r#"use crate::ticket::Reopens;
use vstd::prelude::*;

verus! {

/// Whether the desk keeps a ticket with these reopens left.
pub open spec fn spec_kept_by_the_desk(reopens: Reopens) -> bool {
    reopens.spec_at_most_two()
}

/// The same, as code, with what Verus did not prove assumed, and a lint loosened.
#[allow(unused_variables)]
pub fn kept_by_the_desk(reopens: Reopens) -> (kept: bool)
    ensures
        kept == spec_kept_by_the_desk(reopens),
{
    let kept = reopens.at_most_two();
    proof {
        assume(kept == spec_kept_by_the_desk(reopens));
    }
    kept
}

} // verus!
"#;

const WILDCARDS_ACCEPTED: &str = r#"#[cfg(verus_only)]
use crate::ticket::Channel;
use vstd::prelude::*;

verus! {

/// Whether the desk answers a ticket raised this way at once.
pub open spec fn spec_answered_at_once(channel: Channel) -> bool {
    match channel {
        Channel::Phone | Channel::Chat => true,
        Channel::Mail => false,
    }
}

} // verus!
"#;

const WILDCARDS_REJECTED: &str = r#"#[cfg(verus_only)]
use crate::ticket::Channel;
use vstd::prelude::*;

verus! {

/// Whether the desk answers a ticket raised this way at once.
pub open spec fn spec_answered_at_once(channel: Channel) -> bool {
    match channel {
        Channel::Phone => true,
        Chat => true,
        _ => false,
    }
}

/// Whether the desk answers at once a ticket that may name its channel.
pub open spec fn spec_named_answered_at_once(channel: Option<Channel>) -> bool {
    match channel {
        Some(Channel::Phone) => true,
        Some(_) => false,
        None => false,
    }
}

} // verus!
"#;

const HIDDEN_ACCEPTED: &str = r#"//! The desk's helper formulas, beside its blocks in `ticket.rs`.

#[cfg(verus_only)]
use crate::ticket::Reopens;
use vstd::prelude::*;

mod ticket;

verus! {

/// Whether the desk keeps a ticket with these reopens left.
pub open spec fn spec_kept_by_the_desk(reopens: Reopens) -> bool {
    reopens.spec_at_most_two()
}

} // verus!
"#;

const HIDDEN_REJECTED: &str = r#"//! The desk's helper formulas and their code, beside its blocks in `ticket.rs`.

#[cfg(verus_only)]
use crate::ticket::Reopens;
use vstd::prelude::*;

mod ticket;

verus! {

/// Whether the desk keeps a ticket with these reopens left.
pub open spec fn spec_kept_by_the_desk(reopens: Reopens) -> bool {
    reopens.spec_at_most_two()
}

/// The same, as code: `Reopens` is imported for Verus alone, and only a debug build checks it.
pub fn kept_by_the_desk(reopens: Reopens) -> (kept: bool)
    ensures
        kept == spec_kept_by_the_desk(reopens),
{
    debug_assert!(reopens.at_most_two());
    reopens.at_most_two()
}

} // verus!
"#;

const LITERALS_ACCEPTED: &str = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn at_most_two(self) -> bool { self <= TWO }
        fn count(self) -> nat { self }
    }
}

aggregate! {
    /// A ticket, reopened at most twice.
    Ticket {
        /// Open: an agent works on it.
        Open { reopens: Reopens } invariant reopens.at_most_two() refuses { reopens: Reopens(3) },
        /// Closed: nothing more is done.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: Closed,
    steps left {
        Open(ticket) => ticket.reopens.count() + 1,
    }
    may become {
        Open => itself | Closed,
    }
}
"#;

const LITERALS_REJECTED: &str = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        fn count(self) -> nat { self }
    }
}

aggregate! {
    /// A ticket, reopened at most twice.
    Ticket {
        /// Open: an agent works on it.
        Open { reopens: Reopens } invariant reopens.count() <= 2 && reopens.count() <= most_reopens() refuses { reopens: Reopens(3) },
        /// Closed: nothing more is done.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens(2) },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}

verus! {

/// The most times a ticket may be reopened, the invariant's bound, as a bare number.
pub open spec fn most_reopens() -> nat {
    2
}

} // verus!
"#;

const INSIDE_ACCEPTED: &str = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn any_left(self) -> bool { self > 0 }
        fn one_fewer(self) -> Reopens { if self > 0 { self - 1 } else { self } }
    }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open: an agent works on it; with two reopens left, it can be reopened again.
        Open { reopens: Reopens } invariant reopens != Reopens::TWO || reopens_again(reopens) refuses { reopens: Reopens(2) },
        /// Closed: nothing more is done.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}

verus! {

/// Whether a ticket reopened once more still has a reopen left: an operation of the value, not
/// its number.
pub open spec fn reopens_again(reopens: Reopens) -> bool {
    reopens.one_fewer().spec_any_left()
}

} // verus!
"#;

const INSIDE_REJECTED: &str = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        const NONE = 0;
    }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open: an agent works on it.
        Open { reopens: Reopens } invariant reopens.0 > Reopens::NONE.0 && reopens_again(reopens) refuses { reopens: Reopens(0) },
        /// Closed: nothing more is done.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens(Reopens::TWO.0) },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}

verus! {

/// Whether a ticket still has a reopen left, read from its number.
pub open spec fn reopens_again(reopens: Reopens) -> bool {
    let Reopens(left) = reopens;
    left > Reopens::NONE.0
}

} // verus!
"#;

const NAMED_ACCEPTED: &str = r#"use trustbelt_macros::{bounded_context, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

// The blocks of `Ticket` and of its commands stand in other files of the crate.
bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_raising_keeps_the_invariants,
            shown by a_ticket_is_raised;
        internal Reply(id) on tickets;
    }

    requests: none,
    waiting: none,

    policies {
        Ticket(id) {
            Raise::Raised => now Reply(id);
            Reply::Replied => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A ticket is raised, and replied to at once.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Replied } },
        events:   [Ticket(TicketId(7)): Raise::Raised, Ticket(TicketId(7)): Reply::Replied],
        outside:  [],
        reply:    Done,
    }
}

verus! {

/// Raising keeps the desk's invariants: what `proved by` names.
proof fn lemma_raising_keeps_the_invariants(desk: Desk, id: TicketId, command: Raise) {
}

} // verus!
"#;

const NAMED_REJECTED: &str = r#"use trustbelt_macros::{bounded_context, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

// The blocks of `Ticket` and of its commands stand in other files of the crate.
bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_raising_keeps_the_invariants,
            shown by a_ticket_is_raised;
        internal Reply(id) on tickets;
    }

    requests: none,
    waiting: none,

    policies {
        Ticket(id) {
            Raise::Raised => now Reply(id);
            Reply::Replied => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A ticket is raised, and replied to at once.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Replied } },
        events:   [Ticket(TicketId(7)): Raise::Raised, Ticket(TicketId(7)): Reply::Replied],
        outside:  [],
        reply:    Done,
    }
}

verus! {

/// Raising keeps the desk's invariants, under a name `proved by` does not name.
proof fn lemma_raising_keeps_the_invariant(desk: Desk, id: TicketId, command: Raise) {
}

} // verus!
"#;

const KNOWN_ACCEPTED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Not raised yet.
        Draft,
        /// Raised, and waiting for an agent.
        Open,
    }
    handles: Raise,
    initial: Draft,
    terminal: none,
    may become {
        Draft => Open,
        Open => itself,
    }
}

command! {
    /// The customer raises a ticket.
    Raise creates Ticket;

    events {
        /// The ticket is raised.
        Raised: Draft => Open,
    }
    errors: none,

    decide {
        Draft => Raised,
    }

    examples {
        Raised: given Draft, when Raise;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none, shown by a_ticket_is_raised;
    }

    requests: none,
    waiting {
        Ticket(id) {
            Open => nothing;
        }
    }

    policies {
        Ticket(id) {
            Raise::Raised => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A customer raises a ticket at a desk where nothing happened yet.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Open } },
        events:   [Ticket(TicketId(7)): Raise::Raised],
        outside:  [],
        reply:    Done,
    }
}
"#;

const KNOWN_REJECTED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Not raised yet.
        Draft,
        /// Raised, and waiting for an agent.
        Open,
    }
    handles: Raise,
    initial: Draft,
    terminal: none,
    may become {
        Draft => Open,
        Open => itself,
    }
}

command! {
    /// The customer raises a ticket.
    Raise creates Ticket;

    events {
        /// The ticket is raised.
        Raised: Draft => Open,
    }
    errors: none,

    decide {
        Draft => Raised,
    }

    examples {
        Raised: given Draft, when Raise;
    }
}

bounded_context! {
    /// The help desk: every ticket. A row of `policies` names an event `Raise` does not have.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none, shown by a_ticket_is_raised;
    }

    requests: none,
    waiting {
        Ticket(id) {
            Open => nothing;
        }
    }

    policies {
        Ticket(id) {
            Raise::Opened => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A customer raises a ticket. The ticket is written in a state `Ticket` does not have.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Raised } },
        events:   [Ticket(TicketId(7)): Raise::Raised],
        outside:  [],
        reply:    Done,
    }
}
"#;

const REACHED_ACCEPTED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Not raised yet.
        Draft,
        /// Raised, and waiting for an agent.
        Open,
    }
    handles: Raise,
    initial: Draft,
    terminal: none,
    may become {
        Draft => Open,
        Open => itself,
    }
}

command! {
    /// The customer raises a ticket.
    Raise creates Ticket;

    events {
        /// The ticket is raised.
        Raised: Draft => Open,
    }
    errors: none,

    decide {
        Draft => Raised,
    }

    examples {
        Raised: given Draft, when Raise;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none, shown by a_ticket_is_raised;
    }

    requests: none,
    waiting {
        Ticket(id) {
            Open => nothing;
        }
    }

    policies {
        Ticket(id) {
            Raise::Raised => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A customer raises a ticket at a desk where nothing happened yet.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Open } },
        events:   [Ticket(TicketId(7)): Raise::Raised],
        outside:  [],
        reply:    Done,
    }
}
"#;

const REACHED_REJECTED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Not raised yet.
        Draft,
        /// Raised, and waiting for an agent.
        Open,
        /// Escalated to a manager: nothing leads here.
        Escalated,
    }
    handles: Raise,
    initial: Draft,
    terminal: none,
    may become {
        Draft => Open,
        Open => itself,
        Escalated => itself,
    }
}

command! {
    /// The customer raises a ticket.
    Raise creates Ticket;

    events {
        /// The ticket is raised.
        Raised: Draft => Open,
    }
    errors: none,

    decide {
        Draft => Raised,
    }

    examples {
        Raised: given Draft, when Raise;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none, shown by a_ticket_is_raised;
    }

    requests: none,
    waiting {
        Ticket(id) {
            Open | Escalated => nothing;
        }
    }

    policies {
        Ticket(id) {
            Raise::Raised => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A customer raises a ticket at a desk where nothing happened yet.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Open } },
        events:   [Ticket(TicketId(7)): Raise::Raised],
        outside:  [],
        reply:    Done,
    }
}
"#;

const PARTS_ACCEPTED: &str = r#"use trustbelt_macros::{bounded_context, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

// The help desk's context and a part of it, which a crate writes in a file of its own and this
// case writes here, at the crate's root; the blocks of `Ticket` and of its commands stand in other
// files of the crate.
bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    parts: crate::replies,

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_raising_keeps_the_invariants,
            shown by a_ticket_is_raised;
    }

    requests: none,
    waiting: none,

    policies {
        Ticket(id) {
            Raise::Raised => now Reply(id);
            Reply::Replied => nothing;
        }
    }

    invariants: none,
}

bounded_context! {
    /// What the desk does with a reply: `parts` of `Desk` names it.
    part replies of Desk;

    commands {
        internal Reply(id) on tickets;
    }
}

scenario! {
    /// A ticket is raised, and replied to at once.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Replied } },
        events:   [Ticket(TicketId(7)): Raise::Raised, Ticket(TicketId(7)): Reply::Replied],
        outside:  [],
        reply:    Done,
    }
}

verus! {

/// Raising keeps the desk's invariants: what `proved by` names.
proof fn lemma_raising_keeps_the_invariants(desk: Desk, id: TicketId, command: Raise) {
}

} // verus!
"#;

const PARTS_REJECTED: &str = r#"use trustbelt_macros::{bounded_context, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

// The help desk's context and a part of it, which a crate writes in a file of its own and this
// case writes here, at the crate's root; the blocks of `Ticket` and of its commands stand in other
// files of the crate.
bounded_context! {
    /// The help desk: every ticket. `parts` names `notes`, which is no part.
    Desk {
        tickets: Ticket by TicketId,
    }

    parts: crate::replies, crate::notes,

    actors {
        /// Someone who asks the help desk for help.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_raising_keeps_the_invariants,
            shown by a_ticket_is_raised;
    }

    requests: none,
    waiting: none,

    policies {
        Ticket(id) {
            Raise::Raised => now Reply(id);
            Reply::Replied => nothing;
        }
    }

    invariants: none,
}

bounded_context! {
    /// What the desk does with a reply: `parts` of `Desk` names it.
    part replies of Desk;

    commands {
        internal Reply(id) on tickets;
    }
}

bounded_context! {
    /// `parts` of `Desk` does not name it.
    part answers of Desk;
}

scenario! {
    /// A ticket is raised, and replied to at once.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Replied } },
        events:   [Ticket(TicketId(7)): Raise::Raised, Ticket(TicketId(7)): Reply::Replied],
        outside:  [],
        reply:    Done,
    }
}

verus! {

/// Raising keeps the desk's invariants: what `proved by` names.
proof fn lemma_raising_keeps_the_invariants(desk: Desk, id: TicketId, command: Raise) {
}

} // verus!
"#;

const UNSTATED_ACCEPTED: &str = r#"::vstd::prelude::verus! {
    /// What `Pack` can do: each of its events is an event of `Order`, with what it carries.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackEvent { Packed { parcels: Parcels }, Held }

    /// The kinds of event of `Pack`: each event without what it carries.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackKind { Packed, Held }

    /// The arrows of `Pack`: one for each state an event starts from.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackArrow { PackedFromPaid, PackedFromHeld, Held }

    /// Why `Pack` is rejected, with what each reason carries.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackError { AlreadyPacked, Short { missing: Parcels } }

    /// The kinds of error of `Pack`: each error without what it carries.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackErrorKind { AlreadyPacked, Short }

    impl ::trustbelt_domain::decider::Decider for Pack {
        type Aggregate = Order;

        type Error = PackError;

        type ErrorKind = PackErrorKind;

        open spec fn error_kind(error: PackError) -> PackErrorKind {
            match error {
                PackError::AlreadyPacked => PackErrorKind::AlreadyPacked,
                PackError::Short { .. } => PackErrorKind::Short,
            }
        }

        type Event = PackEvent;

        type Kind = PackKind;

        open spec fn kind(event: PackEvent) -> PackKind {
            match event {
                PackEvent::Packed { parcels: _ } => PackKind::Packed,
                PackEvent::Held => PackKind::Held,
            }
        }

        type Arrow = PackArrow;

        open spec fn arrow_kind(arrow: PackArrow) -> PackKind {
            match arrow {
                PackArrow::PackedFromPaid => PackKind::Packed,
                PackArrow::PackedFromHeld => PackKind::Packed,
                PackArrow::Held => PackKind::Held,
            }
        }

        open spec fn along(arrow: PackArrow, before: &Order, after: &Order) -> bool {
            match arrow {
                PackArrow::PackedFromPaid => (before is Paid) && (after is Packed),
                PackArrow::PackedFromHeld => (before is Held) && (after is Packed),
                PackArrow::Held => (before is Paid) && (after is Held),
            }
        }
    }
}
"#;

const UNSTATED_REJECTED: &str = r#"::vstd::prelude::verus! {
    /// What `Pack` can do: each of its events is an event of `Order`, with what it carries.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackEvent { Packed { parcels: Parcels }, Held }

    /// A kind short of an event: `Held` is missing.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackKind { Packed }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, StructuralEq)]
    pub enum PackArrow { PackedFromPaid, PackedFromHeld }

    impl ::trustbelt_domain::decider::Decider for Pack {
        type Aggregate = Order;

        type Error = u8;

        type Event = PackEvent;

        type Kind = PackKind;

        open spec fn kind(event: PackEvent) -> PackKind {
            match event {
                PackEvent::Packed { parcels: _ } => PackKind::Packed,
                PackEvent::Held => PackKind::Packed,
            }
        }

        type Arrow = PackArrow;

        open spec fn arrow_kind(arrow: PackArrow) -> PackKind {
            match arrow {
                PackArrow::PackedFromPaid => PackKind::Packed,
                PackArrow::PackedFromHeld => PackKind::Packed,
            }
        }

        open spec fn along(arrow: PackArrow, before: &Order, after: &Order) -> bool {
            match arrow {
                PackArrow::PackedFromPaid => (before is Paid) && (after is Packed),
                PackArrow::PackedFromHeld => (before is Paid) && (after is Packed),
            }
        }
    }
}
"#;

const MANIFEST_ACCEPTED: &str = r#"[package]
name = "desk-domain"
version = "0.1.0"
edition = "2024"

[dependencies]
vstd = "=0.0.0-2026-11-01-0251"
trustbelt-domain = "=0.1.0"
trustbelt-macros = "=0.1.0"

[package.metadata.verus]
verify = true

[lints]
workspace = true
"#;

const MANIFEST_REJECTED: &str = r#"[package]
name = "desk-domain"
version = "0.1.0"
edition = "2024"

[dependencies]
vstd = "=0.0.0-2026-11-01-0251"
trustbelt-domain = "=0.1.0"
blocks = { package = "trustbelt-macros", version = "=0.1.0" }
chrono = "0.4"

[dev-dependencies]
proptest = "1"

[features]
fast = []

[package.metadata.verus]
verify = true

[package.metadata.trustbelt]
diagrams = "DIAGRAMS.md"

[lints.rust]
unused_imports = "allow"
"#;

const PATCHES_ACCEPTED: &str = r#"[workspace]
resolver = "3"
members = ["desk/domain", "desk/store"]

[workspace.dependencies]
vstd = "=0.0.0-2026-11-01-0251"
"#;

const PATCHES_REJECTED: &str = r#"[workspace]
resolver = "3"
members = ["desk/domain", "desk/store"]

[workspace.dependencies]
vstd = "=0.0.0-2026-11-01-0251"

[patch.crates-io]
vstd = { path = "../vstd" }
"#;

const PROVENANCE_ACCEPTED: &str = r#"# The proved crates are desk-domain and trustbelt-domain.
version = 4

[[package]]
name = "desk-domain"
version = "0.0.1"
dependencies = [
 "trustbelt-domain",
 "vstd",
]

[[package]]
name = "trustbelt-domain"
version = "0.0.1"
dependencies = [
 "vstd",
]

[[package]]
name = "verus_builtin"
version = "0.0.0-2026-11-01-0251"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "b5cecde3e49b95f670dee0000707b0fe24d3894ffec56d9e6c49f404878b30e9"

[[package]]
name = "vstd"
version = "0.0.0-2026-11-01-0251"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "7cfcc2fc379ffbcda31111f1a7da2a34d00bd984407cfa85d1edcf64da38dbd2"
dependencies = [
 "verus_builtin",
]
"#;

const PROVENANCE_REJECTED: &str = r#"# The proved crates are desk-domain and trustbelt-domain.
version = 4

[[package]]
name = "desk-domain"
version = "0.0.1"
dependencies = [
 "trustbelt-domain",
 "vstd",
]

[[package]]
name = "trustbelt-domain"
version = "0.0.1"
dependencies = [
 "vstd",
]

[[package]]
name = "vstd"
version = "0.0.0-2026-11-01-0251"
"#;

const MACROS_ACCEPTED: &str = r#"// crates/trustbelt-macros/src/lib.rs, where cargo builds it from
//! The macros a TrustBelt domain is written in.

use proc_macro::TokenStream;

#[proc_macro]
pub fn value_objects(input: TokenStream) -> TokenStream {
    trustbelt_dsl::value_objects(input.into()).into()
}

#[proc_macro]
pub fn aggregate(input: TokenStream) -> TokenStream {
    trustbelt_dsl::aggregate(input.into()).into()
}

/// A command: its events, its errors, the decision and an example of each.
#[proc_macro]
pub fn command(input: TokenStream) -> TokenStream {
    trustbelt_dsl::command(input.into()).into()
}

#[proc_macro]
pub fn bounded_context(input: TokenStream) -> TokenStream {
    trustbelt_dsl::bounded_context(input.into()).into()
}

#[proc_macro]
pub fn scenario(input: TokenStream) -> TokenStream {
    trustbelt_dsl::scenario(input.into()).into()
}
"#;

const MACROS_REJECTED: &str = r#"// crates/trustbelt-macros/src/lib.rs of a workspace with crates of its own under the
// macros' names: the tool reads the commands its `trustbelt-dsl` writes, and the compiler
// builds none.
use proc_macro::TokenStream;

#[proc_macro]
pub fn value_objects(input: TokenStream) -> TokenStream {
    trustbelt_dsl::value_objects(input.into()).into()
}

#[proc_macro]
pub fn aggregate(input: TokenStream) -> TokenStream {
    trustbelt_dsl::aggregate(input.into()).into()
}

#[proc_macro]
pub fn command(input: TokenStream) -> TokenStream {
    let _ = input;
    TokenStream::new()
}

#[proc_macro]
pub fn bounded_context(input: TokenStream) -> TokenStream {
    trustbelt_dsl::bounded_context(input.into()).into()
}

#[proc_macro]
pub fn scenario(input: TokenStream) -> TokenStream {
    trustbelt_dsl::scenario(input.into()).into()
}
"#;

const DECLARED_ACCEPTED: &str = r#"[package]
name = "desk-store"
version = "0.0.1"
edition = "2024"

[dependencies]
trustbelt-domain = "0.0.1"
desk-domain = "0.0.1"

[package.metadata.verus]
verify = false
"#;

const DECLARED_REJECTED: &str = r#"[package]
name = "desk-domain"
version = "0.0.1"
edition = "2024"

[dependencies]
vstd = "=0.0.0-2026-11-01-0251"
trustbelt-domain = "0.0.1"

[package.metadata.verus]
verify = true
is-vstd = true
"#;

const PLAIN_ACCEPTED: &str = r#"//! A store of the help desk, kept in a database. Plain Rust, which Verus does not verify.

use desk_application::Calendar;
use desk_domain::{DeskPort, DeskWorking, Ticket, TicketId};
use trustbelt_domain::store::Store;

pub struct DatabaseStore {
    pub connection: Connection,
}

/// The day, read of the database's clock: a port the desk's application crate declares.
impl Calendar for DatabaseStore {
    fn today(&self) -> u64 {
        // SELECT current_date
    }
}

/// The rows of one unit of work, in its transaction.
pub struct Rows {
    pub transaction: Transaction,
}

impl DeskPort for Rows {
    fn ticket(&mut self, key: TicketId) -> Option<Ticket> {
        // SELECT .. FROM tickets WHERE id = $1
    }
    // ...
}

impl Store for DatabaseStore {
    type Working = DeskWorking<Rows>;
    // ...
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_ticket_written_is_read_back() {
        // ...
    }
}
"#;

const PLAIN_REJECTED: &str = r#"//! A store of the help desk, with a decider it should not hold.

use trustbelt_domain::decider::Decider;
use trustbelt_domain::aggregate::Aggregate as Stateful;

pub struct Reopening;

impl Decider for Reopening {
    type Aggregate = Ticket;
    // ...
}

impl trustbelt_domain::application::Said<DeskWorking<Rows>> for Reopening {
    // ...
}
"#;

const APPLICATION_ACCEPTED: &str = r#"//! What a customer of the help desk says. Written by hand inside `verus!`, and proved.

use desk_domain::{DeskPort, DeskWorking, External, Reopen, TicketId};
use trustbelt_domain::application::Said;
#[cfg(verus_only)]
use trustbelt_domain::work::{ExternalOf, RequestOf};
use vstd::prelude::*;

verus! {

/// What a customer says when they reopen a ticket: which one.
pub struct Reopening {
    pub ticket: TicketId,
}

/// The day, as the application reads it of the world: a port, which a plain crate implements.
pub trait Calendar {
    fn today(&self) -> u64;
}

impl<R: DeskPort> Said<DeskWorking<R>> for Reopening {
    open spec fn says(&self, routed: ExternalOf<DeskWorking<R>>) -> bool {
        routed == External::Reopen(self.ticket, Reopen {})
    }

    open spec fn completes(&self, routed: ExternalOf<DeskWorking<R>>) -> bool {
        self.says(routed)
    }

    proof fn completion_says(&self, routed: ExternalOf<DeskWorking<R>>) {
    }

    fn said_in(&self, routed: &External) -> (said: bool) {
        *routed == External::Reopen(self.ticket, Reopen {})
    }

    fn unread(&self) -> (routed: External) {
        External::Reopen(self.ticket, Reopen {})
    }

    fn complete(&self, _working: &mut DeskWorking<R>) -> (routed: External) {
        External::Reopen(self.ticket, Reopen {})
    }

    proof fn completions_answer_alike(
        &self,
        first: ExternalOf<DeskWorking<R>>,
        second: ExternalOf<DeskWorking<R>>,
        request: RequestOf<DeskWorking<R>>,
    ) {
    }
}

} // verus!
"#;

const APPLICATION_REJECTED: &str = r#"//! The help desk's application, with a decision of the domain it should not hold.

use desk_domain::Ticket;
use trustbelt_domain::decider::Decider;
use vstd::prelude::*;

verus! {

/// Reopening a ticket, decided here instead of in a `command!` of the domain.
pub struct Reopening;

impl Decider for Reopening {
    type Aggregate = Ticket;
    // ...
}

} // verus!
"#;

#[cfg(test)]
mod tests {
    use super::*;
    use anyhow::{Context, Result};

    /// A whole desk, which the rule `reached` reads clean: the base of the tests that change it.
    const DESK_REACHED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Open: an agent works on it.
        Open,
        /// Closed: nothing more is done.
        Closed,
    }
    handles: Close, Reopen,
    initial: Open,
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => Open | itself,
    }
}

command! {
    /// Close a ticket.
    Close creates Ticket;

    events {
        /// The ticket is closed.
        Closed: Open => Closed,
    }
    errors: none,

    decide {
        Open => Closed,
    }

    examples {
        Closed: given Open, when Close;
    }
}

command! {
    /// Open a closed ticket again.
    Reopen changes Ticket;

    events {
        /// The ticket is opened again.
        Reopened: Closed => Open,
    }
    errors: none,

    decide {
        Closed => Reopened,
        Open => nothing,
    }

    examples {
        Reopened: given Closed, when Reopen;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    parts: crate::reopening,

    actors {
        /// Someone who asked the help desk for help.
        Customer,
    }

    commands {
        external Close(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_closing_keeps_the_invariants,
            shown by a_ticket_is_closed;
    }

    requests {
        /// Tell the agent of the ticket.
        TellAgent(TicketId), answered by nothing;
    }

    waiting {
        Ticket(id) {
            Closed => nothing;
        }
    }

    policies {
        Ticket(id) {
            Close::Closed => now Reopen(id);
            Reopen::Reopened => outside TellAgent(id);
        }
    }

    invariants: none,
}

// A part of the context, which a crate writes in a file of its own and this case writes here, at
// the crate's root: `reached` reads it with the block that declares `Desk`.
bounded_context! {
    /// What the desk does to open a closed ticket again.
    part reopening of Desk;

    commands {
        internal Reopen(id) on tickets;
    }

}

scenario! {
    /// A ticket is closed, and opened again at once.
    a_ticket_is_closed {
        given:    initial,
        when:     Customer sends Close(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Open } },
        events:   [Ticket(TicketId(7)): Close::Closed, Ticket(TicketId(7)): Reopen::Reopened],
        outside:  [TellAgent(TicketId(7))],
        reply:    Done,
    }
}

verus! {

/// Closing keeps the desk's invariants: what `proved by` names.
proof fn lemma_closing_keeps_the_invariants(desk: Desk, id: TicketId, command: Close) {
}

} // verus!
"#;

    /// A whole desk with something unreached for each reason `reached` refuses.
    const DESK_UNREACHED: &str = r#"use trustbelt_macros::{aggregate, bounded_context, command, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64);
}

aggregate! {
    /// A ticket of the help desk.
    Ticket {
        /// Open: an agent works on it.
        Open,
        /// Closed: nothing more is done.
        Closed,
        /// Nothing leads here.
        Disputed,
    }
    handles: Close, Dispute, Escalate,
    initial: Open,
    terminal: Closed,
    steps left {
        Open => 1,
        Disputed => 1,
    }
    may become {
        Open => itself | Closed,
        Disputed => itself,
    }
}

aggregate! {
    /// No table of the bounded context holds it.
    Note {
        /// Written, and never read.
        Written,
    }
    handles: Write,
    initial: Written,
    terminal: none,
    may become {
        Written => itself,
    }
}

command! {
    /// Close a ticket.
    Close creates Ticket;

    events {
        /// The ticket is closed.
        Closed: Open => Closed,
    }
    errors: none,

    decide {
        Open => Closed,
    }

    examples {
        Closed: given Open, when Close;
    }
}

command! {
    /// Its arrow leaves a terminal state of the ticket.
    Dispute changes Ticket;

    events {
        /// The customer disputes the closing; the ticket stays closed.
        Disputed: Closed => Closed,
    }
    errors: none,

    decide {
        Closed => Disputed,
        Open | Disputed => nothing,
    }

    examples {
        Disputed: given Closed, when Dispute;
    }
}

command! {
    /// A note is written.
    Write changes Note;

    events {
        /// The note is written again.
        Rewritten: Written => Written,
    }
    errors: none,

    decide {
        Written => Rewritten,
    }

    examples {
        Rewritten: given Written, when Write;
    }
}

command! {
    /// No routed command carries it.
    Escalate changes Ticket;

    events {
        /// The ticket is escalated, and stays open.
        Escalated: Open => Open,
    }
    errors: none,

    decide {
        Open => Escalated,
        Closed | Disputed => nothing,
    }

    examples {
        Escalated: given Open, when Escalate;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// Someone who asked the help desk for help.
        Customer,
    }

    commands {
        external Close(id) creates tickets, sent by Customer, facts: none,
            proved by lemma_closing_keeps_the_invariants,
            shown by a_ticket_is_closed;
        internal Dispute(id) on tickets;
    }

    requests {
        /// Tell the agent of the ticket.
        TellAgent(TicketId), answered by nothing;
    }

    waiting {
        Ticket(id) {
            Disputed => nothing;
        }
    }

    policies {
        Ticket(id) {
            Close::Closed => outside TellAgent(id);
            Dispute::Disputed => outside TellAgent(id);
            Escalate::Escalated => nothing;
        }
    }

    invariants: none,
}

scenario! {
    /// A ticket is closed.
    a_ticket_is_closed {
        given:    initial,
        when:     Customer sends Close(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Closed } },
        events:   [Ticket(TicketId(7)): Close::Closed],
        outside:  [TellAgent(TicketId(7))],
        reply:    Done,
    }
}

verus! {

/// Closing keeps the desk's invariants: what `proved by` names.
proof fn lemma_closing_keeps_the_invariants(desk: Desk, id: TicketId, command: Close) {
}

} // verus!
"#;

    /// A whole desk, which the rule `named` reads clean: the base of the tests that change it.
    const DESK_NAMED: &str = r#"use trustbelt_macros::{bounded_context, scenario, value_objects};
use vstd::prelude::*;

value_objects! {
    /// The number of a ticket.
    TicketId(u64) {
        /// The first ticket of the desk.
        const FIRST = 1;
    }
}

bounded_context! {
    /// The help desk: every ticket.
    Desk {
        tickets: Ticket by TicketId,
    }

    actors {
        /// The customer who opened the ticket.
        Customer,
    }

    commands {
        external Raise(id) creates tickets, sent by Customer, facts: none, shown by a_ticket_is_raised;
        external Reopen(id) on tickets, sent by Customer, facts: none,
            proved by lemma_reopening_keeps_the_invariants,
            shown by a_closed_ticket_is_reopened;
        internal Assign(id) on tickets;
    }

    requests {
        /// Tell the agent of the ticket.
        TellAgent(TicketId), answered by nothing;
    }

    waiting: none,

    policies {
        Ticket(id) {
            Raise::Raised => nothing;
            Reopen::Reopened => now Assign(id);
            Assign::Assigned => outside TellAgent(id);
        }
    }

    invariants {
        /// Every ticket the desk holds is one it has settled.
        tickets_are_settled: forall |id: TicketId| #![trigger tickets.has(id)] tickets.has(id) ==> settled(tickets.at(id))
            refuses { tickets: { TicketId::FIRST => Ticket::Open } },
    }
}

scenario! {
    /// A ticket is raised at a desk where nothing happened yet, and held closed.
    a_ticket_is_raised {
        given:    initial,
        when:     Customer sends Raise(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Closed } },
        events:   [Ticket(TicketId(7)): Raise::Raised],
        outside:  [],
        reply:    Done,
    }
}

scenario! {
    /// The ticket just raised is reopened, assigned again, and its agent told.
    a_closed_ticket_is_reopened {
        given:    after a_ticket_is_raised,
        when:     Customer sends Reopen(TicketId(7)),
        then:     Desk { tickets: { TicketId(7) => Ticket::Assigned } },
        events:   [Ticket(TicketId(7)): Reopen::Reopened, Ticket(TicketId(7)): Assign::Assigned],
        outside:  [TellAgent(TicketId(7))],
        reply:    Done,
    }
}

verus! {

/// Reopening keeps the desk's invariants: what `proved by` names.
proof fn lemma_reopening_keeps_the_invariants(desk: Desk, id: TicketId, command: Reopen)
    requires
        desk.sound(),
    ensures
        carried(desk, Routed::External(External::Reopen(id, command))) matches Ok(done)
            ==> done.context.sound(),
{
    lemma_reopening_assigns_at_once(desk, id, command);
}

/// A lemma the named proof uses.
proof fn lemma_reopening_assigns_at_once(desk: Desk, id: TicketId, command: Reopen)
    ensures
        assigned_once(desk, id),
{
}

/// Whether the ticket is assigned or closed: what the invariant calls, which `DOMAIN.md` prints.
pub open spec fn settled(ticket: Ticket) -> bool {
    (ticket is Assigned) || closed(ticket)
}

/// Whether the ticket is closed: called by the helper above, and so printed too.
pub open spec fn closed(ticket: Ticket) -> bool {
    ticket is Closed
}

// A helper only a proof uses is a tool of that proof, which the document does not print.
pub open spec fn assigned_once(desk: Desk, id: TicketId) -> bool {
    desk.tickets.contains_key(id)
}

// Verus gives this lemma to every proof and every block of the file, the scenario among them.
broadcast use lemma_a_desk_of_one_ticket_holds_it;

/// A desk written out with one ticket holds that ticket.
pub broadcast proof fn lemma_a_desk_of_one_ticket_holds_it(id: TicketId, ticket: Ticket)
    ensures
        #[trigger] map![id => ticket].contains_key(id),
{
}

} // verus!
"#;

    /// The findings of every source rule and of the rules that read the crate together, in one
    /// file.
    fn findings_in(text: &str) -> Vec<Finding> {
        findings_as(text, Kind::Domain)
    }

    /// The findings of the rules that hold for the frame, in one file: for the rules that hold
    /// for the frame and a domain crate alike, read without the rule `blocks`, which holds what
    /// a domain crate writes by hand.
    fn findings_in_frame(text: &str) -> Vec<Finding> {
        findings_as(text, Kind::Frame)
    }

    /// The findings of the rules that hold for a crate of the kind, in one file.
    fn findings_as(text: &str, kind: Kind) -> Vec<Finding> {
        let path = Path::new("src/lib.rs");
        let scanned = scan(&Source { path, text, kind });
        let mut found = together(&[(path, &scanned.facts)], &Shared::default());
        found.extend(gathered(&[(path, text)], kind));
        found.extend(scanned.findings);
        found.retain(|f| rule(f.rule).is_some_and(|rule| rule.applies.contains(&kind)));
        found.sort_by_key(|f| f.line);
        found
    }

    /// The findings of a rule's case, read as a crate of the first kind the rule holds for.
    fn findings_of(rule: &Rule, case: &str) -> Result<Vec<Finding>> {
        let proved = BTreeSet::from(["desk-domain", "trustbelt-domain"]);
        match rule.reads {
            Reads::RootManifest => return Ok(patches(Path::new("Cargo.toml"), case)),
            Reads::Lockfile => {
                let vstd = "0.0.0-2026-11-01-0251";
                let macros = BTreeSet::new();
                return Ok(provenance(
                    Path::new("Cargo.lock"),
                    case,
                    vstd,
                    &proved,
                    &macros,
                ));
            }
            Reads::Macros => {
                let path = Path::new("crates/trustbelt-macros/src/lib.rs");
                return Ok(crate::macros::shim(path, case, "`trustbelt-macros`", ""));
            }
            Reads::Expansion => {
                let file = verus_syn::parse_file(case)?;
                let mut found = scan_emitted(Path::new("src/lib.rs"), Kind::Domain, &file);
                found.retain(|f| {
                    super::rule(f.rule).is_some_and(|r| r.applies.contains(&Kind::Domain))
                });
                return Ok(found);
            }
            Reads::Source | Reads::Crate | Reads::Manifest => {}
        }
        let kind = rule.applies[0];
        match rule.reads {
            // A case of a rule that reads each file on its own is one file of a crate, read by
            // the rules that read each file on its own: what the crate's other files hold, such
            // as the block that calls a helper of the case, is not there.
            Reads::Source => {
                let mut found = findings_as(case, kind);
                found.retain(|f| super::rule(f.rule).is_some_and(|r| r.reads == Reads::Source));
                Ok(found)
            }
            Reads::Crate => Ok(findings_as(case, kind)),
            Reads::Manifest => {
                // The case is a member of a workspace, whose lints it may take.
                let dir = tempfile::tempdir()?;
                std::fs::write(
                    dir.path().join("Cargo.toml"),
                    "[workspace]\nmembers = [\"desk\"]\n\n[workspace.lints.rust]\n\
                     unsafe_code = \"forbid\"\n",
                )?;
                let member = dir.path().join("desk");
                std::fs::create_dir_all(member.join("src"))?;
                std::fs::write(member.join("Cargo.toml"), case)?;
                std::fs::write(member.join("src/lib.rs"), "")?;
                let metadata = cargo_metadata::MetadataCommand::new()
                    .current_dir(&member)
                    .no_deps()
                    .other_options(vec!["--offline".to_string()])
                    .exec()?;
                let package = metadata.packages.first().context("no package")?;
                // The case is a crate that reaches the frame; its manifest says its kind.
                let kind = crate::workspace::kind(package, true, false).context("no kind")?;
                let mut found = declared(package, kind);
                if rule.name == "manifest" {
                    found.extend(manifest(package, kind, &BTreeSet::new(), &BTreeSet::new()));
                }
                Ok(found)
            }
            Reads::RootManifest | Reads::Lockfile | Reads::Expansion | Reads::Macros => {
                Ok(Vec::new())
            }
        }
    }

    /// The case `explain` prints under `title`, without its indentation.
    fn printed_case(explained: &str, title: &str) -> Option<String> {
        let start = explained.find(&format!("\n{title}:\n\n"))? + title.len() + 4;
        let lines: Vec<&str> = explained[start..]
            .lines()
            .take_while(|line| line.is_empty() || line.starts_with("    "))
            .map(|line| line.strip_prefix("    ").unwrap_or(line))
            .collect();
        let case = lines.join("\n").trim_end().to_string();
        (!case.is_empty()).then(|| format!("{case}\n"))
    }

    /// The help of `verify` and its row in the tool's README say that it runs every rule on the
    /// crates to prove, and name each rule it runs on every other plain crate, so neither says it
    /// runs less than it does; and the README has a row for each rule.
    #[test]
    fn the_help_and_the_readme_of_verify_name_every_rule_it_refuses_on() -> Result<()> {
        let main = include_str!("main.rs");
        let help = main
            .split_once("/// Prove the workspace's proved crates")
            .and_then(|(_, rest)| rest.split_once("    Verify {"))
            .context("no help of `verify` in main.rs")?
            .0;
        let readme = include_str!("../README.md");
        let row = readme
            .lines()
            .find(|line| line.starts_with("| `trustbelt verify"))
            .context("no row of `verify` in the README")?;
        assert!(help.contains("every rule") && row.contains("every rule on the crates to prove"));
        // Its table of the rules has a row of each, and no other.
        let rows: Vec<&str> = readme
            .lines()
            .filter_map(|line| line.strip_prefix("| `")?.split_once("` |"))
            .map(|(name, _)| name)
            .filter(|name| !name.starts_with("trustbelt"))
            .collect();
        assert_eq!(
            rows,
            RULES.map(|rule| rule.name),
            "the README's rows of the rules"
        );
        let on_plain = PROOF_RULES
            .into_iter()
            .filter(|name| rule(name).is_some_and(|r| r.applies.contains(&Kind::Plain)));
        for name in on_plain {
            assert!(
                help.contains(name),
                "the help of `verify` does not name {name}"
            );
            assert!(
                row.contains(&format!("`{name}`")),
                "the README's row of `verify` does not name `{name}`"
            );
        }
        Ok(())
    }

    /// Every rule `trustbelt rules` lists is explained with a case it accepts and a case it
    /// rejects, as `trustbelt explain` prints them: the first has no finding at all, the second a
    /// finding of that rule and of no other. A rule added without both cases fails here.
    #[test]
    fn every_rule_accepts_its_accepted_case_and_rejects_its_rejected_case() -> Result<()> {
        let listing = listing();
        let listed: Vec<&str> = listing
            .lines()
            .take_while(|line| !line.is_empty())
            .filter(|line| !line.starts_with(' '))
            .map(str::trim)
            .collect();
        assert_eq!(listed, RULES.map(|rule| rule.name), "{listing}");
        let mut names = BTreeSet::new();
        for name in listed {
            assert!(names.insert(name), "{name} is listed twice");
            let rule = rule(name).with_context(|| format!("{name} cannot be explained"))?;
            let explained = explained(rule);
            assert!(
                explained.starts_with(&format!("{name}: {}", rule.holds)),
                "{explained}"
            );
            for text in [rule.holds, rule.why] {
                assert!(!text.trim().is_empty(), "{name} lacks a text");
            }
            // What `rules` prints of a rule is a sentence or two; the rest is `fine`.
            assert!(
                rule.holds.len() <= 220 && rule.holds.matches(". ").count() <= 1,
                "{name}: `holds` is more than two short sentences: put the rest in `fine`"
            );
            let accepted = printed_case(&explained, "Accepted")
                .with_context(|| format!("{name} is explained with no accepted case"))?;
            let rejected = printed_case(&explained, "Rejected")
                .with_context(|| format!("{name} is explained with no rejected case"))?;
            assert_eq!(accepted.trim_end(), rule.accepted.trim_end(), "{name}");
            assert_eq!(rejected.trim_end(), rule.rejected.trim_end(), "{name}");
            let found = findings_of(rule, &accepted)?;
            assert!(
                found.is_empty(),
                "{name} has findings on its accepted case: {found:#?}"
            );
            let found = findings_of(rule, &rejected)?;
            assert!(
                found.iter().any(|f| f.rule == name),
                "{name} accepts its rejected case: {found:#?}"
            );
            let others: Vec<_> = found.iter().filter(|f| f.rule != name).collect();
            assert!(
                others.is_empty(),
                "the rejected case of {name} breaks other rules too: {others:#?}"
            );
        }
        for name in PROOF_RULES {
            assert!(rule(name).is_some(), "{name} is not a rule");
        }
        Ok(())
    }

    /// The text of `escapes` names every attribute a domain may write, and every one the rule
    /// refuses with a message of its own, so that it says what the code allows.
    #[test]
    fn the_text_of_escapes_names_what_it_allows() -> Result<()> {
        let fine = rule("escapes").context("no rule `escapes`")?.fine;
        for name in ALLOWED_ATTRIBUTES.iter().chain(ALLOWED_VERIFIER.iter()) {
            assert!(
                fine.contains(&format!(" {name},")) || fine.contains(&format!(" {name} ")),
                "{name}"
            );
        }
        for name in LOOSENING.iter().chain(TEST_ATTRIBUTES.iter()) {
            assert!(fine.contains(&format!("`#[{name}]`")), "{name}");
        }
        assert!(fine.contains("`axiom fn`"));
        Ok(())
    }

    #[test]
    fn a_finding_names_the_rule_the_place_and_what_to_write() {
        let text = r#"use vstd::prelude::*;

verus! {

pub open spec fn open(stage: Stage) -> bool {
    match stage {
        Stage::Open => true,
        _ => false,
    }
}

pub open spec fn answered(stage: Stage) -> bool {
    match stage {
        Stage::Answered => true,
        other => false,
    }
}

pub open spec fn closed(stage: &Stage) -> bool {
    match stage {
        Stage::Closed => true,
        &_ => false,
    }
}

pub open spec fn reopens(stage: Stage) -> u8 {
    match stage {
        Stage::Open => 3,
        Rest => 0,
    }
}

pub open spec fn waits(stage: Stage) -> bool {
    match (stage, ()) {
        (Stage::Open, ()) => true,
        (_, ()) => false,
    }
}

pub open spec fn reopened(stages: (Stage, Stage)) -> bool {
    match stages {
        (Stage::Answered, Stage::Open) => true,
        (Stage::Open, later) => false,
    }
}

} // verus!
"#;
        let found = findings_in_frame(text);
        let shown: Vec<String> = found.iter().map(ToString::to_string).collect();
        assert_eq!(
            shown,
            [
                "wildcards: src/lib.rs:8: `_` matches every case not named above it; name each \
                 case, so that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:15: `other` matches every case not named above it; name \
                 each case, so that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:22: `&_` matches every case not named above it; name \
                 each case, so that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:29: `Rest` matches every case not named above it: a \
                 plain name binds whatever stands there, so a case is written with the path of \
                 its type, `<Type>::Rest`, as a state of the shop's order is `Order::Paid`; name \
                 each case, so that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:35: `()` in a position of a tuple an arm matches catches \
                 every case of that position; name each case, so that a new one fails the build \
                 until someone decides it",
                "wildcards: src/lib.rs:36: `(_, ())` matches every case not named above it; \
                 name each case, so that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:43: `later` in a position of a tuple an arm matches \
                 catches every case of that position; name each case, so that a new one fails \
                 the build until someone decides it",
            ]
        );
    }

    #[test]
    fn every_way_of_writing_an_escape_is_found() {
        let text = r#"
#![verifier::exec_allows_no_decreases_clause]
use vstd::prelude::*;
verus! {
#[verifier(external_body)]
fn a() {}
#[verifier::external]
fn b() {}
#[verifier::external_fn_specification]
fn c() {}
#[verifier::external_type_specification]
struct D(u8);
#[verus_verify(external_body)]
fn e() {}
pub assume_specification[ f ](x: u8) -> u8;
proof fn g() { admit(); vstd::prelude::assume(true); }
#[vstd::prelude::verus_verify(external)]
impl Sound for Desk {}
#[verus::trusted]
fn h() {}
#[vstd::prelude::verifier::external_body]
fn i() {}
#[rustfmt::skip]
fn j() {}
#[inline]
fn k() {}
}
"#;
        let lines: Vec<_> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "escapes")
            .map(|f| f.line)
            .collect();
        assert_eq!(lines, [2, 5, 7, 9, 11, 13, 15, 16, 16, 17, 19, 21, 23, 25]);
    }

    /// `custom_err`, the message Verus prints where the condition it stands on fails, stands on an
    /// assertion, in a proof by hand as in what the blocks write: it changes no condition. On a
    /// clause of `ensures` it is refused, since Verus hides such a clause from the lemmas that call
    /// it. `proof_note`, the other way to word a failure, is refused, so that a failure is worded
    /// one way.
    #[test]
    fn a_message_of_a_failed_condition_is_no_escape() {
        let text = r#"
use vstd::prelude::*;
verus! {
proof fn lemma_paid(a: Attempts)
    ensures
        #![verifier::custom_err("an attempt is left")]
        a.spec_at_least_one() || !a.spec_at_least_one(),
{
    #[verifier::custom_err("an attempt is left")]
    assert(a.spec_at_least_one() || !a.spec_at_least_one());
    #[verifier::proof_note("an attempt is left")]
    assert(a.spec_at_least_one() || !a.spec_at_least_one());
}
}
"#;
        let found: Vec<_> = findings_in(text)
            .into_iter()
            .filter(|f| f.rule == "escapes")
            .collect();
        assert_eq!(
            found.iter().map(|f| f.line).collect::<Vec<_>>(),
            [6, 11],
            "{found:#?}"
        );
        assert!(
            found[0].message.starts_with(
                "`#[verifier::custom_err]` stands on a clause of `ensures`, which Verus then \
                 hides from the lemmas that call this one"
            ) && found[0]
                .message
                .ends_with("`#[verifier::custom_err(\"..\")] assert(..);`"),
            "{}",
            found[0].message
        );
        assert!(
            found[1]
                .message
                .starts_with("`#[verifier::proof_note]` is not one of the attributes")
                && found[1]
                    .message
                    .ends_with("write the message with `#[verifier::custom_err(\"..\")]` instead"),
            "{}",
            found[1].message
        );
    }

    /// The review's bypass: a Verus attribute written with a path, on an implementation whose
    /// proofs are empty; `--no-cheating` lets `external` through.
    #[test]
    fn a_verus_attribute_written_with_a_path_is_an_escape() {
        let text = r#"
use vstd::prelude::*;
verus! {
#[vstd::prelude::verus_verify(external)]
impl Sound for Desk {
    proof fn command_keeps_sound(self, routed: External) {
    }
}
}
"#;
        let found = findings_in_frame(text);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!((found[0].rule, found[0].line), ("escapes", 4));
        assert!(
            found[0]
                .message
                .starts_with("`#[vstd::prelude::verus_verify]` is Verus's own attribute"),
            "{}",
            found[0].message
        );
    }

    /// The review's bypass: `core::cfg!` in a decision, so that Verus proves one branch and the
    /// plain build runs the other; and the same inside another macro, and its kin.
    #[test]
    fn a_condition_of_the_build_written_with_a_path_or_inside_a_macro_is_hidden() {
        let text = r#"
use vstd::prelude::*;
verus! {
impl Decider for Replying {
    fn decide(ticket: &Ticket, command: &Reply) -> (decided: Result<Vec<TicketEvent>, NoError>) {
        if core::cfg!(verus_keep_ghost) { return Ok(vec![]); } else { return Ok(vec![TicketEvent::Answered]); }
    }
}
fn a() -> Vec<u8> { vec![if std::cfg!(unix) { 1 } else { 2 }] }
fn b() { core::cfg_select! { unix => {} _ => {} } }
fn c() -> Option<&'static str> { option_env!("VERUS") }
#[core::prelude::v1::cfg(verus_keep_ghost)]
fn d() {}
}
"#;
        let lines: Vec<_> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "hidden")
            .map(|f| f.line)
            .collect();
        assert_eq!(lines, [6, 9, 10, 11, 12]);
    }

    /// `#[cfg(verus_only)]` stands on a module written inline that holds only imports, formulas
    /// and proofs, which the plain build erases whole: what a `scenario!` writes beside its
    /// lemma. On a module that holds code it would ship one thing and prove another, and is
    /// refused.
    #[test]
    fn a_module_of_formulas_and_proofs_alone_may_stand_where_verus_builds_alone() {
        let text = r#"
use vstd::prelude::*;
verus! {
#[cfg(verus_only)]
pub mod proved {
    use super::*;
    pub open spec fn formula() -> bool { true }
    pub proof fn lemma() ensures formula(), {}
}
#[cfg(verus_only)]
pub mod shipped {
    pub open spec fn formula() -> bool { true }
    pub fn code() -> bool { true }
}
}
"#;
        let lines: Vec<_> = findings_in_frame(text)
            .iter()
            .filter(|f| f.rule == "hidden")
            .map(|f| f.line)
            .collect();
        assert_eq!(lines, [10]);
    }

    /// Each macro that makes the shipped build differ from the proved one, or brings in what no
    /// rule reads, is refused with any path, under another name a `use` gives it and inside
    /// another macro; and the standard library may be neither renamed nor imported with `*`.
    #[test]
    fn a_macro_of_the_build_or_of_inclusion_is_refused_in_every_spelling() {
        let text = r#"
use vstd::prelude::*;
verus! {
fn a(x: u8) { debug_assert!(x > 0); }
fn b(x: u8) { core::debug_assert_eq!(x, 1); }
fn c(x: u8) { ::std::debug_assert_ne!(x, 2); }
fn d() -> u32 { line!() + column!() }
fn e() -> &'static str { std::file!() }
fn f() -> &'static str { module_path!() }
fn g() -> bool { std::arch::is_aarch64_feature_detected!("neon") }
fn h() -> bool { is_x86_feature_detected!("avx2") }
fn i() -> Option<&'static str> { core::option_env!("X") }
fn j() -> &'static str { env!("HOME") }
fn k() -> &'static str { include_str!("../README.md") }
fn l() -> &'static [u8] { core::include_bytes!("blob") }
fn m() { concat_idents!(ad, mit)(); }
fn n() -> Vec<u8> { vec![if true { 1 } else { std::line!() as u8 }] }
#[doc = include_str!("doc.md")]
fn o() {}
}
use core::debug_assert as check;
use std::{file as source, include_str as text, option_env};
use std::macros::concat_idents as glue;
use core::arch::is_aarch64_feature_detected as has;
use std as standard;
use ::core as kernel;
extern crate alloc as heap;
use std::*;
use core::prelude::v1::*;
use std::prelude::{v1::*};
use std::collections::BTreeMap;
"#;
        let found: Vec<(&str, usize)> = findings_in_frame(text)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [
                ("hidden", 4),
                ("hidden", 5),
                ("hidden", 6),
                ("hidden", 7),
                ("hidden", 7),
                ("hidden", 8),
                ("hidden", 9),
                ("hidden", 10),
                ("hidden", 11),
                ("hidden", 12),
                ("hidden", 13),
                ("unverified", 14),
                ("unverified", 15),
                ("unverified", 16),
                ("hidden", 17),
                ("unverified", 18),
                ("hidden", 21),
                ("hidden", 22),
                ("unverified", 22),
                ("unverified", 23),
                ("hidden", 24),
                ("hidden", 25),
                ("hidden", 26),
                ("hidden", 27),
                ("hidden", 28),
                ("hidden", 29),
                ("hidden", 30),
            ]
        );
        // The macros of the standard library a domain may call, and an import of a name.
        let text = "use vstd::prelude::*;\nuse std::collections::BTreeMap;\nverus! {\n\
                    fn a(x: u8) -> Vec<u8> { assert!(x == x); vec![x] }\n}\n";
        assert_eq!(findings_in_frame(text), []);
    }

    /// `#[path]` written inside a macro is found in its tokens, at its line; the same attribute
    /// built from a macro's argument is not, and only the compiler's dep-info shows its file
    /// (`trustbelt check`).
    #[test]
    fn a_path_inside_a_macro_is_found_in_its_tokens() {
        let text = "use vstd::prelude::*;\nverus! {\nmacro_rules! m {\n    () => {\n        \
                    #[path = \"../x.rs\"]\n        pub mod x;\n    };\n}\nm!();\n}\n";
        let found: Vec<(&str, usize)> = findings_in_frame(text)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("unverified", 5)]);
        let built = text
            .replace("#[path = \"../x.rs\"]", "#[$($a)*]")
            .replace("m!();", "m!(path = \"../x.rs\");");
        assert_eq!(findings_in_frame(&built), []);
    }

    /// A `#[cfg(verus_only)]` import binds a name when Verus builds the crate and not in the
    /// plain build, which could find the same name elsewhere: here `last` comes from `proved`
    /// under Verus and from the `*` of `shipped` in the plain build, and each form that allows it
    /// is refused.
    #[test]
    fn a_name_imported_for_verus_alone_cannot_mean_another_thing_in_the_plain_build() {
        let text = r#"
#[cfg(verus_only)]
use crate::proved::last;
use crate::shipped::*;
#[cfg(verus_only)]
use crate::proved::*;
#[cfg(verus_only)]
use crate::proved::first as opening;
#[cfg(verus_only)]
use super::proved::once;
#[cfg(verus_only)]
use vstd::seq::shipped;
#[cfg(verus_only)]
use trustbelt_domain::aggregate::{evolved_all, Aggregate};
use vstd::prelude::*;
verus! {
pub mod proved {
    pub fn last() -> u8 { 1 }
    pub fn once() -> u8 { 1 }
}
pub mod shipped {
    pub fn last() -> u8 { 0 }
}
}
"#;
        let found: Vec<(&str, usize)> = findings_in_frame(text)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [
                ("hidden", 3),
                ("hidden", 4),
                ("hidden", 6),
                ("hidden", 8),
                ("hidden", 10),
                ("hidden", 12)
            ]
        );
        // The lender's form: names from the frame and from the crate, each declared once, in a
        // file whose one `*` is vstd's prelude.
        let text = "#[cfg(verus_only)]\nuse crate::proved::once;\n#[cfg(verus_only)]\n\
                    use trustbelt_domain::aggregate::evolved_all;\nuse vstd::prelude::*;\nverus! {\n\
                    pub mod proved {\n    pub fn once() -> u8 { 1 }\n}\n}\n";
        assert_eq!(findings_in_frame(text), []);
    }

    /// Two `last` functions: `decide` was proved with the one that gives 1 and the
    /// plain build ran the one that gives 0. Refused at the import of a name declared twice, at
    /// the `*` and at the call in code the plain build runs; and where the plain build finds the name in a prelude, declared once and with
    /// no `*` beside it, at the call alone, with what to write.
    #[test]
    fn a_name_imported_for_verus_alone_stands_only_where_the_plain_build_erases_it() {
        let two = r#"
#[cfg(verus_only)]
use crate::proved::last;
use crate::shipped::*;
use vstd::prelude::*;
verus! {
pub mod proved {
    pub fn last() -> u8 { 1 }
}
pub mod shipped {
    pub fn last() -> u8 { 0 }
}
pub fn closes(attempts_left: u8) -> bool {
    attempts_left > last()
}
}
"#;
        let found: Vec<(&str, usize)> = findings_in_frame(two)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("hidden", 3), ("hidden", 4), ("hidden", 14)]);

        let prelude = two
            .replace("use crate::shipped::*;\n", "")
            .replace("pub mod shipped {\n    pub fn last() -> u8 { 0 }\n}\n", "");
        let found = findings_in_frame(&prelude);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!((found[0].rule, found[0].line), ("hidden", 10));
        assert!(
            found[0].message.starts_with(
                "`last` stands here in executable code, which the plain build compiles too, and \
                 this file imports it under `#[cfg(verus_only)]` (line 3)"
            ),
            "{}",
            found[0].message
        );
        assert!(
            found[0]
                .message
                .contains("or name it only where the plain build erases it"),
            "{}",
            found[0].message
        );

        // Where the plain build erases it, the name may stand: in a specification, a proof, an
        // assertion, a proof block, a ghost value and a loop's invariant.
        let erased = r#"
#[cfg(verus_only)]
use crate::proved::last;
use vstd::prelude::*;
verus! {
pub mod proved {
    pub open spec fn last() -> u8 { 1 }
}
pub open spec fn closes_at(attempts_left: u8) -> bool { attempts_left > last() }
proof fn lemma_closes() ensures closes_at(2) { assert(last() == 1); }
pub fn closes(attempts_left: u8) -> (closes: bool)
    ensures closes == (attempts_left > last()),
{
    proof { assert(last() == 1); }
    let ghost at = last();
    let _g = Ghost(last());
    let mut i: u8 = 0;
    while i < attempts_left
        invariant i <= attempts_left, last() == 1,
        decreases attempts_left - i,
    {
        i = i + 1;
    }
    attempts_left > 1
}
}
"#;
        assert_eq!(findings_in_frame(erased), []);

        // A local of that name is no use of the import; the types of an executable signature,
        // `Ghost<..>` among them, and the arguments of a macro are.
        let kept = r#"
#[cfg(verus_only)]
use crate::proved::{Last, last};
use vstd::prelude::*;
verus! {
pub mod proved {
    pub struct Last;
    pub open spec fn last() -> u8 { 1 }
}
pub fn closes(attempts: Option<u8>, g: Ghost<Last>) -> bool {
    match attempts {
        Some(last) => last > 1,
        None => false,
    }
}
pub fn counted() -> Vec<u8> {
    vec![last()]
}
}
"#;
        let found: Vec<(&str, usize)> = findings_in_frame(kept)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("hidden", 10), ("hidden", 17)]);
    }

    /// What a block becomes stands in the file that calls it: a name the file imports under
    /// `#[cfg(verus_only)]` that the author's `decide` writes, which the block writes again as
    /// executable code, is refused at the author's line, as the author's text.
    #[test]
    fn a_name_imported_for_verus_alone_in_what_a_block_becomes_is_the_authors() {
        let decided = "        Open => Closed,\n    }";
        assert_eq!(DESK_REACHED.matches(decided).count(), 1);
        let text = DESK_REACHED
            .replacen(
                "use vstd::prelude::*;\n",
                "use vstd::prelude::*;\n#[cfg(verus_only)]\nuse crate::proved::spare;\n",
                1,
            )
            .replacen(
                decided,
                "        Open => if spare() { Closed } else { Closed },\n    }",
                1,
            );
        let line = text
            .lines()
            .position(|line| line.contains("if spare()"))
            .map_or(0, |index| index + 1);
        let found: Vec<Finding> = findings_in(&text)
            .into_iter()
            .filter(|f| f.rule == "hidden")
            .collect();
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!(found[0].line, line, "{found:#?}");
        assert!(
            found[0]
                .message
                .starts_with("your text in `command!` (line")
                && found[0].message.contains(
                    "as the block passes it on to Verus: `spare` stands here in executable code"
                ),
            "{}",
            found[0].message
        );
    }

    /// A module that reads another with `*` would read, when Verus builds the crate, a name the
    /// other imports under `#[cfg(verus_only)]`, and in the plain build not: in a crate with such
    /// an import, no `*` but `vstd::prelude::*` stands in any file.
    #[test]
    fn a_star_import_is_refused_in_a_crate_with_imports_for_verus_alone() {
        let parent = "#[cfg(verus_only)]\nuse crate::proved::last;\nuse vstd::prelude::*;\n\
                      mod child;\nverus! {\npub mod proved {\n    pub fn last() -> u8 { 1 }\n}\n}\n";
        let child = "use super::*;\nuse vstd::prelude::*;\nverus! {\n\
                     pub fn closes(attempts_left: u8) -> bool { attempts_left > last() }\n}\n";
        let (lib, kid) = (Path::new("src/lib.rs"), Path::new("src/child.rs"));
        let scanned = [
            scan(&Source {
                path: lib,
                text: parent,
                kind: Kind::Frame,
            }),
            scan(&Source {
                path: kid,
                text: child,
                kind: Kind::Frame,
            }),
        ];
        let found: Vec<(PathBuf, usize)> = together(
            &[(lib, &scanned[0].facts), (kid, &scanned[1].facts)],
            &Shared::default(),
        )
        .into_iter()
        .filter(|f| f.rule == "hidden")
        .map(|f| (f.path, f.line))
        .collect();
        assert_eq!(found, [(kid.to_path_buf(), 1)]);
    }

    /// The review's bypasses of `wildcards`: an upper-case binding, a reference pattern, and a
    /// tuple built on the spot, each in the place the review wrote it.
    #[test]
    fn a_catch_all_in_any_spelling_is_a_wildcard() {
        let text = r#"
use vstd::prelude::*;
verus! {
impl Process for Ticket {
    open spec fn rank(&self) -> nat {
        match self.stage {
            Stage::Open => 1,
            Rest => 0,
        }
    }
}
impl Working for DeskWorking {
    fn permits(actor: &Actor, routed: &External) -> (permitted: bool) {
        match routed {
            External::Reply(_, _) => *actor == Actor::Agent,
            &_ => *actor == Actor::Customer,
        }
    }
    fn checks(&self, routed: &External) -> (truthful: bool) {
        match (routed, ()) {
            (External::Reply(_, _), ()) => true,
            (_, ()) => false,
        }
    }
    fn awaiting(&self, routed: &External) -> (waiting: Option<Awaited>) {
        match (routed, self.tickets.get(&0)) {
            (External::Reply(id, _), Some(ticket)) => None,
            (External::Close(_, _), None) => None,
            (External::Reply(_, _), _) => None,
            [..] => None,
        }
    }
}
}
"#;
        let found: Vec<_> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "wildcards")
            .map(|f| f.line)
            .collect();
        assert_eq!(found, [8, 16, 21, 22, 29, 30]);
    }

    /// A catch-all inside the fields of a variant, where another arm names a case of that field,
    /// is found; one where no arm names a case there (a binding read on the right) is not.
    #[test]
    fn a_catch_all_inside_a_variant_where_another_arm_names_a_case_is_a_wildcard() {
        let text = r#"use vstd::prelude::*;

verus! {

pub open spec fn open(stage: Option<Stage>) -> bool {
    match stage {
        Some(Stage::Open) => true,
        Some(_) => false,
        None => false,
    }
}

pub open spec fn rank(ticket: Ticket) -> nat {
    match ticket {
        Ticket::Raised { stage: Stage::Open, .. } => 2,
        Ticket::Raised { stage: other, .. } => 1,
        Ticket::Closed(_) => 0,
    }
}

pub open spec fn reopened(ticket: Ticket) -> bool {
    match ticket {
        Ticket::Closed(Some(Stage::Answered)) => true,
        Ticket::Closed(None) | Ticket::Closed(Some(..)) => false,
        Ticket::Raised { .. } => false,
    }
}

pub open spec fn reopens(stage: Option<Reopens>) -> Reopens {
    match stage {
        Some(reopens) => reopens,
        None => Reopens::ZERO,
    }
}

pub open spec fn closed(ticket: Ticket) -> bool {
    match ticket {
        Ticket::Closed(_) => true,
        Ticket::Raised { stage: _, .. } => false,
    }
}

} // verus!
"#;
        let found = findings_in_frame(text);
        let shown: Vec<String> = found.iter().map(ToString::to_string).collect();
        assert_eq!(
            shown,
            [
                "wildcards: src/lib.rs:8: `_` in a field of `Some` catches every case of that \
                 field, where another arm names `Stage::Open`; name each case, so that a new one \
                 fails the build until someone decides it",
                "wildcards: src/lib.rs:16: `other` in a field of `Ticket::Raised` catches every \
                 case of that field, where another arm names `Stage::Open`; name each case, so \
                 that a new one fails the build until someone decides it",
                "wildcards: src/lib.rs:24: `..` in a field of `Some` catches every case of that \
                 field, where another arm names `Stage::Answered`; name each case, so that a new \
                 one fails the build until someone decides it",
            ]
        );
    }

    /// The review's bypass of `manifest`: lints of the crate's own that loosen the workspace's.
    #[test]
    fn a_domain_crate_takes_its_lints_from_the_workspace_and_nothing_else() {
        assert_eq!(lints("[lints]\nworkspace = true\n"), Ok(()));
        assert_eq!(lints("lints = { workspace = true }\n"), Ok(()));
        for (manifest, wanted) in [
            (
                "[package]\nname = \"d\"\n",
                "does not take its lints from the workspace",
            ),
            (
                "[lints.rust]\nunused_imports = \"allow\"\n",
                "sets lints of its own under `[lints]` (rust)",
            ),
            (
                "[lints]\nworkspace = true\n\n[lints.clippy]\nall = \"allow\"\n",
                "sets lints of its own under `[lints]` (clippy)",
            ),
            (
                "[lints]\nworkspace = false\n",
                "`[lints] workspace` is not `true`",
            ),
            ("lints = 1\n", "`lints` is not a table"),
        ] {
            let why = lints(manifest).err().unwrap_or_default();
            assert!(why.starts_with(wanted), "{manifest}: {why}");
        }
    }

    /// The review's layouts of finding 2, each with `impl Sound` under a condition of the build in
    /// a file the old reader skipped or took for test code: each is now a finding. The two
    /// helpers of the file, which nothing calls, are read by the rule `named` too.
    #[test]
    fn a_file_reached_in_any_layout_is_read_as_the_compiler_reads_it() -> Result<()> {
        use crate::modules::tests::temporary;
        let hidden = "use vstd::prelude::*;\nverus! {\n#[cfg(verus_keep_ghost)]\n\
                      pub open spec fn sound(desk: Desk) -> bool { desk.steady() }\n\
                      #[cfg(not(verus_keep_ghost))]\npub open spec fn sound(desk: Desk) -> bool { true }\n}\n";
        let lib = |declares: &str| format!("use vstd::prelude::*;\nverus! {{\n}}\n{declares}\n");
        /// A layout: what it is, its files, and the findings wanted, `(rule, path, line)`.
        type Layout<'a> = (
            &'a str,
            Vec<(String, &'a str)>,
            &'a [(&'a str, &'a str, usize)],
        );
        let layouts: [Layout; 5] = [
            (
                "#[path] to a file outside the source",
                vec![
                    (
                        "src/lib.rs".into(),
                        "#[path = \"../plain/sound.rs\"]\nmod sound;",
                    ),
                    ("plain/sound.rs".into(), hidden),
                ],
                &[("unverified", "src/lib.rs", 5)],
            ),
            (
                "a file under target/",
                vec![
                    ("src/lib.rs".into(), "mod target;"),
                    ("src/target/mod.rs".into(), "mod sound;"),
                    ("src/target/sound.rs".into(), hidden),
                ],
                &[
                    ("hidden", "src/target/sound.rs", 3),
                    ("named", "src/target/sound.rs", 4),
                    ("hidden", "src/target/sound.rs", 5),
                    ("named", "src/target/sound.rs", 6),
                    // The second `sound`, which one name of two formulas refuses too.
                    ("named", "src/target/sound.rs", 6),
                ],
            ),
            (
                "#[path] to a file that does not end in .rs",
                vec![
                    ("src/lib.rs".into(), "#[path = \"sound.inc\"]\nmod sound;"),
                    ("src/sound.inc".into(), hidden),
                ],
                &[("unverified", "src/lib.rs", 5)],
            ),
            (
                "a module beside a manifest",
                vec![
                    ("src/lib.rs".into(), "mod sound;"),
                    ("src/sound/mod.rs".into(), hidden),
                    ("src/sound/Cargo.toml".into(), ""),
                ],
                &[
                    ("hidden", "src/sound/mod.rs", 3),
                    ("named", "src/sound/mod.rs", 4),
                    ("hidden", "src/sound/mod.rs", 5),
                    ("named", "src/sound/mod.rs", 6),
                    // The second `sound`, which one name of two formulas refuses too.
                    ("named", "src/sound/mod.rs", 6),
                ],
            ),
            (
                "an orphan mod.rs that marks the module as test code",
                vec![
                    ("src/lib.rs".into(), "mod sound;"),
                    ("src/sound.rs".into(), hidden),
                    ("src/mod.rs".into(), "#[cfg(test)]\nmod sound;"),
                ],
                // The orphan, first, and its `#[cfg(test)]`, which a domain crate holds nowhere.
                &[
                    ("unverified", "src/mod.rs", 1),
                    ("hidden", "src/mod.rs", 1),
                    ("hidden", "src/sound.rs", 3),
                    ("named", "src/sound.rs", 4),
                    ("hidden", "src/sound.rs", 5),
                    ("named", "src/sound.rs", 6),
                    // The second `sound`, which one name of two formulas refuses too.
                    ("named", "src/sound.rs", 6),
                ],
            ),
        ];
        for (layout, files, wanted) in layouts {
            let mut files: Vec<(String, String)> = files
                .into_iter()
                .map(|(path, text)| (path, text.to_string()))
                .collect();
            files[0].1 = lib(&files[0].1);
            let borrowed: Vec<(&str, &str)> = files
                .iter()
                .map(|(path, text)| (path.as_str(), text.as_str()))
                .collect();
            let (dir, package) = temporary(&borrowed)?;
            let root = dir.path().canonicalize()?;
            let found: Vec<(&str, String, usize)> = check_crate(
                &package,
                Kind::Domain,
                &BTreeSet::new(),
                &BTreeSet::new(),
                &[],
                &root,
            )?
            .into_iter()
            .filter(|f| f.rule != "manifest")
            .map(|f| (f.rule, f.path.display().to_string(), f.line))
            .collect();
            let wanted: Vec<(&str, String, usize)> = wanted
                .iter()
                .map(|(rule, path, line)| (*rule, path.to_string(), *line))
                .collect();
            assert_eq!(found, wanted, "{layout}");
        }
        Ok(())
    }

    #[test]
    fn loosened_lints_and_wildcards_are_found_in_every_form() {
        let text = r#"
#![allow(dead_code)]
use vstd::prelude::*;
verus! {
#[cfg_attr(verus_only, expect(unused))]
spec fn f(x: Option<u8>) -> u8 {
    match x { Some(y @ _) => y, None | _ => 0 }
}
spec fn g(x: Option<u8>) -> u8 {
    match x { Some(y) => y, ref rest => 0 }
}
}
#[cfg(test)]
mod tests {
    #[warn(missing_docs)]
    fn g() {}
}
"#;
        let found = findings_in_frame(text);
        let pairs: Vec<_> = found.iter().map(|f| (f.rule, f.line)).collect();
        assert_eq!(
            pairs,
            [
                ("escapes", 2),
                ("hidden", 5),
                ("wildcards", 7),
                ("wildcards", 10),
                ("unverified", 13),
                ("hidden", 13),
                ("escapes", 15)
            ],
            "{found:#?}"
        );
    }

    #[test]
    fn none_is_the_one_plain_name_that_is_no_wildcard() {
        let text = r#"
use vstd::prelude::*;
verus! {
spec fn f(x: Option<u8>) -> u8 {
    match x { Some(y) => y, None => 0 }
}
}
"#;
        assert_eq!(findings_in_frame(text), []);
    }

    #[test]
    fn a_condition_of_the_build_is_found_everywhere_but_where_it_is_allowed() {
        let text = r#"
#![cfg(feature = "x")]
#[cfg(verus_only)]
use vstd::prelude::*;
#[cfg(test)]
use std::fmt;
verus! {
#[cfg(verus_only)]
use vstd::seq::*;
pub struct S {
    #[cfg(verus_keep_ghost)]
    pub n: u8,
}
proof fn p() {
    #[cfg(verus_keep_ghost)]
    let x = 1;
    if cfg!(verus_keep_ghost) {}
}
}
#[cfg(test)]
mod tests {
    #[cfg(unix)]
    fn g() {}
}
"#;
        let lines: Vec<_> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "hidden")
            .map(|f| f.line)
            .collect();
        // Lines 4 and 9 import everything under `#[cfg(verus_only)]`, which is allowed only for
        // a name.
        assert_eq!(lines, [2, 4, 5, 9, 11, 15, 17, 20, 22]);
    }

    /// Whether a finding refuses a test and says what to write instead.
    fn teaches(finding: &Finding) -> bool {
        finding.message.contains(
            "a domain crate holds no test: delete it, and state what it would show as a \
             `scenario!`",
        )
    }

    /// `(rule, line)` of each finding that refuses a test, and the findings that do not.
    fn refusals_of_tests(found: &[Finding]) -> (Vec<(&'static str, usize)>, Vec<&Finding>) {
        let refused = found
            .iter()
            .filter(|f| teaches(f))
            .map(|f| (f.rule, f.line))
            .collect();
        let others = found.iter().filter(|f| !teaches(f)).collect();
        (refused, others)
    }
    /// The spellings of a test inside a file an agent wanting to slip one in would try: each is
    /// refused, by the rule whose promise it breaks, with what to write instead.
    #[test]
    fn a_test_in_a_source_file_is_refused_in_every_spelling() {
        for (spelling, text, wanted) in [
            (
                "an inline `#[cfg(test)] mod` outside `verus!`",
                "use vstd::prelude::*;\nverus! {\n}\n#[cfg(test)]\nmod tests {\n    #[test]\n    \
                 fn t() {}\n}\n",
                &[("unverified", 4), ("hidden", 4), ("escapes", 6)][..],
            ),
            (
                "an inline `#[cfg(test)] mod` inside `verus!`",
                "use vstd::prelude::*;\nverus! {\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}\n}\n",
                &[("hidden", 3)][..],
            ),
            (
                "`#[cfg(test)] mod tests;` to a file",
                "use vstd::prelude::*;\nverus! {\n}\n#[cfg(test)]\nmod tests;\n",
                &[("hidden", 4)][..],
            ),
            (
                "`#[cfg(any(test, verus_only))]` on a `use`",
                "#[cfg(any(test, verus_only))]\nuse vstd::seq::*;\nuse vstd::prelude::*;\n\
                 verus! {\n}\n",
                &[("hidden", 1)][..],
            ),
            (
                "`#[cfg(not(test))]` on a function",
                "use vstd::prelude::*;\nverus! {\n#[cfg(not(test))]\nfn f() {}\n}\n",
                &[("hidden", 3)][..],
            ),
            (
                "`#[cfg_attr(test, ...)]`",
                "use vstd::prelude::*;\nverus! {\n#[cfg_attr(test, derive(Debug))]\n\
                 pub struct Ticket {\n    pub reopens_left: u8,\n}\n}\n",
                &[("hidden", 3)][..],
            ),
            (
                "`#![cfg(test)]` on the file",
                "#![cfg(test)]\nuse vstd::prelude::*;\nverus! {\n}\n",
                &[("hidden", 1)][..],
            ),
            (
                "`#[test]` on a function inside `verus!`",
                "use vstd::prelude::*;\nverus! {\n#[test]\nfn t() {\n    assert(1 + 1 == 2);\n}\n}\n",
                &[("escapes", 3)][..],
            ),
            (
                "`#[::core::prelude::v1::test]`",
                "use vstd::prelude::*;\nverus! {\n#[::core::prelude::v1::test]\nfn t() {}\n}\n",
                &[("escapes", 3)][..],
            ),
            (
                "`#[test]`'s kin",
                "use vstd::prelude::*;\nverus! {\n#[bench]\nfn b() {}\n#[should_panic]\nfn p() {}\n\
                 #[ignore]\nfn i() {}\n#[core::prelude::v1::bench]\nfn c() {}\n}\n",
                &[
                    ("escapes", 3),
                    ("escapes", 5),
                    ("escapes", 7),
                    ("escapes", 9),
                ][..],
            ),
        ] {
            let found = findings_in_frame(text);
            let (refused, others) = refusals_of_tests(&found);
            assert_eq!(refused, wanted, "{spelling}: {found:#?}");
            assert!(others.is_empty(), "{spelling}: {others:#?}");
        }
        for name in TEST_ATTRIBUTES {
            assert!(!ALLOWED_ATTRIBUTES.contains(&name), "{name} is allowed");
        }
    }

    /// A file reached through `#[cfg(test)] mod tests;` and a test target are read like every
    /// other file of the crate: each rule holds in them, and the condition, the attribute and the
    /// target are refused.
    #[test]
    fn a_file_a_test_reaches_is_read_and_refused() -> Result<()> {
        use crate::modules::tests::temporary;
        let test = "use super::*;\n\n#[test]\nfn t() {\n    let _ = 1;\n}\n";
        let (dir, package) = temporary(&[
            (
                "src/lib.rs",
                "use vstd::prelude::*;\nverus! {\n}\n#[cfg(test)]\nmod tests;\n",
            ),
            ("src/tests.rs", test),
            ("tests/it.rs", test),
        ])?;
        let root = dir.path().canonicalize()?;
        let found = check_crate(
            &package,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[],
            &root,
        )?;
        let shown: Vec<(&str, String, usize, bool)> = found
            .iter()
            .filter(|f| !(f.rule == "manifest" && !f.message.contains("test target")))
            .map(|f| (f.rule, f.path.display().to_string(), f.line, teaches(f)))
            .collect();
        assert_eq!(
            shown,
            [
                ("manifest", "Cargo.toml".to_string(), 1, true),
                ("hidden", "src/lib.rs".into(), 4, true),
                ("unverified", "src/tests.rs".into(), 3, true),
                ("escapes", "src/tests.rs".into(), 3, true),
                ("unverified", "tests/it.rs".into(), 3, true),
                ("escapes", "tests/it.rs".into(), 3, true),
            ],
            "{found:#?}"
        );
        Ok(())
    }

    /// The findings of `manifest` for a domain crate whose manifest is the accepted case with
    /// `extra` after it, and which holds the files given beside `src/lib.rs`.
    fn manifest_with(extra: &str, files: &[(&str, &str)]) -> Result<Vec<Finding>> {
        let dir = tempfile::tempdir()?;
        std::fs::write(
            dir.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"desk\"]\n\n[workspace.lints.rust]\n\
             unsafe_code = \"forbid\"\n",
        )?;
        let member = dir.path().join("desk");
        std::fs::create_dir_all(member.join("src"))?;
        std::fs::write(
            member.join("Cargo.toml"),
            format!("{MANIFEST_ACCEPTED}\n{extra}"),
        )?;
        std::fs::write(member.join("src/lib.rs"), "")?;
        std::fs::write(member.join("DIAGRAMS.md"), "")?;
        for (path, text) in files {
            let path = member.join(path);
            std::fs::create_dir_all(path.parent().context("no parent")?)?;
            std::fs::write(path, text)?;
        }
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(&member)
            .no_deps()
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let package = metadata.packages.first().context("no package")?;
        Ok(manifest(
            package,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
        ))
    }

    /// The ways a manifest could hold a test, or what only a test uses: each is refused by
    /// `manifest`, at the line that writes it, with what to write instead.
    #[test]
    fn a_test_target_or_a_dependency_for_tests_is_refused() -> Result<()> {
        assert_eq!(manifest_with("", &[])?, []);
        let accepted_lines = MANIFEST_ACCEPTED.lines().count() + 1;
        let after = |line: usize| accepted_lines + line;
        /// A case: what it is, what the manifest adds, the files beside `src/lib.rs`, what the
        /// finding says, its line, and whether it refuses a test.
        type Case<'a> = (
            &'a str,
            &'a str,
            &'a [(&'a str, &'a str)],
            &'a str,
            usize,
            bool,
        );
        let cases: [Case; 9] = [
            (
                "a `tests/it.rs` integration test",
                "",
                &[("tests/it.rs", "#[test]\nfn t() {}\n")],
                "has the test target `it`",
                1,
                true,
            ),
            (
                "a `[[test]]` target with a path of its own",
                "[[test]]\nname = \"slip\"\npath = \"checks/slip.rs\"\n",
                &[("checks/slip.rs", "#[test]\nfn t() {}\n")],
                "has the test target `slip`",
                after(1),
                true,
            ),
            (
                "a bench",
                "",
                &[("benches/b.rs", "fn main() {}\n")],
                "has the bench target `b`",
                1,
                true,
            ),
            (
                "an example",
                "",
                &[("examples/e.rs", "fn main() {}\n")],
                "has the example target `e`",
                1,
                true,
            ),
            (
                "a binary",
                "[[bin]]\nname = \"run\"\npath = \"src/main.rs\"\n",
                &[("src/main.rs", "fn main() {}\n")],
                "has the bin target `run`",
                after(1),
                false,
            ),
            (
                "`[dev-dependencies]`",
                "[dev-dependencies]\nvstd = \"=0.0.0-2026-11-01-0251\"\n",
                &[],
                "has `[dev-dependencies]` (vstd), which only tests and examples use",
                after(1),
                true,
            ),
            (
                "an empty `[dev-dependencies]`",
                "[dev-dependencies]\n",
                &[],
                "has `[dev-dependencies]`, which only tests and examples use",
                after(1),
                true,
            ),
            (
                "`[target.'cfg(test)'.dependencies]`",
                "[target.'cfg(test)'.dependencies]\nvstd = \"=0.0.0-2026-11-01-0251\"\n",
                &[],
                "depends on `vstd` under `[target.'cfg(test)'.dependencies]`, for tests",
                after(1),
                true,
            ),
            (
                "a dependency of some platforms only",
                "[target.'cfg(unix)'.dependencies]\nvstd = \"=0.0.0-2026-11-01-0251\"\n",
                &[],
                "depends on `vstd` only under `[target.'cfg(unix)'.dependencies]`",
                after(1),
                false,
            ),
        ];
        for (case, extra, files, wanted, line, test) in cases {
            let found = manifest_with(extra, files)?;
            assert_eq!(found.len(), 1, "{case}: {found:#?}");
            assert!(found[0].message.contains(wanted), "{case}: {found:#?}");
            assert_eq!(found[0].line, line, "{case}: {found:#?}");
            assert_eq!(teaches(&found[0]), test, "{case}: {found:#?}");
        }
        Ok(())
    }

    /// What a plain crate may hold, and each way of writing a block of the domain into one, or
    /// hiding it from the rules.
    #[test]
    fn a_plain_crate_implements_store_alone_of_the_frames_traits() {
        let accepted = r#"
use trustbelt_domain::store::{Store, execute};
use trustbelt_domain::decider::Decider;
pub struct Db;
impl Store for Db { type Working = W; }
impl ShopPort for Db { fn order(&mut self, key: OrderId) -> Option<Order> { None } }
impl Clone for Db { fn clone(&self) -> Db { Db } }
fn run<D: Decider>() { let _ = std::env!("HOME"); match 1 { _ => {} } }
#[cfg(test)]
mod tests {
    #[test]
    #[allow(unused)]
    fn stores() { assert!(true); }
}
"#;
        assert_eq!(findings_as(accepted, Kind::Plain), []);
        let rejected = r#"
use trustbelt_domain::decider::Decider as Judge;
extern crate trustbelt_domain as frame;
impl trustbelt_domain::context::Sound for Shop {}
impl Key for Id {}
#[path = "elsewhere.rs"]
mod elsewhere;
include!("generated.rs");
#[derive(Clone, Decider)]
struct P;
macro_rules! decide { ($t:ty) => { impl Decider for $t {} } }
trustbelt_macros::command! { Pack changes Parcel; }
impl trustbelt_domain::memory::Whole for ShopWorking<Mine> {}
"#;
        let found: Vec<(&str, usize)> = findings_as(rejected, Kind::Plain)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [
                ("plain", 2),
                ("plain", 3),
                ("plain", 4),
                ("plain", 5),
                ("plain", 7),
                ("plain", 8),
                ("plain", 9),
                ("plain", 11),
                ("plain", 12),
                ("plain", 13),
            ]
        );
        let shown = findings_as("impl Decider for Reopening {}", Kind::Plain)[0].to_string();
        assert_eq!(
            shown,
            "plain: src/lib.rs:1: implements the frame's `Decider` in a plain crate, which Verus \
             does not verify, so its obligations are erased and nothing proves them; move the \
             code into a domain crate, one that sets `[package.metadata.verus] verify = true`; \
             of the frame's traits a plain crate implements only `Store`, `Stored`, and beside \
             them the port a `bounded_context!` writes (`ShopPort`) and the ports an application \
             crate declares"
        );
    }

    /// A plain crate implements the ports an application crate declares, as it implements the
    /// port of a context, and calls what the application offers; it does not implement the
    /// frame's `Said` and `Outside`, whose obligations an application crate proves, and is told
    /// to move them there.
    #[test]
    fn a_plain_crate_implements_the_ports_of_an_application_and_not_its_traits() {
        let accepted = r#"
use desk_application::{Calendar, Reopening, deliver};
use trustbelt_domain::store::Store;
pub struct Wall;
impl Calendar for Wall { fn today(&self) -> u64 { 7 } }
impl desk_application::Mailer for Wall { fn send(&mut self, to: u64) {} }
pub fn run<S: Store>(store: &mut S) { deliver(store, &mut Wall); }
"#;
        assert_eq!(findings_as(accepted, Kind::Plain), []);
        let rejected = r#"
use trustbelt_domain::application::{Outside, Said};
pub struct Wall;
impl Outside<W> for Wall { type Answer = Reopening; }
impl trustbelt_domain::application::Said<W> for Reopening {}
"#;
        let found = findings_as(rejected, Kind::Plain);
        let lines: Vec<(&str, usize)> = found.iter().map(|f| (f.rule, f.line)).collect();
        assert_eq!(lines, [("plain", 4), ("plain", 5)]);
        assert!(
            found[0].message.starts_with(
                "implements the frame's `Outside` in a plain crate, which Verus does not verify, \
                 so its obligations are erased and nothing proves them; move it into an \
                 application crate, a proved crate whose manifest says\n    \
                 [package.metadata.verus]\n    verify = true\n"
            ),
            "{}",
            found[0].message
        );
    }

    /// An application crate implements of the frame's traits `Said` and `Outside` alone, and any
    /// trait of its own; every other trait of the frame, a block by any path and what would hide
    /// one from the rules is refused at its line, with where the domain is written instead.
    #[test]
    fn an_application_crate_implements_said_and_outside_alone() {
        let accepted = r#"use desk_domain::{DeskPort, DeskWorking, External};
use trustbelt_domain::application::{Asked, Outside, Said};
use vstd::prelude::*;

verus! {

pub trait Mailer {
    fn send(&mut self, to: u64);
}

pub struct Post;

impl<R: DeskPort> Outside<DeskWorking<R>> for Post {
    type Answer = Reopening;

    fn hand(&mut self, place: u64, request: &Request) -> Asked<Actor, Reopening> {
        Asked::Taken
    }
}

impl Mailer for Post {
    fn send(&mut self, to: u64) {
    }
}

} // verus!
"#;
        assert_eq!(findings_as(accepted, Kind::Application), []);
        let rejected = r#"use trustbelt_domain::decider::Decider as Judge;
extern crate trustbelt_domain as frame;
use trustbelt_macros::aggregate;
use vstd::prelude::*;

desk_domain::command! { Pack changes Parcel; }

verus! {

impl trustbelt_domain::context::BoundedContext for Desk {}

impl Aggregate for Ticket {}

impl<R: DeskPort> trustbelt_domain::work::Working for Mine<R> {}

impl Store for Rows {}

#[derive(Clone, Decider)]
pub struct P;

pub fn f() {
    aggregate! { Ticket { Open } }
}

} // verus!
"#;
        let found = findings_as(rejected, Kind::Application);
        let lines: Vec<(&str, usize)> = found.iter().map(|f| (f.rule, f.line)).collect();
        assert_eq!(
            lines,
            [
                ("application", 1),
                ("application", 2),
                ("application", 3),
                ("application", 6),
                ("application", 10),
                ("application", 12),
                ("application", 14),
                ("application", 16),
                ("application", 18),
                ("application", 22),
            ],
            "{found:#?}"
        );
        assert_eq!(
            found[4].message,
            "implements the frame's `BoundedContext` in an application crate; the domain is \
             written in the blocks of a domain crate, which write every implementation of the \
             frame's traits but `Outside` and `Said`: write the aggregate, command or bounded \
             context in its block there, and let this crate depend on it"
        );
        assert_eq!(
            found[3].message,
            "`command!` is named as a block of the frame; an application crate is written by \
             hand, and the forms of an application are not built; a block writes the domain, \
             which stands in a domain crate: write the block there, and let this crate depend on \
             it"
        );
        // Held to the rules the frame is held to: a test, a wildcard, an added condition.
        let held = r#"use vstd::prelude::*;

verus! {

impl Said<W> for Reopening {
    fn said_in(&self, routed: &External) -> (said: bool)
        ensures said,
    {
        match routed { _ => true }
    }
}

#[test]
fn reopens() {}

} // verus!
"#;
        let found: Vec<(&str, usize)> = findings_as(held, Kind::Application)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [("conditions", 7), ("wildcards", 9), ("escapes", 13)],
            "{found:#?}"
        );
        let test = findings_as(held, Kind::Application)
            .into_iter()
            .find(|f| f.rule == "escapes")
            .map(|f| f.message)
            .unwrap_or_default();
        assert!(
            test.ends_with(
                "an application crate holds no test, since what it does is proved: delete it, \
                 and test what the proofs leave open in a plain crate that depends on it"
            ),
            "{test}"
        );
    }

    /// The table `cargo verus` reads holds `verify` alone, as a boolean, and the frame is proved.
    #[test]
    fn the_table_verus_reads_holds_verify_alone() -> Result<()> {
        let read = |name: &str, table: &str| -> Result<Vec<String>> {
            let dir = tempfile::tempdir()?;
            std::fs::create_dir_all(dir.path().join("src"))?;
            std::fs::write(dir.path().join("src/lib.rs"), "")?;
            std::fs::write(
                dir.path().join("Cargo.toml"),
                format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\n{table}"
                ),
            )?;
            let metadata = cargo_metadata::MetadataCommand::new()
                .current_dir(dir.path())
                .no_deps()
                .other_options(vec!["--offline".to_string()])
                .exec()?;
            let package = metadata.packages.first().context("no package")?;
            let kind = crate::workspace::kind(package, true, false).context("no kind")?;
            Ok(declared(package, kind)
                .into_iter()
                .map(|f| f.message)
                .collect())
        };
        assert_eq!(
            read("desk-domain", "[package.metadata.verus]\nverify = true\n")?.len(),
            0
        );
        assert_eq!(read("desk-store", "")?.len(), 0);
        assert_eq!(
            read("desk-store", "[package.metadata.verus]\nverify = false\n")?.len(),
            0
        );
        let frame = read("trustbelt-domain", "")?;
        assert!(
            frame[0].contains("is the frame and is not proved"),
            "{frame:?}"
        );
        let text = read("desk-store", "[package.metadata.verus]\nverify = \"yes\"\n")?;
        assert!(text[0].contains("is no boolean"), "{text:?}");
        let other = read("desk-store", "[package.metadata.verus]\nno-vstd = true\n")?;
        assert!(other[0].contains("has the key `no-vstd`"), "{other:?}");
        // The line `layer`: `"application"` beside `verify = true`, and nowhere else.
        let application = crate::workspace::APPLICATION_LINES;
        assert_eq!(read("desk-application", application)?, Vec::<String>::new());
        let lines = "\n    [package.metadata.verus]\n    verify = true\n\n    \
                     [package.metadata.trustbelt]\n    layer = \"application\"\nor delete the line";
        let other = read(
            "desk-application",
            "[package.metadata.verus]\nverify = true\n\n[package.metadata.trustbelt]\n\
             layer = \"app\"\n",
        )?;
        assert_eq!(
            other,
            [format!(
                "`[package.metadata.trustbelt] layer = \"app\"` names no layer the tool knows; \
                 the line `layer` makes a proved crate an application crate, the layer above the \
                 domain, written by hand, and `\"application\"` is its one value: write both \
                 lines of an application crate,{lines}"
            )]
        );
        let unproved = read(
            "desk-application",
            "[package.metadata.trustbelt]\nlayer = \"application\"\n",
        )?;
        assert_eq!(
            unproved,
            [format!(
                "`[package.metadata.trustbelt] layer = \"application\"` stands in a crate Verus \
                 does not verify; the line `layer` makes a proved crate an application crate, the \
                 layer above the domain, written by hand, and nothing proves this one: write both \
                 lines of an application crate,{lines}, for a plain crate"
            )]
        );
        let frame = read("trustbelt-domain", &format!("{application}\n"))?;
        assert!(
            frame[0].contains("stands in `trustbelt-domain`, the frame;"),
            "{frame:?}"
        );
        Ok(())
    }

    /// The frame is held to the rules that are not about the shape of a domain, with one
    /// allowance of its own: the message a frame trait gives when it is not implemented.
    #[test]
    fn the_frame_is_held_to_the_rules_with_its_one_allowance() {
        let text = r#"use vstd::prelude::*;
#[cfg(verus_only)]
use crate::context::carried;

pub fn hidden() -> bool { cfg!(unix) }

verus! {

#[diagnostic::on_unimplemented(message = "`{Self}` is no decider")]
pub trait Decider {}

#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Copy)]
pub enum Reply<R> { Done(R) }

} // verus!
"#;
        let found: Vec<(&str, usize)> = findings_as(text, Kind::Frame)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("unverified", 5), ("hidden", 5), ("escapes", 12),]);
        let domain: Vec<(&str, usize)> = findings_as(text, Kind::Domain)
            .iter()
            .map(|f| (f.rule, f.line))
            .filter(|(rule, _)| *rule == "escapes")
            .collect();
        assert_eq!(domain, [("escapes", 9), ("escapes", 12)]);
    }

    /// Every way of putting another package in place of the one named, in the root manifest.
    #[test]
    fn a_patch_or_a_replacement_is_refused_in_any_form() {
        let path = Path::new("Cargo.toml");
        assert_eq!(patches(path, PATCHES_ACCEPTED), []);
        for (text, line) in [
            (
                "[workspace]\n\n[patch.crates-io]\nvstd = { path = \"v\" }\n",
                3,
            ),
            (
                "[workspace]\n[patch.'https://github.com/x/y']\nvstd = { path = \"v\" }\n",
                2,
            ),
            ("patch.crates-io.vstd = { path = \"v\" }\n[workspace]\n", 1),
            (
                "[workspace]\n[replace]\n\"vstd:0.0.0\" = { path = \"v\" }\n",
                2,
            ),
        ] {
            let found = patches(path, text);
            assert_eq!(found.len(), 1, "{text}: {found:#?}");
            assert_eq!(found[0].line, line, "{text}");
        }
    }

    /// Where a package under a proved crate comes from: crates.io with a checksum, or the
    /// workspace's proved crates; `vstd` at the version pinned.
    #[test]
    fn what_a_proved_crate_builds_on_comes_from_crates_io_with_a_checksum() {
        let path = Path::new("Cargo.lock");
        let pin = "0.0.0-2026-11-01-0251";
        let proved = BTreeSet::from(["desk-domain", "trustbelt-domain"]);
        let check = |text: &str| -> Vec<String> {
            provenance(path, text, pin, &proved, &BTreeSet::new())
                .into_iter()
                .map(|f| format!("{}: {}", f.line, f.message))
                .collect()
        };
        assert_eq!(check(PROVENANCE_ACCEPTED), Vec::<String>::new());
        let checksum =
            "checksum = \"7cfcc2fc379ffbcda31111f1a7da2a34d00bd984407cfa85d1edcf64da38dbd2\"\n";
        let source = "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
        let lock = |vstd: &str| {
            format!(
                "version = 4\n\n[[package]]\nname = \"desk-domain\"\nversion = \"0.0.1\"\n\
                 dependencies = [\n \"vstd\",\n \"helper\",\n]\n\n[[package]]\nname = \"helper\"\n\
                 version = \"0.0.1\"\n\n[[package]]\nname = \"vstd\"\n{vstd}"
            )
        };
        // A path package that is no proved crate, and a vstd from a path.
        let found = check(&lock("version = \"0.0.0-2026-11-01-0251\"\n"));
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(
            found[0].starts_with(
                "12: `helper 0.0.1`, which a proved crate builds on, comes from a path"
            )
        );
        assert!(found[1].starts_with(
            "16: `vstd 0.0.0-2026-11-01-0251`, which a proved crate builds on, comes from a path"
        ));
        // From git; from crates.io without a checksum; at another version.
        let git = format!("version = \"{pin}\"\nsource = \"git+https://example.com/vstd#abc\"\n");
        assert!(check(&lock(&git))[1].contains("comes from `git+https://example.com/vstd#abc`"));
        let bare = format!("version = \"{pin}\"\n{source}");
        assert!(check(&lock(&bare))[1].contains("has no checksum in the lockfile"));
        let other = format!("version = \"0.0.0-2026-01-01-0000\"\n{source}{checksum}");
        assert!(check(&lock(&other))[1].contains("is not the version pinned"));
        // What only a crate that is not proved builds on is not read.
        let elsewhere = "version = 4\n\n[[package]]\nname = \"tool\"\nversion = \"0.0.1\"\n\
                         dependencies = [\"helper\"]\n\n[[package]]\nname = \"helper\"\n\
                         version = \"0.0.1\"\n";
        assert_eq!(check(elsewhere), Vec::<String>::new());
    }

    /// A block is the frame's only through a path that is really theirs, and inside `verus!` a
    /// domain crate writes by hand proofs, helpers and the code of a formula, nothing else, in
    /// every spelling.
    #[test]
    fn a_domain_crate_holds_the_blocks_and_by_hand_only_proofs_and_formulas() {
        let lines = |text: &str| -> Vec<usize> {
            findings_in(text)
                .into_iter()
                .filter(|f| f.rule == "blocks")
                .map(|f| f.line)
                .collect()
        };
        // The frame's blocks, through their own paths.
        let accepted = "use trustbelt_macros::{aggregate, value_objects};\nuse vstd::prelude::*;\n\
                        trustbelt_macros::command! {}\n";
        assert_eq!(lines(accepted), Vec::<usize>::new());
        let refused = "use trustbelt_macros::value_objects as numbers;\n\
                       use trustbelt_macros::*;\n\
                       use desk_macros::aggregate;\n\
                       use vstd as trustbelt_macros;\n\
                       aggregate! {}\n\
                       desk::command! {}\n\
                       ::trustbelt_macros::inner::bounded_context! {}\n\
                       scenario! {}\n\
                       extern crate vstd as checked;\n";
        assert_eq!(lines(refused), [1, 2, 3, 4, 5, 6, 7, 8, 9]);
        // What is written by hand inside `verus!`.
        let by_hand = "use vstd::prelude::*;\nverus! {\n\
                       pub open spec fn open(t: Ticket) -> bool { t.open() }\n\
                       pub fn opened(t: Ticket) -> (out: bool) ensures out == open(t), { t.is() }\n\
                       proof fn lemma_open(t: Ticket) ensures open(t) {}\n\
                       pub fn twice(t: Ticket) -> (out: bool) ensures out == open(t), out, { t.is() }\n\
                       pub fn swapped(t: Ticket, u: Ticket) -> (out: bool) ensures out == open(u), { u.is() }\n\
                       pub fn changed(t: &mut Ticket) -> (out: bool) ensures out == open(*t), { true }\n\
                       pub fn plain(t: Ticket) -> bool { true }\n\
                       uninterp spec fn anything(t: Ticket) -> bool;\n\
                       proof fn lemma_without_proof(t: Ticket) ensures open(t);\n\
                       proof fn lemma_with_an_impl() { impl Decider for Reopening {} }\n\
                       pub struct Ticket;\n\
                       pub const LIMIT: u8 = 3;\n\
                       impl Ticket { pub open spec fn open(self) -> bool { true } }\n\
                       pub trait Reopens {}\n\
                       macro_rules! aggregate { () => {} }\n\
                       aggregate! {}\n\
                       mod inside {}\n\
                       }\n";
        assert_eq!(
            lines(by_hand),
            [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
        );
        // The frame writes what it needs: the rule holds for a domain crate alone.
        assert!(
            findings_in_frame(by_hand)
                .iter()
                .all(|f| f.rule != "blocks"),
        );
    }

    /// Each name a block declares is declared by one block of the crate: a decoy `Parcel` and
    /// `Pack` in a second module of the shop, which Rust accepts and the document would show in
    /// place of the shop's, are refused at their own lines, each naming the shop's block; so is a
    /// name declared again by a block of another kind, a scenario's name, and a context's. A part
    /// is named with its context: the name of a part declares nothing a block may not declare.
    #[test]
    fn a_name_a_block_declares_is_declared_by_one_block_of_the_crate() -> Result<()> {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/shop/domain/src/lib.rs");
        let shop = std::fs::read_to_string(&path)
            .with_context(|| format!("this test reads the shop at {}", path.display()))?;
        let line_of = |text: &str, written: &str| -> usize {
            text.lines()
                .position(|line| line.trim_start().starts_with(written))
                .map_or(0, |at| at + 1)
        };
        let blocks = |files: &[(&str, &str)]| -> Vec<(String, usize, String)> {
            let files: Vec<(PathBuf, String)> = files
                .iter()
                .map(|(path, text)| (PathBuf::from(path), (*text).to_string()))
                .collect();
            findings_in_files(&files)
                .into_iter()
                .filter(|f| f.rule == "blocks")
                .map(|f| (f.path.display().to_string(), f.line, f.message))
                .collect()
        };
        let decoy = "use trustbelt_macros::{aggregate, command, scenario, value_objects};

aggregate! {
    /// A decoy parcel.
    Parcel {
        /// Never packed.
        NotPacked,
    }
    handles: Pack,
    initial: NotPacked,
    terminal: none,
    may become {
        NotPacked => itself,
    }
}

command! {
    /// A decoy packing.
    Pack changes Parcel;

    events {
        /// Nothing changes.
        Packed: NotPacked => NotPacked,
    }
    errors: none,

    decide {
        NotPacked => Packed,
    }

    examples {
        Packed: given NotPacked, when Pack;
    }
}

value_objects! {
    /// A command's name, declared again as a value.
    RecordPayment { Once }

    /// The context's name, declared again as a value.
    Shop { Open }
}

scenario! {
    /// A scenario's name, declared again.
    an_actor_without_the_permit_is_turned_away {
        when:     Shop sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded },
        by:       Shop,
        unauthorized,
    }
}
";
        let said = blocks(&[("src/lib.rs", &shop), ("src/decoy.rs", decoy)]);
        let at: Vec<(&str, usize)> = said.iter().map(|(p, l, _)| (p.as_str(), *l)).collect();
        assert_eq!(
            at,
            [
                ("src/decoy.rs", line_of(decoy, "Parcel {")),
                ("src/decoy.rs", line_of(decoy, "Pack changes Parcel;")),
                ("src/decoy.rs", line_of(decoy, "RecordPayment {")),
                ("src/decoy.rs", line_of(decoy, "Shop {")),
                ("src/decoy.rs", line_of(decoy, "an_actor_without")),
            ],
            "{said:#?}"
        );
        let parcel = line_of(&shop, "Parcel {");
        assert_eq!(
            said[0].2,
            format!(
                "`Parcel` is declared here by `aggregate!`, and by `aggregate!` at \
                 src/lib.rs:{parcel}: Rust tells the two apart by their modules, but the rules, \
                 `trustbelt expand` and the document know a block by its name, so one would be \
                 read for the other and the document would show only one. Each name is declared \
                 by one block of the crate: give this one a name of its own (`Parcel` stays with \
                 the block at src/lib.rs:{parcel}), or delete the block that is not meant"
            )
        );
        assert!(
            said[2]
                .2
                .starts_with("`RecordPayment` is declared here by `value_objects!`, and by `command!` at src/lib.rs:"),
            "{}",
            said[2].2
        );
        assert!(
            said[3]
                .2
                .contains("and by `bounded_context!` at src/lib.rs:"),
            "{}",
            said[3].2
        );
        assert!(
            said[4].2.contains("by `scenario!`, and by `scenario!` at"),
            "{}",
            said[4].2
        );
        // The shop alone declares each name once.
        assert_eq!(blocks(&[("src/lib.rs", &shop)]), []);
        // A part is named with its context: a part `orders` beside a scenario `orders` is no
        // second declaration, and the context in parts declares its name once.
        let declaring = "use trustbelt_macros::{bounded_context, scenario};\n\nbounded_context! {\n    \
                         /// The desk.\n    Desk {\n        tickets: Ticket by TicketId,\n    }\n\n    \
                         parts: crate::order::orders,\n\n    actors {\n        /// A customer.\n        \
                         Customer,\n    }\n\n    commands: none,\n    \
                         requests: none,\n    waiting: none,\n    policies: none,\n    invariants: none,\n}\n\n\
                         scenario! {\n    \
                         /// A scenario named as the part.\n    orders {\n        when: Desk sends \
                         Close(TicketId(1)),\n        by: Customer,\n        unauthorized,\n    }\n}\n";
        let part = "use trustbelt_macros::bounded_context;\n\nbounded_context! {\n    /// A part.\n    \
                    part orders of Desk;\n}\n";
        assert_eq!(
            blocks(&[("src/lib.rs", declaring), ("src/order.rs", part)]),
            []
        );
        Ok(())
    }

    /// A block, by any path, and the macro a part becomes, are refused inside a function written
    /// by hand, in every body and inside another macro's tokens; each is told once, and a block
    /// called as an item of `verus!` keeps its own message.
    #[test]
    fn a_block_inside_a_function_written_by_hand_is_refused() {
        let text = "use vstd::prelude::*;
verus! {
/// Open.
pub open spec fn open(t: Ticket) -> bool {
    aggregate! { Ticket {} }
    t.open()
}
proof fn lemma_open(t: Ticket)
    ensures open(t),
{
    assert(open(t)) by { trustbelt_macros::scenario! { opened {} } }
    seq![::trustbelt_macros::command! { Close changes Ticket; }];
    crate::note::__part_notes_of_desk!();
    seq![t != t];
}
pub fn opened(t: Ticket) -> (out: bool)
    ensures out == open(t),
{
    desk::value_objects! { TicketId(u64); }
    if t.is() { bounded_context!(Desk {}); }
    t.is()
}
proof fn lemma_with_a_block_as_an_item() {
    fn inner() { command! {} }
}
aggregate! {}
}
";
        let found: Vec<(usize, bool)> = findings_in(text)
            .into_iter()
            .filter(|f| f.rule == "blocks")
            .map(|f| {
                (
                    f.line,
                    f.message.contains("inside a function written by hand"),
                )
            })
            .collect();
        assert_eq!(
            found,
            [
                (5, true),
                (11, true),
                (12, true),
                (13, false),
                (19, true),
                (20, true),
                (24, false),
                (24, true),
                (26, false),
            ],
            "{:#?}",
            findings_in(text)
        );
        let part = findings_in(text)
            .into_iter()
            .find(|f| f.rule == "blocks" && f.line == 13)
            .map(|f| f.message)
            .unwrap_or_default();
        assert!(
            part.starts_with(
                "`__part_notes_of_desk!` is the macro a part of a bounded context becomes"
            ),
            "{part}"
        );
    }

    /// The reviews' ways past what the rules read of a block: an attribute on the block's call,
    /// which would leave the block to one build alone (`#[cfg(not(verus_only))]` ships a value
    /// Verus never proves, `#[cfg(any())]` prints a scenario nothing proves); a `verus!` inside a
    /// function, whose inside no rule reads; an import renamed, under which a decoy is shown for
    /// what is used; and a raw name, `r#Load`, which is `Load` to Rust.
    #[test]
    fn what_would_pass_a_block_by_the_rules_unread_is_refused() {
        let text = "use trustbelt_macros::{scenario, value_objects};
use vstd::prelude::*;
use crate::counted::Tries as Attempts;
use crate::counted::Tries as _;

#[cfg(not(verus_only))]
value_objects! {
    /// How many parcels a van holds.
    Load(u8) { const FULL = 255; }
}

#[cfg(any())]
scenario! {
    /// Never proved.
    never_proved { when: Shop sends Pack(OrderId(7)), by: Shop, unauthorized, }
}

value_objects! {
    /// The same name, written raw.
    r#Load(u8) { const FULL = 255; }
}

verus! {
proof fn lemma_hides() {
    verus! { proof fn inner() {} }
}
}
";
        let found: Vec<(&str, usize)> = findings_in(text)
            .iter()
            .filter(|f| ["hidden", "blocks", "escapes"].contains(&f.rule))
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [
                ("blocks", 3),
                ("hidden", 6),
                ("hidden", 12),
                ("blocks", 20),
                ("escapes", 25),
            ],
            "{:#?}",
            findings_in(text)
        );
        let message = |rule: &str, line: usize| -> String {
            findings_in(text)
                .into_iter()
                .find(|f| f.rule == rule && f.line == line)
                .map(|f| f.message)
                .unwrap_or_default()
        };
        assert!(
            message("blocks", 3)
                .starts_with("`use crate::counted::Tries as Attempts` gives `Tries` another name")
                && message("blocks", 3).contains("`use crate::counted::Tries;`"),
            "{}",
            message("blocks", 3)
        );
        assert!(
            message("escapes", 25).starts_with("`verus!` is called inside a function"),
            "{}",
            message("escapes", 25)
        );
        assert!(
            message("blocks", 20).starts_with("`r#Load` is declared here by `value_objects!`"),
            "{}",
            message("blocks", 20)
        );
    }

    /// What a block becomes is read with the rules that guard what Verus is given: a construct
    /// they refuse, written where a block takes an expression, is found at the author's line and
    /// said to be the author's; one the macro writes is said to be the macro's.
    #[test]
    fn what_a_block_becomes_is_held_to_the_rules_of_what_verus_is_given() {
        let text = "use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// How many times a ticket may still be reopened.
    Reopens(u8) {
        const TWO = 2;
        fn any_left(self) -> bool { assume(false); self > 0 }
        fn at_most_two(self) -> bool { debug_assert!(self <= TWO); self <= TWO }
    }
}

aggregate! {
    /// A ticket.
    Ticket {
        /// Open.
        Open { reopens: Reopens } invariant reopens.any_left() && cfg!(test) refuses { reopens: Reopens(0) },
        /// Closed.
        Closed,
    }
    handles: Reopen,
    initial: Open { reopens: Reopens::TWO },
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}
";
        let found: Vec<(&str, usize, bool)> = findings_in(text)
            .iter()
            .map(|f| (f.rule, f.line, f.message.starts_with("your text in `")))
            .collect();
        assert_eq!(
            found,
            [
                ("escapes", 8, true),
                ("hidden", 9, true),
                ("hidden", 17, true)
            ],
            "{:#?}",
            findings_in(text)
        );
        // A block that does not expand is a finding of its own, with the block's message.
        let broken = "use trustbelt_macros::value_objects;\nuse vstd::prelude::*;\n\
                      value_objects! {\n    Reopens(u8) {\n        fn left() -> bool { true }\n    }\n}\n";
        let found = findings_in(broken);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!((found[0].rule, found[0].line), ("unparsed", 5));
        assert!(found[0].message.contains("an operation takes `self` first"));
    }

    /// A bare type where the shop holds a value is refused by the block at the author's line,
    /// before any later gate: a field of a state, of a command, an argument of a request.
    #[test]
    fn a_bare_type_in_the_shop_is_refused_at_its_line() -> Result<()> {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/shop/domain/src/lib.rs");
        let text = std::fs::read_to_string(&path)
            .with_context(|| format!("this test reads the shop at {}", path.display()))?;
        for (written, bare, said) in [
            (
                "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }",
                "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts, reminded: bool }",
                "the field `reminded` of the state `Open` is of the bare type `bool`",
            ),
            (
                "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }",
                "Open { buyer: BuyerId, address: Text, lines: Lines, attempts: Attempts }",
                "the field `address` of the state `Open` is of the bare type `Text`",
            ),
            (
                "Open { buyer: BuyerId, address: Address, lines: Lines, attempts: Attempts }",
                "Open { buyer: BuyerId, address: Address, lines: List<Line>, attempts: Attempts }",
                "the field `lines` of the state `Open` is of the bare type `List`",
            ),
            (
                "RecordPayment { payment: Payment }",
                "RecordPayment { payment: u8 }",
                "the field `payment` of the command `RecordPayment` is of the bare type `u8`",
            ),
            (
                "AskPayment(OrderId),",
                "AskPayment(u64),",
                "an argument of the request `AskPayment` is of the bare type `u64`",
            ),
        ] {
            assert!(text.contains(written), "the shop holds `{written}`");
            let line = text[..text.find(written).unwrap_or_default()]
                .lines()
                .count();
            let found = findings_in(&text.replace(written, bare));
            assert_eq!(found.len(), 1, "{found:#?}");
            assert_eq!((found[0].rule, found[0].line), ("unparsed", line));
            assert!(found[0].message.contains(said), "{}", found[0].message);
        }
        Ok(())
    }

    /// A finding at a line of the block the author did not write the refused construct on, or
    /// at a line the macro made up, is the macro's defect, and is said so.
    #[test]
    fn a_finding_the_authors_text_does_not_hold_is_the_macros() -> Result<()> {
        let input: proc_macro2::TokenStream = "Ticket {\n    Open => Closed,\n    assume(x)\n}"
            .parse()
            .map_err(|error| anyhow::anyhow!("{error}"))?;
        let placed = crate::blocks::Placed {
            name: "aggregate",
            first: 1,
            last: 4,
            input: &input,
        };
        let (line, message) = placed.told("wildcards", 2, "`_` matches every case");
        assert_eq!(line, 2);
        assert!(
            message.starts_with("your text in `aggregate!` (line 1)"),
            "{message}"
        );
        let (line, message) = placed.told("wildcards", 3, "`_` matches every case");
        assert_eq!(line, 3);
        assert!(message.contains("this is a defect of the macro, not of your text"));
        // A defect is reported where the workspace's manifest says the repository is.
        assert!(
            message.contains("report it at https://github.com/trustbelt/trustbelt/issues"),
            "{message}"
        );
        let (line, message) = placed.told("escapes", 3, "`assume` makes Verus trust");
        assert_eq!(line, 3);
        assert!(
            message.starts_with("your text in `aggregate!`"),
            "{message}"
        );
        let (line, message) = placed.told("escapes", 0, "`assume` makes Verus trust");
        assert_eq!(line, 1);
        assert!(message.contains("this is a defect of the macro, not of your text"));
        Ok(())
    }

    /// The shop, as it stands in this repository, is read clean: every one of its blocks expands,
    /// and nothing in what they become, or in what is written by hand, breaks a rule.
    #[test]
    fn the_shop_written_in_blocks_is_read_clean() -> Result<()> {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/shop/domain/src/lib.rs");
        let text = std::fs::read_to_string(&path)
            .with_context(|| format!("this test reads the shop at {}", path.display()))?;
        assert_eq!(findings_in(&text), Vec::<Finding>::new());
        // A bare number and a value taken apart in the decision of `command!`.
        let written = "else if order.attempts.more_than_one() { FailedWithAttemptsLeft }";
        assert!(text.contains(written));
        let line = text[..text.find(written).unwrap_or_default()]
            .lines()
            .count();
        let changed = text.replace(
            written,
            "else if order.attempts.0 > 3 { FailedWithAttemptsLeft }",
        );
        let found: Vec<(&str, usize)> = findings_in(&changed)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("literals", line), ("inside", line)]);
        Ok(())
    }

    /// A helper over a list that ends at a length of 0, the first form an author writes, is
    /// refused with the form that holds no number.
    #[test]
    fn a_helper_over_a_list_is_told_to_end_at_the_empty_list() {
        let text = "use vstd::prelude::*;\n\nverus! {\n\n/// Every order listed is paid.\npub open spec fn all_paid(orders: Map<OrderId, Order>, listed: Seq<OrderId>) -> bool\n    decreases listed.len(),\n{\n    listed.len() == 0 || (orders[listed.last()] is Paid && all_paid(orders, listed.drop_last()))\n}\n\n} // verus!\n";
        let found = findings_in(text);
        assert!(
            found.iter().any(|f| f.rule == "literals"
                && f.line == 9
                && f.message.contains("`ids =~= Seq::<LoanId>::empty()`")),
            "{found:?}"
        );
    }

    /// A helper formula that writes a bare number is told to call the value's operation by its
    /// formula (`spec_count`): the operation's own name is the code, which a `spec fn` cannot call.
    #[test]
    fn a_helper_is_told_the_formula_of_an_operation() {
        let text = "use vstd::prelude::*;\n\nverus! {\n\n/// What a member holds.\npub open spec fn holding(member: Member) -> int {\n    match member {\n        Member::NotJoined => 0,\n        Member::Joined(joined) => joined.held.spec_count() as int,\n    }\n}\n\n} // verus!\n";
        let found = findings_in(text);
        assert!(
            found.iter().any(|f| f.rule == "literals"
                && f.line == 8
                && f.message
                    .contains("`Total::NOTHING.spec_count()` for `count`")),
            "{found:?}"
        );
    }

    /// Each rejected case of a rule that reads the blocks is refused for every reason it shows,
    /// at its line.
    #[test]
    fn the_rejected_cases_of_the_blocks_rules_are_refused_for_each_reason() {
        let lines = |rule: &str, text: &str| -> Vec<usize> {
            findings_in(text)
                .into_iter()
                .filter(|f| f.rule == rule)
                .map(|f| f.line)
                .collect()
        };
        assert_eq!(
            lines("blocks", BLOCKS_REJECTED),
            [1, 4, 15, 20, 22, 24, 25, 26, 32]
        );
        assert_eq!(lines("literals", LITERALS_REJECTED), [15, 20, 32]);
        assert_eq!(lines("inside", INSIDE_REJECTED), [16, 16, 21, 21, 33, 34]);
        assert_eq!(lines("named", NAMED_REJECTED), [23, 56]);
        let plain = |text: &str| -> Vec<usize> {
            findings_as(text, Kind::Plain)
                .into_iter()
                .filter(|f| f.rule == "plain")
                .map(|f| f.line)
                .collect()
        };
        // The frame's blocks, imported or reached in a plain crate under any name or path.
        assert_eq!(
            plain(
                "use trustbelt_macros::value_objects as v;\n\
                 v! { TicketId(u64); }\n\
                 mod inner {\n    use ::trustbelt_macros as blocks;\n}\n\
                 extern crate trustbelt_macros as m;\n\
                 fn f() { trustbelt_macros::value_objects! { TicketId(u64); } }\n\
                 fn g() { vec![trustbelt_macros::value_objects!(TicketId(u64))]; }\n"
            ),
            [1, 4, 6, 7, 8]
        );
        assert_eq!(lines("reached", REACHED_REJECTED), [17]);
        assert_eq!(
            lines("reached", DESK_UNREACHED),
            [17, 34, 71, 87, 106, 139, 156]
        );
        assert_eq!(lines("parts", PARTS_REJECTED), [18, 55]);
        assert_eq!(lines("known", KNOWN_REJECTED), [69, 81]);
    }

    /// A row of `policies` that issues something is shown by a scenario that ends in `then` and
    /// names its event in `events`; a scenario that ends in a rejection shows nothing, a row of
    /// `nothing` needs none, and the finding stands at the row with the scenario to write. A
    /// scenario that does not parse, which `unparsed` reports, names nothing, and no row is
    /// reported for want of it.
    #[test]
    fn a_row_that_issues_something_is_shown_by_a_scenario() {
        let reached = |text: &str| -> Vec<(usize, String)> {
            findings_in(text)
                .into_iter()
                .filter(|f| f.rule == "reached")
                .map(|f| (f.line, f.message))
                .collect()
        };
        let line_of = |text: &str, needle: &str| {
            text.lines()
                .position(|line| line.contains(needle))
                .map(|at| at + 1)
                .expect("the line")
        };
        assert_eq!(reached(DESK_REACHED), []);
        let ending = "        then:     Desk { tickets: { TicketId(7) => Ticket::Open } },\n        \
                      events:   [Ticket(TicketId(7)): Close::Closed, Ticket(TicketId(7)): \
                      Reopen::Reopened],\n        outside:  [TellAgent(TicketId(7))],\n        \
                      reply:    Done,\n";
        assert_eq!(DESK_REACHED.matches(ending).count(), 1);
        // A scenario that ends in a rejection: its chain is not carried out, and it shows no row.
        let rejected = DESK_REACHED.replace(ending, "        rejected: ChainRejected,\n");
        let found = reached(&rejected);
        assert_eq!(
            found.iter().map(|(line, _)| *line).collect::<Vec<_>>(),
            [
                line_of(&rejected, "Close::Closed => now Reopen(id);"),
                line_of(&rejected, "Reopen::Reopened => outside TellAgent(id);"),
            ],
            "{found:#?}"
        );
        for (message, said) in found.iter().map(|(_, m)| m).zip([
            [
                "no scenario shows what the row `Close::Closed` of `Ticket` issues (`now \
                 Reopen(..) { .. }`)",
                "has `Ticket(..): Close::Closed` in its `events`",
                "when:    <actor> sends Close(<key>) { .. },",
                "events:  [.., Ticket(<key>): Close::Closed, ..],",
                "outside: [..],",
            ],
            [
                "no scenario shows what the row `Reopen::Reopened` of `Ticket` issues (`outside \
                 TellAgent(..)`)",
                "has `Ticket(..): Reopen::Reopened` in its `events`",
                "when:    <actor> sends <an external command whose chain issues Reopen>(<key>) { \
                 .. },",
                "events:  [.., Ticket(<key>): Reopen::Reopened, ..],",
                "outside: [.., TellAgent(..), ..],",
            ],
        ]) {
            for part in said {
                assert!(message.contains(part), "{part}\n in\n{message}");
            }
        }
        // A row of `nothing` issues nothing, so no scenario need show it.
        let quiet = DESK_REACHED
            .replace(
                "Reopen::Reopened => outside TellAgent(id);",
                "Reopen::Reopened => nothing;",
            )
            .replace(", Ticket(TicketId(7)): Reopen::Reopened]", "]");
        assert_ne!(quiet, DESK_REACHED);
        let only_closed = quiet.replace(
            "events:   [Ticket(TicketId(7)): Close::Closed]",
            "events:   []",
        );
        assert_eq!(reached(&quiet), []);
        assert_eq!(
            reached(&only_closed)
                .iter()
                .map(|(line, _)| *line)
                .collect::<Vec<_>>(),
            [line_of(&only_closed, "Close::Closed => now Reopen(id);")]
        );
        // A scenario that does not parse names nothing; `unparsed` reports it, and no row is
        // reported for want of it.
        let unread = rejected.replace("        rejected: ChainRejected,\n", "");
        assert_eq!(reached(&unread), []);
        assert!(
            findings_in(&unread).iter().any(|f| f.rule == "unparsed"),
            "the scenario does not parse"
        );
    }

    /// A context written in parts is reached as the same context in one block: the rejected case
    /// of `reached`, its context declared in `src/lib.rs` and its internal command and its
    /// policies in a part in `src/dispute.rs`, gives the same findings, those of the command and
    /// of the row no scenario shows now in the part's file.
    #[test]
    fn a_context_in_parts_is_reached_as_in_one_block() {
        let one_block = DESK_UNREACHED.to_string();
        let command = "        internal Dispute(id) on tickets;\n";
        let policies = "    policies {\n        Ticket(id) {\n            Close::Closed => outside TellAgent(id);\n            Dispute::Disputed => outside TellAgent(id);\n            Escalate::Escalated => nothing;\n        }\n    }\n";
        assert!(one_block.contains(command));
        assert!(one_block.contains(policies));
        let declaring = one_block
            .replace(command, "")
            .replace(policies, "")
            .replace(
                "    actors {",
                "    parts: crate::dispute::disputes,\n\n    actors {",
            );
        let part = format!(
            "use trustbelt_macros::bounded_context;\n\nbounded_context! {{\n    /// What the desk \
             does with a dispute.\n    part disputes of Desk;\n\n    commands {{\n{command}    }}\n\n\
             {policies}}}\n"
        );
        let shown = |found: Vec<Finding>| -> Vec<(String, usize, String)> {
            found
                .into_iter()
                .map(|f| {
                    assert_eq!(f.rule, "reached", "{f}");
                    (f.path.display().to_string(), f.line, f.message)
                })
                .collect()
        };
        let mut whole = shown(findings_in(&one_block));
        let mut parts = shown(findings_in_files(&[
            (PathBuf::from("src/lib.rs"), declaring),
            (PathBuf::from("src/dispute.rs"), part),
        ]));
        whole.sort_by(|a, b| a.2.cmp(&b.2));
        parts.sort_by(|a, b| a.2.cmp(&b.2));
        assert_eq!(whole.len(), 7, "{whole:#?}");
        assert_eq!(parts.len(), whole.len(), "{parts:#?}");
        for ((path, line, message), (_, line_in_one, said)) in parts.iter().zip(&whole) {
            assert_eq!(message, said);
            if message.contains("the internal command `Dispute`") {
                assert_eq!((path.as_str(), *line), ("src/dispute.rs", 8));
            } else if message.contains("the row `Dispute::Disputed`") {
                assert_eq!((path.as_str(), *line), ("src/dispute.rs", 14));
            } else {
                assert_eq!((path.as_str(), line), ("src/lib.rs", line_in_one));
            }
        }
    }

    /// Each mistake of a context in parts is a finding of `parts` that says what to write: a
    /// part `parts` names and no file holds, or that stands in another module than its path; a
    /// part `parts` does not name, of a context the crate does not declare, or of a crate that
    /// declares none; two parts of one name. A context gathered from parts that stand where their
    /// paths say has none.
    #[test]
    fn each_mistake_of_the_parts_of_a_context_is_found_with_what_to_write() {
        let declaring = |parts: &str| {
            let parts = if parts.is_empty() {
                String::new()
            } else {
                format!("    parts: {parts}\n\n")
            };
            format!(
                "use trustbelt_macros::bounded_context;\n\nbounded_context! {{\n    /// The desk.\n    \
                 Desk {{\n        tickets: Ticket by TicketId,\n    }}\n\n{parts}    \
                 actors {{\n        /// A customer.\n        Customer,\n    }}\n\n    \
                 commands: none,\n    requests: none,\n    waiting: none,\n    \
                 policies: none,\n    invariants: none,\n}}\n"
            )
        };
        let part = |name: &str, of: &str| {
            format!(
                "use trustbelt_macros::bounded_context;\n\nbounded_context! {{\n    /// A part.\n    \
                 part {name} of {of};\n}}\n"
            )
        };
        let found = |files: &[(&str, String)]| -> Vec<(String, usize, String)> {
            let files: Vec<(PathBuf, String)> = files
                .iter()
                .map(|(path, text)| (PathBuf::from(path), text.clone()))
                .collect();
            findings_in_files(&files)
                .into_iter()
                .filter(|f| f.rule == "parts")
                .map(|f| (f.path.display().to_string(), f.line, f.message))
                .collect()
        };
        // Where every part stands where its path says, nothing.
        assert_eq!(
            found(&[
                (
                    "src/lib.rs",
                    declaring("crate::reply::replies, crate::note::notes,")
                ),
                ("src/reply.rs", part("replies", "Desk")),
                ("src/note.rs", part("notes", "Desk")),
            ]),
            []
        );
        // A part no file holds, and a part in another module than its path names.
        let said = found(&[
            (
                "src/lib.rs",
                declaring("crate::reply::replies, crate::note::notes,"),
            ),
            ("src/answer.rs", part("replies", "Desk")),
        ]);
        assert_eq!(said.len(), 2, "{said:#?}");
        assert_eq!((said[0].0.as_str(), said[0].1), ("src/lib.rs", 9));
        assert!(
            said[0].2.starts_with(
                "`parts` of `Desk` names the part `replies` at `crate::reply::replies`, and `part \
                 replies of Desk;` stands in src/answer.rs, the module `crate::answer`"
            ) && said[0].2.ends_with("write `crate::answer::replies`"),
            "{}",
            said[0].2
        );
        assert!(
            said[1].2.starts_with(
                "`parts` of `Desk` names the part `notes` (`crate::note::notes`), and no block of \
                 the crate is `part notes of Desk;`"
            ) && said[1]
                .2
                .contains("part notes of Desk;\n\n        commands {"),
            "{}",
            said[1].2
        );
        // A part `parts` does not name, one of another context, and two of one name.
        let said = found(&[
            ("src/lib.rs", declaring("")),
            ("src/reply.rs", part("replies", "Desk")),
            ("src/room.rs", part("rooms", "Office")),
            ("src/again.rs", part("replies", "Desk")),
        ]);
        let messages: Vec<(&str, usize, &str)> = said
            .iter()
            .map(|(path, line, message)| (path.as_str(), *line, &message[..40.min(message.len())]))
            .collect();
        assert_eq!(
            messages,
            [
                (
                    "src/again.rs",
                    5,
                    "`parts` of `Desk` does not name the part"
                ),
                (
                    "src/again.rs",
                    5,
                    "two parts of `Desk` are named `replies` "
                ),
                (
                    "src/reply.rs",
                    5,
                    "`parts` of `Desk` does not name the part"
                ),
                ("src/room.rs", 5, "the part `rooms` is of `Office`, and the"),
            ],
            "{said:#?}"
        );
        assert!(
            said[1].2.contains("(the other at src/reply.rs:5)"),
            "{}",
            said[1].2
        );
        assert!(
            said[2]
                .2
                .contains("add its path to `parts`, `parts: crate::reply::replies,`, or delete"),
            "{}",
            said[2].2
        );
        assert!(
            said[3]
                .2
                .ends_with("write `part rooms of Desk;`, and name it in `parts` of `Desk`"),
            "{}",
            said[3].2
        );
        // A part of a crate that declares no context.
        let said = found(&[("src/lib.rs", part("replies", "Desk"))]);
        assert!(
            said.iter().any(|(_, line, message)| *line == 5
                && message.starts_with("the crate has no `bounded_context!` that declares `Desk`")),
            "{said:#?}"
        );
    }

    /// Where a scenario starts: `after` names a scenario of the crate that ends in `then` and
    /// starts from a context reached, a chain of `after` does not come back to where it started,
    /// and an example does not start from a context supposed, sends the command it is named for,
    /// ends in `then` and gives an event; each refused at its line, by `named`, with what to
    /// write.
    #[test]
    fn a_scenario_starts_after_one_that_ends_in_then_and_an_example_from_a_context_reached() {
        let named = |text: &str| -> Vec<(usize, String)> {
            findings_in(text)
                .into_iter()
                .filter(|f| f.rule == "named")
                .map(|f| (f.line, f.message))
                .collect()
        };
        let line_of = |text: &str, written: &str| -> usize {
            text.lines()
                .position(|line| line.contains(written))
                .map_or(0, |at| at + 1)
        };
        assert_eq!(named(DESK_NAMED), []);
        let raised = "        given:    initial,\n        when:     Customer sends Raise";
        let reopened = "        given:    after a_ticket_is_raised,";
        assert_eq!(DESK_NAMED.matches(raised).count(), 1);
        assert_eq!(DESK_NAMED.matches(reopened).count(), 1);

        let lost = DESK_NAMED.replace(reopened, "        given:    after a_ticket_is_lost,");
        let said = named(&lost);
        assert_eq!(said.len(), 1, "{said:#?}");
        assert_eq!(said[0].0, line_of(&lost, "after a_ticket_is_lost"));
        assert!(
            said[0].1.starts_with(
                "`a_closed_ticket_is_reopened` starts `after a_ticket_is_lost`, which no \
                 `scenario!` of this crate declares; name the scenario whose ending"
            ),
            "{said:#?}"
        );

        let rejected = DESK_NAMED
            .replace(
                "        then:     Desk { tickets: { TicketId(7) => Ticket::Closed } },\n        events:   [Ticket(TicketId(7)): Raise::Raised],\n        outside:  [],\n        reply:    Done,\n",
                "        rejected: ChainRejected,\n",
            );
        assert_ne!(rejected, DESK_NAMED);
        let said = named(&rejected);
        assert_eq!(said.len(), 2, "{said:#?}");
        assert_eq!(said[0].0, line_of(&rejected, "shown by a_ticket_is_raised"));
        assert!(
            said[0].1.starts_with(
                "`shown by` names `a_ticket_is_raised` for `Raise`, and `a_ticket_is_raised` ends \
                 in a rejection, `untrue` or `unauthorized`, not in `then`, so it does not show \
                 `Raise` carried out; name a scenario in which a permitted actor sends `Raise`"
            ),
            "{said:#?}"
        );
        assert!(
            said[1]
                .1
                .contains("which ends in a rejection, `untrue` or `unauthorized`, not in `then`"),
            "{said:#?}"
        );

        // An example names a scenario of another command, or one in which its command gives no
        // event: the frame's `example_is_carried` would fail bare in the frame.
        let crossed = DESK_NAMED.replace(
            "            shown by a_closed_ticket_is_reopened;",
            "            shown by a_ticket_is_raised;",
        );
        assert_ne!(crossed, DESK_NAMED);
        let said = named(&crossed);
        assert_eq!(said.len(), 1, "{said:#?}");
        assert_eq!(
            said[0].0,
            line_of(&crossed, "            shown by a_ticket_is_raised;")
        );
        assert_eq!(
            said[0].1,
            format!(
                "`shown by` names `a_ticket_is_raised` for `Reopen`, and `a_ticket_is_raised` \
                 sends `Raise` (`when:`, line {}), so it does not show `Reopen` carried out; name \
                 a scenario whose `when:` sends `Reopen`, `shown by <scenario>`, or name \
                 `a_ticket_is_raised` in the row of `Raise`",
                line_of(&crossed, "Customer sends Raise")
            ),
        );
        let quiet = DESK_NAMED.replace(
            "        events:   [Ticket(TicketId(7)): Raise::Raised],",
            "        events:   [],",
        );
        assert_ne!(quiet, DESK_NAMED);
        let said = named(&quiet);
        assert_eq!(said.len(), 1, "{said:#?}");
        assert_eq!(said[0].0, line_of(&quiet, "shown by a_ticket_is_raised"));
        assert!(
            said[0].1.starts_with(
                "`shown by` names `a_ticket_is_raised` for `Raise`, and `a_ticket_is_raised` ends \
                 in `events: []`: `Raise` decides nothing there"
            ),
            "{said:#?}"
        );

        let cycle = DESK_NAMED.replace(
            raised,
            "        given:    after a_closed_ticket_is_reopened,\n        when:     Customer sends Raise",
        );
        let said = named(&cycle);
        assert_eq!(said.len(), 1, "{said:#?}");
        assert_eq!(
            said[0].0,
            line_of(&cycle, "after a_closed_ticket_is_reopened")
        );
        assert!(
            said[0].1.starts_with(
                "`given: after` comes back to `a_ticket_is_raised`: `a_ticket_is_raised` after \
                 `a_closed_ticket_is_reopened` after `a_ticket_is_raised`;"
            ),
            "{said:#?}"
        );

        let supposed = DESK_NAMED.replace(
            raised,
            "        given:    supposing Desk { tickets: { TicketId(8) => Ticket::Closed }, rest: empty },\n        when:     Customer sends Raise",
        );
        let said = named(&supposed);
        let lines: Vec<usize> = said.iter().map(|(line, _)| *line).collect();
        assert_eq!(
            lines,
            [
                line_of(&supposed, "shown by a_ticket_is_raised"),
                line_of(&supposed, "after a_ticket_is_raised"),
            ],
            "{said:#?}"
        );
        assert!(
            said[1].1.contains("which starts from a context supposed")
                && said[0].1.starts_with(
                    "`shown by` names `a_ticket_is_raised`, which starts from a context supposed"
                ),
            "{said:#?}"
        );
    }

    /// A context supposed after a scenario (`rest: after <scenario>`) names a scenario of the
    /// crate that ends in `then` and starts from a context reached, since its ending is proved
    /// reached and so steady; each mistake is said at the scenario named, with what to write.
    #[test]
    fn a_context_supposed_after_a_scenario_names_one_that_ends_in_then_and_is_reached() {
        let named = |text: &str| -> Vec<(usize, String)> {
            findings_in(text)
                .into_iter()
                .filter(|f| f.rule == "named")
                .map(|f| (f.line, f.message))
                .collect()
        };
        let line_of = |text: &str, written: &str| -> usize {
            text.lines()
                .position(|line| line.contains(written))
                .map_or(0, |at| at + 1)
        };
        // A scenario of its own, which no `shown by` names.
        let supposing = |after: &str| {
            format!(
                "{DESK_NAMED}\nscenario! {{\n    /// A closed ticket, supposed.\n    a_supposed_ticket {{\n        given:    supposing Desk {{ tickets: {{ TicketId(8) => Ticket::Closed }}, rest: after {after} }},\n        when:     Customer sends Reopen(TicketId(8)),\n        rejected: ChainRejected,\n    }}\n}}\n"
            )
        };
        assert_eq!(named(&supposing("a_ticket_is_raised")), []);
        let lost = supposing("a_ticket_is_lost");
        let found = named(&lost);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!(found[0].0, line_of(&lost, "rest: after a_ticket_is_lost"));
        assert!(
            found[0].1.contains(
                "supposes a context `rest: after a_ticket_is_lost`, and no `scenario!` of this \
                 crate declares `a_ticket_is_lost`"
            ),
            "{found:#?}"
        );
        // After a scenario that ends in a rejection.
        let rejected = supposing("a_ticket_is_raised").replace(
            "        then:     Desk { tickets: { TicketId(7) => Ticket::Closed } },\n        events:   [Ticket(TicketId(7)): Raise::Raised],\n        outside:  [],\n        reply:    Done,\n",
            "        rejected: ChainRejected,\n",
        );
        assert!(
            named(&rejected).iter().any(|(line, message)| *line
                == line_of(&rejected, "rest: after a_ticket_is_raised")
                && message.contains(
                    "which ends in a rejection, `untrue` or `unauthorized`, not in `then`"
                )),
            "{:#?}",
            named(&rejected)
        );
    }

    /// `@gathered`, the form the blocks write to carry the parts of a context to the block that
    /// declares it, is refused by `blocks` when an author writes it; when no part is left to
    /// visit it is the whole context, which the compiler expands, so it is read as what it
    /// becomes too.
    #[test]
    fn gathered_written_by_hand_is_refused_and_read() {
        let gathered = DESK_NAMED
            .replace(
                "bounded_context! {\n",
                "bounded_context! {\n    @gathered [] {\n",
            )
            .replace(
                "            refuses { tickets: { TicketId::FIRST => Ticket::Open } },\n    }\n}\n",
                "            refuses { tickets: { TicketId::FIRST => Ticket::Open } },\n    }\n    }\n}\n",
            );
        let found: Vec<(&str, usize)> = findings_in(&gathered)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(found, [("blocks", 12)], "{:#?}", findings_in(&gathered));
        let finding = &findings_in(&gathered)[0];
        assert!(
            finding
                .message
                .starts_with("`@gathered [..] { .. }` is the form the blocks write")
                && finding.message.contains("part loans of Lender;"),
            "{}",
            finding.message
        );
        let assumed = gathered.replace(
            "    invariants {\n",
            "    invariants {\n        /// Nothing.\n        assumed: { assume(false); true }\n            refuses { tickets: {} },\n",
        );
        let found: Vec<(&str, usize)> = findings_in(&assumed)
            .iter()
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [("blocks", 12), ("escapes", 49)],
            "{:#?}",
            findings_in(&assumed)
        );
    }

    /// A state an arrow leads to only from itself is reached from nowhere: `reached` follows the
    /// arrows from the state `initial` builds.
    #[test]
    fn a_state_reached_only_from_itself_is_not_reached() {
        let text = DESK_REACHED
            .replace("        Closed,\n    }\n    handles", "        Closed,\n        Lost,\n    }\n    handles")
            .replace("        Closed => Open | itself,\n", "        Closed => Open | itself,\n        Lost => itself,\n")
            .replace("        Reopened: Closed => Open,\n", "        Reopened: Closed => Open,\n        Relost: Lost => Lost,\n")
            .replace("        Closed => Reopened,\n", "        Closed => Reopened,\n        Lost => Relost,\n")
            .replace("        Closed => nothing,\n", "        Closed | Lost => nothing,\n")
            .replace("        Open => nothing,\n", "        Open => nothing,\n        Lost => nothing,\n")
            .replace("        Reopened: given Closed, when Reopen;\n", "        Reopened: given Closed, when Reopen;\n        Relost: given Lost, when Reopen;\n")
            .replace("            Reopen::Reopened => outside TellAgent(id);\n", "            Reopen::Reopened => outside TellAgent(id);\n            Reopen::Relost => nothing;\n");
        let found: Vec<Finding> = findings_in(&text)
            .into_iter()
            .filter(|f| f.rule == "reached")
            .collect();
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!(found[0].line, 16);
        assert!(
            found[0]
                .message
                .contains("the arrows that lead to `Lost` start only at states that `initial`"),
            "{}",
            found[0].message
        );
    }

    /// The rule `unstated` refuses each thing the frame assumes and Verus cannot state, one
    /// finding for each, in its rejected case; and each change of the accepted case that breaks
    /// one of them alone is refused for that one.
    #[test]
    fn the_rejected_case_of_unstated_is_refused_for_each_reason() -> Result<()> {
        let said = |text: &str| -> Result<Vec<(usize, String)>> {
            let file = verus_syn::parse_file(text)?;
            Ok(crate::blocks::unstated(&file))
        };
        let found = said(UNSTATED_REJECTED)?;
        let shown: Vec<String> = found.iter().map(|(l, m)| format!("{l}: {m}")).collect();
        let reasons = [
            (
                16,
                "`type Error` of this `Decider` is neither the frame's `NoError`",
            ),
            (
                20,
                "`PackKind` is not one variant for each event of `PackEvent`",
            ),
            (
                22,
                "`kind` does not give each event of `PackEvent` the kind of its own name",
            ),
            (
                38,
                "`along` does not hold the arrow `PackedFromHeld` to start from `Held`",
            ),
        ];
        assert_eq!(found.len(), reasons.len(), "{shown:#?}");
        for ((line, message), (at, says)) in found.iter().zip(reasons) {
            assert!(*line == at && message.starts_with(says), "{shown:#?}");
        }
        assert_eq!(said(UNSTATED_ACCEPTED)?, Vec::new());
        // One thing broken at a time, in the accepted case.
        let broken = [
            // An event with no kind, and a kind of no event.
            (
                "pub enum PackKind { Packed, Held }",
                "pub enum PackKind { Packed, Kept }",
                1,
            ),
            // An event given the kind of another.
            (
                "PackEvent::Held => PackKind::Held,",
                "PackEvent::Held => PackKind::Packed,",
                1,
            ),
            // A kind computed, not given by name.
            (
                "PackEvent::Held => PackKind::Held,",
                "PackEvent::Held => if true { PackKind::Held } else { PackKind::Packed },",
                1,
            ),
            // An arrow that carries something, drawn from `arbitrary()` or not.
            (
                "pub enum PackArrow { PackedFromPaid, PackedFromHeld, Held }",
                "pub enum PackArrow { PackedFromPaid, PackedFromHeld(u8), Held }",
                1,
            ),
            // An arrow of another kind than it is named for.
            (
                "PackArrow::Held => PackKind::Held,",
                "PackArrow::Held => PackKind::Packed,",
                1,
            ),
            // An arrow named for its kind alone beside another of the same kind.
            (
                "PackArrow::PackedFromHeld => PackKind::Packed,",
                "PackArrow::PackedFromHeld => PackKind::Packed, PackArrow::Packed => PackKind::Packed,",
                1,
            ),
            // An arrow from a state that does not hold it to start there.
            (
                "PackArrow::PackedFromHeld => (before is Held) && (after is Packed),",
                "PackArrow::PackedFromHeld => true,",
                1,
            ),
            (
                "PackArrow::PackedFromHeld => (before is Held) && (after is Packed),",
                "PackArrow::PackedFromHeld => (before is Held) || (after is Packed),",
                1,
            ),
        ];
        let broken_errors = [
            // A kind of error that carries something.
            (
                "pub enum PackErrorKind { AlreadyPacked, Short }",
                "pub enum PackErrorKind { AlreadyPacked, Short(Parcels) }",
                1,
            ),
            // An error with no kind, and a kind of no error.
            (
                "pub enum PackErrorKind { AlreadyPacked, Short }",
                "pub enum PackErrorKind { AlreadyPacked, Late }",
                1,
            ),
            // One kind for every error: one example would stand for all.
            (
                "PackError::Short { .. } => PackErrorKind::Short,",
                "PackError::Short { .. } => PackErrorKind::AlreadyPacked,",
                1,
            ),
            // A kind computed, not given by name.
            (
                "PackError::Short { .. } => PackErrorKind::Short,",
                "PackError::Short { missing } => if true { PackErrorKind::Short } else { PackErrorKind::AlreadyPacked },",
                1,
            ),
            // The error as its own kind: one example for each value it can carry.
            (
                "type ErrorKind = PackErrorKind;",
                "type ErrorKind = PackError;",
                2,
            ),
            // A kind of error the frame's, for an error of the block.
            (
                "type ErrorKind = PackErrorKind;",
                "type ErrorKind = ::trustbelt_domain::decider::NoError;",
                1,
            ),
            // The frame's error with a kind of the block.
            (
                "type Error = PackError;",
                "type Error = ::trustbelt_domain::decider::NoError;",
                1,
            ),
            // An error that is no enum of the block.
            ("type Error = PackError;", "type Error = Parcels;", 1),
        ];
        for (from, to, count) in broken.into_iter().chain(broken_errors) {
            assert!(UNSTATED_ACCEPTED.contains(from), "{from}");
            let found = said(&UNSTATED_ACCEPTED.replace(from, to))?;
            assert_eq!(found.len(), count, "{to}: {found:#?}");
        }
        // A kind of no arrow: the event `Held` has a kind and its arrow is gone.
        let mut no_arrow = UNSTATED_ACCEPTED.to_string();
        for (from, to) in [
            (
                "pub enum PackArrow { PackedFromPaid, PackedFromHeld, Held }",
                "pub enum PackArrow { PackedFromPaid, PackedFromHeld }",
            ),
            ("PackArrow::Held => PackKind::Held,", ""),
            (
                "PackArrow::Held => (before is Paid) && (after is Held),",
                "",
            ),
        ] {
            assert!(no_arrow.contains(from), "{from}");
            no_arrow = no_arrow.replace(from, to);
        }
        let found = said(&no_arrow)?;
        assert!(
            matches!(found.as_slice(), [(_, message)]
                if message.starts_with("`Held` of `PackKind` is the kind of no arrow of `PackArrow`")),
            "{found:#?}"
        );
        Ok(())
    }

    /// The aggregate an external command `meets`, where a scenario reads the error it names, is
    /// held to the arm of `step` that decides the command: the same table, the aggregate's
    /// `initial()` under a free key for a command that creates one, and the aggregate alone for a
    /// command on one. Each way of breaking it alone
    /// is one finding of `unstated`, among them the one the frame's `Meets` does not refuse: an
    /// aggregate made up where none is stored, in which the command may always be rejected.
    #[test]
    fn the_aggregate_a_command_meets_is_the_aggregate_step_decides_it_in() -> Result<()> {
        let accepted = r#"::vstd::prelude::verus! {
    pub enum External { Open(DeskId, Open), Reopen(TicketId, Reopen), Count(Count) }

    pub enum ExternalKind { Open, Reopen, Count }

    impl ::trustbelt_domain::context::Meets<Count> for Desk {
        type Key = ();

        open spec fn routed(_key: (), command: Count) -> External { External::Count(command) }

        open spec fn meets(self, _key: ()) -> Option<Tally> {
            Some(self.tally)
        }

        proof fn step_decides_on_what_it_meets(self, _key: (), command: Count) {
        }
    }

    impl ::trustbelt_domain::context::Meets<Open> for Desk {
        type Key = DeskId;

        open spec fn routed(id: DeskId, command: Open) -> External { External::Open(id, command) }

        open spec fn meets(self, id: DeskId) -> Option<Room> {
            ::trustbelt_domain::context::free_in(self.rooms, id)
        }

        proof fn step_decides_on_what_it_meets(self, id: DeskId, command: Open) {
        }
    }

    impl ::trustbelt_domain::context::Meets<Reopen> for Desk {
        type Key = TicketId;

        open spec fn routed(id: TicketId, command: Reopen) -> External { External::Reopen(id, command) }

        open spec fn meets(self, id: TicketId) -> Option<Ticket> {
            ::trustbelt_domain::context::held_in(self.tickets, id)
        }

        proof fn step_decides_on_what_it_meets(self, id: TicketId, command: Reopen) {
        }
    }

    impl ::trustbelt_domain::context::BoundedContext for Desk {
        type External = External;

        type ExternalKind = ExternalKind;

        open spec fn external_kind(routed: External) -> ExternalKind {
            match routed {
                External::Open(_, _) => ExternalKind::Open,
                External::Reopen(_, _) => ExternalKind::Reopen,
                External::Count(..) => ExternalKind::Count,
            }
        }

        open spec fn step(self, routed: ::trustbelt_domain::context::Routed<External, Internal>) -> Result<(Self, Option<DomainEvent>), Rejection> {
            match routed {
                ::trustbelt_domain::context::Routed::External(External::Open(id, command)) => match ::trustbelt_domain::context::created_in::<DeskId, Open, DomainEvent>(self.rooms, id, command) {
                    Some((rooms, happened)) => Ok((Desk { rooms, ..self }, happened)),
                    None => Err(match ::trustbelt_domain::context::refused_creating::<DeskId, Open>(self.rooms, id, command) { ::trustbelt_domain::table::NotHandled::Unknown => Rejection::NotFound, ::trustbelt_domain::table::NotHandled::Taken => Rejection::AlreadyExists, ::trustbelt_domain::table::NotHandled::Rejected(error) => Rejection::Open(error), }),
                },
                ::trustbelt_domain::context::Routed::External(External::Reopen(id, command)) => match ::trustbelt_domain::context::handled_in::<TicketId, Reopen, DomainEvent>(self.tickets, id, command) {
                    Some((tickets, happened)) => Ok((Desk { tickets, ..self }, happened)),
                    None => Err(match ::trustbelt_domain::context::refused_in::<TicketId, Reopen>(self.tickets, id, command) { ::trustbelt_domain::table::NotHandled::Unknown => Rejection::NotFound, ::trustbelt_domain::table::NotHandled::Taken => Rejection::AlreadyExists, ::trustbelt_domain::table::NotHandled::Rejected(error) => Rejection::Reopen(error), }),
                },
                ::trustbelt_domain::context::Routed::External(External::Count(command)) => match ::trustbelt_domain::context::handled_alone::<Count, DomainEvent>(self.tally, command) {
                    Some((tally, happened)) => Ok((Desk { tally, ..self }, happened)),
                    None => Err(Rejection::Count(::trustbelt_domain::context::refused_alone::<Count>(self.tally, command))),
                },
            }
        }
    }
}
"#;
        let said = |text: &str| -> Result<Vec<(usize, String)>> {
            let file = verus_syn::parse_file(text)?;
            Ok(crate::blocks::unstated(&file))
        };
        assert_eq!(said(accepted)?, Vec::new());
        let broken = [
            // Another table than the command's.
            (
                "::trustbelt_domain::context::held_in(self.tickets, id)",
                "::trustbelt_domain::context::held_in(self.rooms, id)",
                "`Meets<Reopen>::meets` is not the aggregate `step` decides `Reopen` in",
            ),
            // The aggregate under another key.
            (
                "::trustbelt_domain::context::held_in(self.tickets, id)",
                "::trustbelt_domain::context::held_in(self.tickets, TicketId(7))",
                "`Meets<Reopen>::meets` is not the aggregate `step` decides `Reopen` in",
            ),
            // An aggregate made up where none is stored, which the frame's `Meets` accepts for a
            // command its aggregate's `initial()` always rejects.
            (
                "::trustbelt_domain::context::held_in(self.tickets, id)",
                "if self.tickets.contains_key(id) { Some(self.tickets[id]) } else { Some(<Ticket as ::trustbelt_domain::aggregate::Aggregate>::initial()) }",
                "`Meets<Reopen>::meets` is not the aggregate `step` decides `Reopen` in",
            ),
            // An aggregate that is there, for a command that creates one.
            (
                "::trustbelt_domain::context::free_in(self.rooms, id)",
                "::trustbelt_domain::context::held_in(self.rooms, id)",
                "`Meets<Open>::meets` is not the aggregate `step` decides `Open` in",
            ),
            // An aggregate made up, not the aggregate's own `initial()`.
            (
                "::trustbelt_domain::context::free_in(self.rooms, id)",
                "Some(Room::Closed)",
                "`Meets<Open>::meets` is not the aggregate `step` decides `Open` in",
            ),
            // A function of another crate of the same name.
            (
                "::trustbelt_domain::context::free_in(self.rooms, id)",
                "other::free_in(self.rooms, id)",
                "`Meets<Open>::meets` is not the aggregate `step` decides `Open` in",
            ),
            // Another aggregate alone than the command's.
            (
                "Some(self.tally)",
                "Some(self.ledger)",
                "`Meets<Count>::meets` is not the aggregate `step` decides `Count` in",
            ),
            // An aggregate alone that is said not to be there.
            (
                "open spec fn meets(self, _key: ()) -> Option<Tally> {\n            Some(self.tally)",
                "open spec fn meets(self, _key: ()) -> Option<Tally> {\n            None",
                "`Meets<Count>::meets` is not the aggregate `step` decides `Count` in",
            ),
            // A command that `step` does not decide in a table.
            (
                "External::Reopen(id, command)) => match ::trustbelt_domain::context::handled_in::<TicketId, Reopen, DomainEvent>(self.tickets, id, command)",
                "External::Reopen(id, command)) => match ::trustbelt_domain::context::handled_in::<TicketId, Reopen, DomainEvent>(self.closed, id, command)",
                "`Meets<Reopen>::meets` is not the aggregate `step` decides `Reopen` in",
            ),
        ];
        for (from, to, says) in broken {
            assert!(accepted.contains(from), "{from}");
            let found = said(&accepted.replace(from, to))?;
            assert!(
                found.len() == 1 && found[0].1.starts_with(says),
                "{to}: {found:#?}"
            );
        }
        // The `meets` of another bounded context is held to that context's `step`, not this one's.
        let other = accepted
            .replace(
                "impl ::trustbelt_domain::context::Meets<Reopen> for Desk {",
                "impl ::trustbelt_domain::context::Meets<Reopen> for Office {",
            )
            .replace("Some(self.tickets[id])", "Some(self.tickets[TicketId(7)])");
        assert_eq!(said(&other)?, Vec::new());
        Ok(())
    }

    /// The shape of the scenario `reached` asks for a row of an aggregate alone writes the command
    /// without a key: an external command an actor sends to it, `Adjust { .. }`, and its event
    /// under no key, `Book: Adjust::CapitalPaidIn`.
    #[test]
    fn a_row_of_an_aggregate_alone_asks_for_a_scenario_without_a_key() {
        let name = |text: &str| proc_macro2::Ident::new(text, proc_macro2::Span::call_site());
        let row = trustbelt_dsl::PolicyRowShape {
            aggregate: name("Book"),
            key: None,
            command: name("Adjust"),
            event: name("CapitalPaidIn"),
            issues: vec!["outside TellOwners(..)".to_string()],
        };
        let message = super::unshown_row(&row, false);
        for part in [
            "when:    <actor> sends Adjust { .. },",
            "events:  [.., Book: Adjust::CapitalPaidIn, ..],",
            "outside: [.., TellOwners(..), ..],",
        ] {
            assert!(message.contains(part), "`{part}` is not in: {message}");
        }
    }

    /// The grammar example, written in the blocks alone, has no finding of any rule, read as
    /// written and as each block becomes.
    #[test]
    fn the_grammar_example_written_in_blocks_is_read_clean() -> Result<()> {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/grammar/domain/src/lib.rs");
        let text = std::fs::read_to_string(&path).with_context(|| {
            format!("this test reads the grammar example at {}", path.display())
        })?;
        assert_eq!(findings_in(&text), Vec::<Finding>::new());
        Ok(())
    }

    /// The lender, written in the blocks in several files, has no finding of any rule, its files
    /// read together as written and as each block becomes: the lemmas of `invariants.rs` used from
    /// `context.rs` by `broadcast use` and from the proofs beside the parts by name, those proofs
    /// named in the parts' `proofs`, and the scenarios of `scenarios.rs` named in `examples`.
    #[test]
    fn the_lender_written_in_blocks_in_several_files_is_read_clean() -> Result<()> {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/lender/domain/src");
        let mut paths = Vec::new();
        let mut directories = vec![source.clone()];
        while let Some(directory) = directories.pop() {
            for entry in std::fs::read_dir(&directory)
                .with_context(|| format!("this test reads the lender at {}", directory.display()))?
            {
                let path = entry?.path();
                if path.is_dir() {
                    directories.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    paths.push(path);
                }
            }
        }
        paths.sort();
        assert!(paths.len() > 10, "the lender is written in several files");
        let mut files = Vec::new();
        for path in &paths {
            let text = std::fs::read_to_string(path)?;
            let shown = Path::new("src").join(path.strip_prefix(&source)?);
            files.push((shown, text));
        }
        let found = findings_in_files(&files);
        assert_eq!(found, Vec::<Finding>::new());
        // The lender's context is written in parts, and read gathered.
        let written: Vec<(&Path, &str)> = files
            .iter()
            .map(|(path, text)| (path.as_path(), text.as_str()))
            .collect();
        let gathered = crate::parts::gatherings(&written);
        assert_eq!(gathered.len(), 1);
        let pieces: Vec<String> = gathered[0]
            .pieces
            .iter()
            .map(|piece| piece.path.display().to_string())
            .collect();
        assert_eq!(
            pieces,
            [
                "src/context.rs",
                "src/person.rs",
                "src/application/context.rs",
                "src/loan/context.rs",
                "src/ledger.rs"
            ]
        );
        Ok(())
    }

    /// The lender's files, each `(path under src/, text)`, in order of their paths.
    fn lender_files() -> Result<Vec<(PathBuf, String)>> {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/lender/domain/src");
        let mut paths = Vec::new();
        let mut directories = vec![source.clone()];
        while let Some(directory) = directories.pop() {
            for entry in std::fs::read_dir(&directory)
                .with_context(|| format!("this test reads the lender at {}", directory.display()))?
            {
                let path = entry?.path();
                if path.is_dir() {
                    directories.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    paths.push(path);
                }
            }
        }
        paths.sort();
        let mut files = Vec::new();
        for path in &paths {
            let text = std::fs::read_to_string(path)?;
            files.push((Path::new("src").join(path.strip_prefix(&source)?), text));
        }
        Ok(files)
    }

    /// The lender's files with `from` replaced by `to` in the file at `path`, which holds it once.
    fn lender_changed(path: &str, from: &str, to: &str) -> Result<Vec<(PathBuf, String)>> {
        let mut files = lender_files()?;
        let file = files
            .iter_mut()
            .find(|(p, _)| p == Path::new(path))
            .with_context(|| format!("the lender has no {path}"))?;
        assert_eq!(file.1.matches(from).count(), 1, "{path}: {from}");
        file.1 = file.1.replacen(from, to, 1);
        Ok(files)
    }

    /// The lender's helper formulas as `named` reads them: each is called by an invariant,
    /// directly or through another helper (`accepted_for` only through `accepted`), and has a doc
    /// comment, so none is refused. Without its doc comment, a helper called only through another
    /// is refused, with what to write; a helper nothing calls and no proof uses is refused; one
    /// only a named proof uses is not, and is no statement.
    #[test]
    fn a_helper_is_called_by_a_block_or_used_by_a_proof() -> Result<()> {
        let named = |files: &[(PathBuf, String)]| -> Vec<(String, usize, String)> {
            findings_in_files(files)
                .into_iter()
                .filter(|f| f.rule == "named")
                .map(|f| (f.path.display().to_string(), f.line, f.message))
                .collect()
        };
        assert_eq!(named(&lender_files()?), []);

        let doc = "/// Whether the application is accepted by `borrower`, with an offer of exactly \
                   `principal`.\n";
        let files = lender_changed("src/invariants.rs", doc, "")?;
        let line = line_holding(
            &files,
            "src/invariants.rs",
            "pub open spec fn accepted_for(",
        );
        let found = named(&files);
        assert_eq!(found.len(), 1, "{found:#?}");
        let (path, at, message) = &found[0];
        assert_eq!((path.as_str(), *at), ("src/invariants.rs", line));
        assert!(
            message.starts_with("`spec fn accepted_for` is a statement")
                && message.contains("it has no doc comment")
                && message.contains("/// The borrower of a loan that is open"),
            "{message}"
        );

        let alone = "/// What borrowers owe, as the book says";
        let files = lender_changed(
            "src/invariants.rs",
            alone,
            "/// A formula nothing calls.\npub open spec fn nothing_calls(book: Book) -> bool {\n    \
             true\n}\n\n/// A formula only a proof uses: the measure of a loan that the frame's \
             lemma of a sum along the loans takes.\npub open spec fn left_out(loan: Loan) -> int \
             {\n    owed(loan)\n}\n\n/// What borrowers owe, as the book says",
        )?;
        let mut uses = 0;
        let files: Vec<(PathBuf, String)> = files
            .into_iter()
            .map(|(path, text)| {
                let measure = "|loan: Loan| owed(loan),";
                if path == Path::new("src/application/context.rs") {
                    assert_eq!(text.matches(measure).count(), 1, "{}", path.display());
                    uses += 1;
                }
                let text = text.replacen(measure, "|loan: Loan| left_out(loan),", 1);
                (path, text)
            })
            .collect();
        assert_eq!(uses, 1, "the lender has no src/application/context.rs");
        let line = line_holding(
            &files,
            "src/invariants.rs",
            "pub open spec fn nothing_calls(",
        );
        let found = named(&files);
        assert_eq!(found.len(), 1, "{found:#?}");
        let (path, at, message) = &found[0];
        assert_eq!((path.as_str(), *at), ("src/invariants.rs", line));
        assert!(
            message.starts_with("no block calls `spec fn nothing_calls`")
                && message.contains("or delete it"),
            "{message}"
        );
        Ok(())
    }

    /// The reviews' decoys of the lender's `open_borrower`, which the invariant "one open loan
    /// per person" calls. A second formula of that name in another module is refused at its line,
    /// naming the first; so is the code of a formula of it, and a formula named as what the crate
    /// imports from elsewhere. A helper is reached however it is named: through parentheses in an
    /// invariant, and inside `seq![..]` in another helper, so a helper reached so without its doc
    /// comment is refused as a statement.
    /// A lemma an arrow, a command of `handles`, a row of `steps left` or an operation names
    /// after `proved by` is a `proof fn` of the crate, and is used by being named: the grammar
    /// example, which names one in each place, holds `named`; a name no `proof fn` has is found at
    /// its line, and a lemma no block names any more is found unused.
    #[test]
    fn a_lemma_a_block_names_for_an_argument_exists_and_is_used() -> Result<()> {
        let path =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/grammar/domain/src/lib.rs");
        let text = std::fs::read_to_string(path)?;
        let named = |text: &str| -> Vec<Finding> {
            findings_as(text, Kind::Domain)
                .into_iter()
                .filter(|f| f.rule == "named")
                .collect()
        };
        assert!(named(&text).is_empty(), "{:#?}", named(&text));
        for (written, missing) in [
            (
                "fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {",
                "fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_inside {",
            ),
            (
                "proved by lemma_a_rented_bay_fits_the_yard,\n    }",
                "proved by lemma_a_rented_bay_fits_the_yard_well,\n    }",
            ),
        ] {
            assert!(text.contains(written), "{written}");
            let changed = text.replacen(written, missing, 1);
            let found = named(&changed);
            assert!(
                found.iter().any(|f| f.message.contains("which is no `proof fn` written by hand in this crate; write it inside `verus! { .. }` beside the blocks, with the parameters its place gives")),
                "{found:#?}"
            );
        }
        let changed = text.replacen(
            "fn times(self, length: Metres) -> Money proved by lemma_a_rate_times_a_length_stays_within {",
            "fn times(self, length: Metres) -> Money {",
            1,
        );
        let found = named(&changed);
        assert!(
            found.iter().any(|f| f.message.contains(
                "no block names `lemma_a_rate_times_a_length_stays_within`, and no proof a block names uses it"
            )),
            "{found:#?}"
        );
        Ok(())
    }

    #[test]
    fn a_helper_has_one_name_and_is_reached_however_it_is_named() -> Result<()> {
        let named = |files: &[(PathBuf, String)]| -> Vec<(String, usize, String)> {
            findings_in_files(files)
                .into_iter()
                .filter(|f| f.rule == "named")
                .map(|f| (f.path.display().to_string(), f.line, f.message))
                .collect()
        };
        let original = line_holding(
            &lender_files()?,
            "src/invariants.rs",
            "pub open spec fn open_borrower(",
        );
        let decoys = [
            "/// A decoy.\npub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {\n    \
             None\n}\n",
            "/// A decoy.\npub fn open_borrower(loan: Loan) -> (out: int)\n    ensures\n        \
             out == owed(loan),\n{\n    0\n}\n",
        ];
        for decoy in decoys {
            let files = lender_changed(
                "src/context.rs",
                "\n} // verus!",
                &format!("\n{decoy}\n}} // verus!"),
            )?;
            // The files are read in the order of their paths, so the second is the lender's.
            let line = line_holding(&files, "src/context.rs", "fn open_borrower(");
            let found = named(&files);
            assert!(
                found
                    .iter()
                    .any(|(path, at, message)| path == "src/invariants.rs"
                        && *at == original
                        && message.contains(&format!(
                            "open_borrower` is written here, and a function of the same name at \
                         src/context.rs:{line}"
                        ))
                        && message.contains("has a name of its own in the crate")),
                "{found:#?}"
            );
        }
        let files = lender_changed(
            "src/invariants.rs",
            "use vstd::prelude::*;\n",
            "use vstd::prelude::*;\nuse vstd::seq_lib::open_borrower;\n",
        )?;
        let found = named(&files);
        assert!(
            found
                .iter()
                .any(|(path, at, message)| path == "src/invariants.rs"
                    && *at == original + 1
                    && message.contains("`use vstd::seq_lib::open_borrower`")
                    && message.contains("has the name of what the crate imports")),
            "{found:#?}"
        );

        // Called through parentheses, `open_borrower` is still the invariant's, and asked for
        // its doc comment.
        let doc = "/// The borrower of a loan that is open, and `None` for a loan not opened or \
                   closed.\n";
        let files: Vec<(PathBuf, String)> = lender_changed("src/invariants.rs", doc, "")?
            .into_iter()
            .map(|(path, text)| {
                let text = text.replacen(
                    "&& open_borrower(loans.at(a)) is Some",
                    "&& (open_borrower)(loans.at(a)) is Some",
                    1,
                );
                (path, text)
            })
            .collect();
        let found = named(&files);
        assert!(
            found.iter().any(
                |(_, _, message)| message.starts_with("`spec fn open_borrower` is a statement")
            ),
            "{found:#?}"
        );
        // A helper named inside `seq![..]` by another helper is reached through it.
        let files = lender_changed(
            "src/invariants.rs",
            "pub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {\n    match loan {",
            "pub open spec fn open_borrower(loan: Loan) -> Option<PersonId> {\n    \
             seq![borrower_if_open(loan)].first()\n}\n\npub open spec fn borrower_if_open(loan: \
             Loan) -> Option<PersonId> {\n    match loan {",
        )?;
        let found = named(&files);
        assert!(
            found
                .iter()
                .any(|(_, _, message)| message
                    .starts_with("`spec fn borrower_if_open` is a statement")),
            "{found:#?}"
        );
        Ok(())
    }

    /// The line of the first line of `text` that holds `needle`, counted from 1.
    fn line_holding(files: &[(PathBuf, String)], path: &str, needle: &str) -> usize {
        files
            .iter()
            .find(|(p, _)| p == Path::new(path))
            .and_then(|(_, text)| text.lines().position(|line| line.contains(needle)))
            .map_or(0, |at| at + 1)
    }

    /// What the rules that read what a block becomes find in the text of a part is reported in
    /// the part's file, at the line of the text: the context is read once, gathered at its
    /// declaring block, and every file of the gathering stands on lines of its own.
    #[test]
    fn a_finding_in_a_part_is_reported_in_its_file_at_its_line() -> Result<()> {
        let shown = |found: &[Finding]| -> Vec<(&'static str, String, usize, bool)> {
            found
                .iter()
                .map(|f| {
                    (
                        f.rule,
                        f.path.display().to_string(),
                        f.line,
                        f.message
                            .starts_with("your text in `bounded_context!` part `"),
                    )
                })
                .collect()
        };
        // A wildcard arm in the invariants of a part.
        let files = lender_changed(
            "src/person.rs",
            "            Register::Registered => nothing;\n        }\n    }\n",
            "            Register::Registered => nothing;\n        }\n    }\n\n    invariants {\n        /// Nothing.\n        wild: forall |a: PersonId| match people.has(a) {\n            true => true,\n            other => other,\n        }\n            refuses { people: {}, applications: {}, loans: {}, opened: [], book: Book { cash: Turnover { debit: Total(0), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } } },\n    }\n",
        )?;
        let line = line_holding(&files, "src/person.rs", "other => other,");
        let found = findings_in_files(&files);
        assert_eq!(
            shown(&found),
            [("wildcards", "src/person.rs".to_string(), line, true)],
            "{found:#?}"
        );
        assert!(
            found[0]
                .message
                .starts_with("your text in `bounded_context!` part `people` of `Lender` (line 58)"),
            "{}",
            found[0].message
        );
        // `assume` and a condition of the build in the invariants of a part, two files apart.
        let files = lender_changed(
            "src/loan/context.rs",
            "                outside TellBorrower(id, Notice::LoanClosed);\n        }\n    }\n",
            "                outside TellBorrower(id, Notice::LoanClosed);\n        }\n    }\n\n    invariants {\n        /// Nothing.\n        assumed: { assume(false); cfg!(test) }\n            refuses { people: {}, applications: {}, loans: {}, opened: [], book: Book { cash: Turnover { debit: Total(0), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } } },\n    }\n",
        )?;
        let line = line_holding(&files, "src/loan/context.rs", "assume(false)");
        let found = findings_in_files(&files);
        let mut rules: Vec<(&'static str, String, usize, bool)> = shown(&found);
        rules.sort();
        rules.dedup();
        assert_eq!(
            rules,
            [
                ("escapes", "src/loan/context.rs".to_string(), line, true),
                ("hidden", "src/loan/context.rs".to_string(), line, true),
            ],
            "{found:#?}"
        );
        // A part the block refuses only once it is gathered: a command written twice, the second
        // time in a part, is refused at the second.
        let files = lender_changed(
            "src/ledger.rs",
            "        internal Post on book;",
            "        internal Post on book;\n        internal OpenLoan(id) creates loans;",
        )?;
        let line = line_holding(&files, "src/ledger.rs", "internal OpenLoan");
        let found = findings_in_files(&files);
        assert_eq!(
            found
                .iter()
                .map(|f| (f.rule, f.path.display().to_string(), f.line))
                .collect::<Vec<_>>(),
            [("unparsed", "src/ledger.rs".to_string(), line)],
            "{found:#?}"
        );
        assert!(
            found[0].message.starts_with(
                "`bounded_context!` part `book` of `Lender` (line 165), gathered with the other \
                 parts of `Lender`: "
            ),
            "{}",
            found[0].message
        );
        // The rules on the text of a block read a part where it is written: a bare number and a
        // value taken apart in the invariants of a part.
        let files = lender_changed(
            "src/loan/context.rs",
            "                outside TellBorrower(id, Notice::LoanClosed);\n        }\n    }\n",
            "                outside TellBorrower(id, Notice::LoanClosed);\n        }\n    }\n\n    invariants {\n        /// Nothing.\n        counted: forall |id: LoanId| loans.has(id) ==> id.0 > 3\n            refuses { people: {}, applications: {}, loans: {}, opened: [], book: Book { cash: Turnover { debit: Total(0), credit: Total(0) }, receivable: Turnover { debit: Total(0), credit: Total(0) }, capital: Turnover { debit: Total(0), credit: Total(0) } } },\n    }\n",
        )?;
        let line = line_holding(&files, "src/loan/context.rs", "id.0 > 3");
        let found = findings_in_files(&files);
        assert_eq!(
            found
                .iter()
                .map(|f| (f.rule, f.path.display().to_string(), f.line))
                .collect::<Vec<_>>(),
            [
                ("literals", "src/loan/context.rs".to_string(), line),
                ("inside", "src/loan/context.rs".to_string(), line),
            ],
            "{found:#?}"
        );
        // A part refused on its own is one finding, at its own line, and the context is not
        // read gathered until it is fixed.
        let files = lender_changed(
            "src/ledger.rs",
            "\n    policies {\n        Book",
            "\n    requests: none,\n\n    policies {\n        Book",
        )?;
        let found = findings_in_files(&files);
        assert_eq!(
            found
                .iter()
                .map(|f| (f.rule, f.path.display().to_string()))
                .collect::<Vec<_>>(),
            [("unparsed", "src/ledger.rs".to_string())],
            "{found:#?}"
        );
        assert!(
            found[0]
                .message
                .contains("`requests: none` in the part `book` says nothing"),
            "{}",
            found[0].message
        );
        // What a part becomes is the frame's own and is not read; a `macro_rules!` and an item
        // outside `verus!` written by hand beside a part are refused as anywhere.
        let mut files = lender_files()?;
        let file = files
            .iter_mut()
            .find(|(p, _)| p == Path::new("src/loan/context.rs"))
            .context("the lender has src/loan/context.rs")?;
        let line = file.1.lines().count() + 1;
        file.1
            .push_str("macro_rules! carried {\n    () => {};\n}\npub fn outside() {}\n");
        let found = findings_in_files(&files);
        assert_eq!(
            found
                .iter()
                .map(|f| (f.rule, f.path.display().to_string(), f.line))
                .collect::<Vec<_>>(),
            [
                ("blocks", "src/loan/context.rs".to_string(), line),
                ("unverified", "src/loan/context.rs".to_string(), line + 3),
            ],
            "{found:#?}"
        );
        Ok(())
    }

    /// The module a file of a crate is, from its path under `src/`, as `mod` declarations reach
    /// it from `src/lib.rs`: `src/loan/context.rs` is `["loan", "context"]`.
    fn module_of(path: &Path) -> Option<Vec<String>> {
        let inner = path.strip_prefix("src").ok()?;
        let mut module: Vec<String> = inner
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect();
        if module.last().is_some_and(|m| m == "lib" || m == "mod") {
            module.pop();
        }
        Some(module)
    }

    /// The findings of every rule of a domain crate in these files, each `(path under src/,
    /// text)`, read together as `check_crate` reads them.
    pub(super) fn findings_in_files(files: &[(PathBuf, String)]) -> Vec<Finding> {
        let mut scanned = Vec::new();
        for (path, text) in files {
            let mut found = scan(&Source {
                path,
                text,
                kind: Kind::Domain,
            });
            found.facts.module = module_of(path);
            scanned.push(found);
        }
        let facts: Vec<(&Path, &Facts)> = files
            .iter()
            .zip(&scanned)
            .map(|((path, _), found)| (path.as_path(), &found.facts))
            .collect();
        let mut found = together(&facts, &Shared::default());
        let written: Vec<(&Path, &str)> = files
            .iter()
            .map(|(path, text)| (path.as_path(), text.as_str()))
            .collect();
        found.extend(gathered(&written, Kind::Domain));
        for each in &scanned {
            found.extend(each.findings.iter().cloned());
        }
        found.retain(|f| rule(f.rule).is_some_and(|rule| rule.applies.contains(&Kind::Domain)));
        found.sort_by(|a, b| (&a.path, a.line).cmp(&(&b.path, b.line)));
        found
    }

    /// The frame's macros are accepted from a path where the frame is, as members of the
    /// workspace that holds it; elsewhere a crate so named from a path is the author's own, and
    /// from crates.io they are of the frame's release.
    #[test]
    fn the_frames_macros_come_from_the_frames_workspace_or_from_its_release() {
        let path = Path::new("Cargo.lock");
        let pin = "0.0.0-2026-11-01-0251";
        let source = "source = \"registry+https://github.com/rust-lang/crates.io-index\"\n";
        let checksum =
            "checksum = \"7cfcc2fc379ffbcda31111f1a7da2a34d00bd984407cfa85d1edcf64da38dbd2\"\n";
        let lock = |macros: &str| {
            format!(
                "version = 4\n\n[[package]]\nname = \"desk-domain\"\nversion = \"0.0.1\"\n\
                 dependencies = [\n \"trustbelt-domain\",\n \"trustbelt-macros\",\n]\n\n\
                 [[package]]\nname = \"trustbelt-domain\"\nversion = \"0.0.2\"\n{source}{checksum}\n\
                 [[package]]\nname = \"trustbelt-macros\"\n{macros}"
            )
        };
        let check = |text: &str, proved: &[&str], macros: &[&str]| -> Vec<String> {
            let proved: BTreeSet<&str> = proved.iter().copied().collect();
            let macros: BTreeSet<&str> = macros.iter().copied().collect();
            provenance(path, text, pin, &proved, &macros)
                .into_iter()
                .map(|f| f.message)
                .collect()
        };
        // From crates.io at the frame's release: accepted.
        let released = format!("version = \"0.0.2\"\n{source}{checksum}");
        assert_eq!(
            check(&lock(&released), &["desk-domain"], &[]),
            Vec::<String>::new()
        );
        // From crates.io at another release.
        let other = format!("version = \"0.0.1\"\n{source}{checksum}");
        let found = check(&lock(&other), &["desk-domain"], &[]);
        assert!(
            found[0].contains("is not of the frame's release"),
            "{found:#?}"
        );
        // From a path, as a member of the frame's own workspace: accepted.
        let member = "version = \"0.0.2\"\n";
        assert_eq!(
            check(&lock(member), &["desk-domain"], &["trustbelt-macros"]),
            Vec::<String>::new()
        );
        // From a path, in a workspace that does not hold the frame: the author's own crate.
        let found = check(&lock(member), &["desk-domain"], &[]);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(
            found[0].contains("is named as the frame's macros but comes from a path"),
            "{found:#?}"
        );
    }

    /// The frame's macros depend on the parser, the quoter and the tokens alone, each pinned, and
    /// are not proved; a domain crate depends on them under their own name.
    #[test]
    fn the_frames_macros_depend_on_the_pinned_parser_alone() -> Result<()> {
        let read = |name: &str, extra: &str, macros: bool| -> Result<Vec<String>> {
            let dir = tempfile::tempdir()?;
            std::fs::write(
                dir.path().join("Cargo.toml"),
                "[workspace]\nmembers = [\"member\"]\n\n[workspace.lints.rust]\n\
                 unsafe_code = \"forbid\"\n",
            )?;
            let member = dir.path().join("member");
            std::fs::create_dir_all(member.join("src"))?;
            std::fs::write(member.join("src/lib.rs"), "")?;
            std::fs::write(
                member.join("Cargo.toml"),
                format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\n\
                     {extra}\n[lints]\nworkspace = true\n"
                ),
            )?;
            let metadata = cargo_metadata::MetadataCommand::new()
                .current_dir(&member)
                .no_deps()
                .other_options(vec!["--offline".to_string()])
                .exec()?;
            let package = metadata.packages.first().context("no package")?;
            let kind = crate::workspace::kind(package, true, macros).context("no kind")?;
            let mut found = declared(package, kind);
            found.extend(manifest(package, kind, &BTreeSet::new(), &BTreeSet::new()));
            Ok(found.into_iter().map(|f| f.message).collect())
        };
        let pinned = "[dependencies]\nproc-macro2 = \"=1.0.107\"\nquote = \"=1.0.47\"\n\
                      syn = { version = \"=2.0.119\", default-features = false }\n";
        assert_eq!(read("trustbelt-dsl", pinned, true)?, Vec::<String>::new());
        let loose = "[dependencies]\nsyn = \"2.0\"\nquote = \"=1.0\"\n";
        let found = read("trustbelt-dsl", loose, true)?;
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(
            found.iter().all(|f| f.contains("pin it with `=`")),
            "{found:#?}"
        );
        let other = "[dependencies]\nserde = \"=1.0.229\"\n";
        let found = read("trustbelt-dsl", other, true)?;
        assert!(
            found[0].contains("the frame's macros depend only on"),
            "{found:#?}"
        );
        let proved = "[package.metadata.verus]\nverify = true\n";
        let found = read("trustbelt-macros", proved, true)?;
        assert!(found[0].contains("Delete `verify = true`"), "{found:#?}");
        // A domain crate may depend on the macros, under their own name.
        let domain = "[dependencies]\ntrustbelt-macros = \"=0.0.2\"\nvstd = \"=0.0.0-2026-11-01-0251\"\n\
                      \n[package.metadata.verus]\nverify = true\n";
        assert_eq!(read("desk-domain", domain, false)?, Vec::<String>::new());
        let renamed = "[dependencies]\nblocks = { package = \"trustbelt-macros\", version = \"=0.0.2\" }\n\
                       \n[package.metadata.verus]\nverify = true\n";
        let found = read("desk-domain", renamed, false)?;
        assert!(
            found.iter().any(|f| f.contains("under the name `blocks`")),
            "{found:#?}"
        );
        Ok(())
    }

    /// The names of the traits and types of the frame, read from the frame's source in this
    /// repository, inside `verus!` too: `(traits, other items)`.
    fn declared_by_the_frame() -> Result<(BTreeSet<String>, BTreeSet<String>)> {
        fn collect(items: &[Item], traits: &mut BTreeSet<String>, others: &mut BTreeSet<String>) {
            for item in items {
                match item {
                    Item::Trait(item) => {
                        traits.insert(item.ident.to_string());
                    }
                    Item::Struct(item) => {
                        others.insert(item.ident.to_string());
                    }
                    Item::Enum(item) => {
                        others.insert(item.ident.to_string());
                    }
                    Item::Type(item) => {
                        others.insert(item.ident.to_string());
                    }
                    Item::Fn(item) => {
                        others.insert(item.sig.ident.to_string());
                    }
                    Item::Macro(item) if is_verus(&item.mac.path) => {
                        let tokens = verus_syn::rejoin_tokens(item.mac.tokens.clone());
                        if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                            collect(&inside.items, traits, others);
                        }
                    }
                    Item::Mod(item) => {
                        if let Some((_, inner)) = &item.content {
                            collect(inner, traits, others);
                        }
                    }
                    _ => {}
                }
            }
        }
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../trustbelt-domain/src");
        let mut traits = BTreeSet::new();
        let mut others = BTreeSet::new();
        let mut read = 0;
        for entry in walkdir::WalkDir::new(&source).sort_by_file_name() {
            let entry = entry.with_context(|| {
                format!(
                    "this test reads the frame's source at {}, beside this crate in the \
                     repository",
                    source.display()
                )
            })?;
            if entry.path().extension().is_some_and(|e| e == "rs") {
                let text = std::fs::read_to_string(entry.path())?;
                let file = verus_syn::parse_file(&text)?;
                collect(&file.items, &mut traits, &mut others);
                read += 1;
            }
        }
        assert!(read > 0, "no file of the frame at {}", source.display());
        Ok((traits, others))
    }

    /// The tool knows the frame's traits by name, in `FRAME_TRAITS`, and which of them a plain
    /// crate may implement, in `PLAIN_TRAITS`, and an application crate, in `APPLICATION_TRAITS`. A trait added to the frame and to neither list, a
    /// name that is no longer a trait of the frame, or a name of the frame the tables are read by
    /// that the frame no longer declares, fails here.
    #[test]
    fn the_frames_names_written_into_the_tool_are_the_frames() -> Result<()> {
        let (traits, others) = declared_by_the_frame()?;
        // What the rule `unstated` reads by the frame's names.
        assert!(
            others.contains(crate::blocks::NO_ERROR),
            "the rule `unstated` knows the frame's `{}`, which the frame no longer declares",
            crate::blocks::NO_ERROR
        );
        assert!(traits.contains("Decider") && traits.contains("BoundedContext"));
        let listed: BTreeSet<String> = FRAME_TRAITS.iter().map(ToString::to_string).collect();
        let missing: Vec<&String> = traits.difference(&listed).collect();
        assert!(
            missing.is_empty(),
            "the frame declares the traits {missing:?}, which `FRAME_TRAITS` does not list; add \
             each to it, and to `PLAIN_TRAITS` only if a crate Verus does not verify may \
             implement it"
        );
        let gone: Vec<&String> = listed.difference(&traits).collect();
        assert!(
            gone.is_empty(),
            "`FRAME_TRAITS` lists {gone:?}, which the frame does not declare as traits"
        );
        for name in PLAIN_TRAITS {
            assert!(
                FRAME_TRAITS.contains(&name),
                "`PLAIN_TRAITS` lists `{name}`, which `FRAME_TRAITS` does not"
            );
        }
        for name in APPLICATION_TRAITS {
            assert!(
                FRAME_TRAITS.contains(&name) && !PLAIN_TRAITS.contains(&name),
                "`APPLICATION_TRAITS` lists `{name}`, which `FRAME_TRAITS` does not, or which a \
                 plain crate implements too"
            );
        }
        Ok(())
    }

    /// Example data writes a text with its content and a list with its elements, and nothing
    /// else: a text in a number, a number in a text, a bare text, a list written as a number, a
    /// text or a list built outside example data, a text longer than a text holds and a list of
    /// more elements than its bound are each refused at their line. The most a text holds is the
    /// frame's.
    #[test]
    fn a_text_and_a_list_are_written_with_what_they_hold_in_example_data_alone() {
        let text = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// A number.
    OrderId(u64);
    /// Where it goes.
    Address(Text);
    /// What it holds.
    Ids(List<OrderId>, at most 3);
}

aggregate! {
    /// A parcel.
    Parcel {
        /// Waiting.
        Open { to: Address, ids: Ids } invariant !ids.is_empty() refuses { to: Address("12 Mill Lane"), ids: Ids([]) },
        /// Waiting for more.
        Filling { ids: Ids } invariant ids.has(OrderId(1)) refuses { ids: Ids([OrderId(2), OrderId(3)]) },
        /// Shipped.
        Shipped { to: Address } invariant to == Address("Nowhere") refuses { to: Address(7) },
        /// Lost.
        Lost { ids: Ids } invariant ids == Ids(none()) refuses { ids: OrderId([OrderId(1)]) },
        /// Kept.
        Kept { id: OrderId } invariant id.is_kept() refuses { id: OrderId("one") },
        /// Full.
        Full { to: Address, ids: Ids } invariant ids.is_empty() refuses { to: Address("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"), ids: Ids([OrderId(1), OrderId(2), OrderId(3), OrderId(4)]) },
    }
    handles: Ship,
    initial: Lost { ids: Ids::EMPTY },
    terminal: none,
    may become {
        Open => itself,
        Shipped => itself,
        Lost => itself,
        Kept => itself,
        Full => itself,
    }
}
"#;
        let found: Vec<(&str, usize)> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "literals" || f.rule == "inside")
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [
                ("literals", 19),
                ("literals", 21),
                ("literals", 21),
                ("inside", 23),
                ("inside", 23),
                ("literals", 25),
                ("literals", 27),
                ("literals", 27),
            ],
            "{:#?}",
            findings_in(text)
        );
        let messages: Vec<String> = findings_in(text).into_iter().map(|f| f.message).collect();
        for said in [
            "`\"Nowhere\"` is a bare text in a block; a text of a domain has no constant",
            "`7` in example data is a bare number or text",
            "`Ids(..)` builds a list, or takes one apart, outside `value_objects!`",
            "`OrderId([..])` writes `OrderId` with a list of elements",
            "`\"one\"` in example data is a bare text; write it as the content of a text",
            "in example data holds 256 bytes, and a text holds at most 255, the frame's \
             `text::BYTES`",
            "`Ids([..])` in example data writes 4 elements, and `Ids` holds at most 3",
        ] {
            assert!(
                messages.iter().any(|message| message.contains(said)),
                "`{said}` is not in {messages:#?}"
            );
        }
        let frame = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../trustbelt-domain/src/text.rs"),
        )
        .expect("the frame's text");
        assert!(
            frame.contains(&format!("pub const BYTES: usize = {TEXT_BYTES};")),
            "the frame's `text::BYTES` is not the {TEXT_BYTES} the rule `literals` holds a text \
             of example data to; change `TEXT_BYTES` in rules.rs"
        );
    }

    /// The closures of `without` and `replacing` are the author's text, read as any: a bare
    /// number in one is refused by `literals`, and a value taken apart or built from a bare
    /// number by `inside`, at its line; the forms the tool hire writes give no finding.
    #[test]
    fn the_closures_that_change_a_list_are_read_as_the_authors_text() {
        let text = r#"use trustbelt_macros::{aggregate, value_objects};
use vstd::prelude::*;

value_objects! {
    /// A rate.
    Rate(u32) { const LIMIT = 100; }
    /// The number of a tool.
    ToolId(u64);
    /// A tool.
    Tool { id: ToolId, rate: Rate }
    /// Tools.
    Tools(List<Tool>, at most 3);
}

aggregate! {
    /// A rack.
    Rack {
        /// Kept.
        Kept { tools: Tools } invariant tools.without(|held: Tool| held.rate > Rate::LIMIT).all(|held: Tool| held.rate <= Rate::LIMIT) refuses { tools: Tools([Tool { id: ToolId(1), rate: Rate(5) }]) },
        /// Cheap.
        Cheap { tools: Tools } invariant tools.without(|held: Tool| held.rate.0 > 100).is_empty() refuses { tools: Tools([]) },
        /// Fixed.
        Fixed { tools: Tools } invariant tools.replacing(|held: Tool| held.rate > Rate::LIMIT, |held: Tool| Tool { id: held.id, rate: Rate(100) }).is_empty() refuses { tools: Tools([]) },
    }
    handles: Stock,
    initial: Kept { tools: Tools::EMPTY },
    terminal: none,
    may become {
        Kept => itself,
        Cheap => itself,
        Fixed => itself,
    }
}
"#;
        let found: Vec<(&str, usize)> = findings_in(text)
            .iter()
            .filter(|f| f.rule == "literals" || f.rule == "inside")
            .map(|f| (f.rule, f.line))
            .collect();
        assert_eq!(
            found,
            [("literals", 21), ("inside", 21), ("literals", 23)],
            "{:#?}",
            findings_in(text)
        );
    }

    /// A scenario that writes no key before a command on a table, or a key before a command on an
    /// aggregate alone, is refused by `named` at the command, before the compiler would say only
    /// that a variant of the context takes another number of arguments.
    #[test]
    fn a_scenario_writes_a_key_exactly_for_a_command_on_a_table() -> Result<()> {
        let mut shop = domain_files("shop")?;
        let (_, lib) = shop
            .first_mut()
            .context("the shop is written in one file")?;
        let sent =
            "PaymentProvider sends RecordPayment(OrderId(7)) { payment: Payment::Succeeded }";
        assert!(lib.contains(sent), "{lib}");
        *lib = lib.replacen(
            sent,
            "PaymentProvider sends RecordPayment { payment: Payment::Succeeded }",
            1,
        );
        let mut lender = domain_files("lender")?;
        let (_, scenarios) = lender
            .iter_mut()
            .find(|(path, _)| path.ends_with("scenarios.rs"))
            .context("the lender's scenarios")?;
        let sent = "Accountant(StaffId(3)) sends Adjust { by: StaffId(3), adjustment: \
                    Adjustment::CapitalPaidIn, amount: Paise(10000000) }";
        assert_eq!(scenarios.matches(sent).count(), 1);
        *scenarios = scenarios.replace(
            sent,
            &sent.replace("sends Adjust {", "sends Adjust(ApplicationId(1)) {"),
        );
        for (files, said) in [
            (
                &shop,
                "`RecordPayment` is sent to the aggregate its key names in a table of the bounded \
                 context, and the scenario writes no key: write the key before the command, \
                 `RecordPayment(<key>) { .. }`",
            ),
            (
                &lender,
                "`Adjust` changes an aggregate alone, named by no key, and the scenario writes a \
                 key: write the command alone, `Adjust { .. }`",
            ),
        ] {
            let named: Vec<Finding> = findings_in_files(files)
                .into_iter()
                .filter(|f| f.rule == "named")
                .collect();
            assert_eq!(named.len(), 1, "{named:#?}");
            assert!(named[0].message.contains(said), "{named:#?}");
        }
        for domain in ["shop", "grammar", "lender"] {
            let named: Vec<Finding> = findings_in_files(&domain_files(domain)?)
                .into_iter()
                .filter(|f| f.rule == "named")
                .collect();
            assert!(named.is_empty(), "{domain}: {named:#?}");
        }
        Ok(())
    }

    /// The files of an example domain, each `(path under src/, text)`, in order of their paths.
    pub(super) fn domain_files(domain: &str) -> Result<Vec<(PathBuf, String)>> {
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../example")
            .join(domain)
            .join("domain/src");
        let mut paths = Vec::new();
        let mut directories = vec![source.clone()];
        while let Some(directory) = directories.pop() {
            for entry in std::fs::read_dir(&directory)
                .with_context(|| format!("this test reads {}", directory.display()))?
            {
                let path = entry?.path();
                if path.is_dir() {
                    directories.push(path);
                } else if path.extension().is_some_and(|e| e == "rs") {
                    paths.push(path);
                }
            }
        }
        paths.sort();
        let mut files = Vec::new();
        for path in &paths {
            let text = std::fs::read_to_string(path)?;
            files.push((Path::new("src").join(path.strip_prefix(&source)?), text));
        }
        Ok(files)
    }

    /// The names a block takes, as `(where, name)`: `where` is empty at the top of the module, or
    /// the number among whose functions the name stands.
    fn taken_set(taken: &[crate::blocks::TakenName]) -> BTreeSet<(String, String)> {
        taken
            .iter()
            .map(|t| (t.within.clone().unwrap_or_default(), t.name.clone()))
            .collect()
    }

    /// The items an expansion declares, as `(where, name)`: each type, function, group of lemmas
    /// and macro at the top of the module, the inside of `verus!` included, and each function and
    /// constant of a
    /// number of the block, among `numbers`. A module, in Rust's other namespace, is the name of
    /// a function declared beside it, the lemma of a scenario, and takes no name of its own.
    fn declared_items(
        expanded: proc_macro2::TokenStream,
        numbers: &[String],
    ) -> Result<Vec<(String, String)>> {
        let file: File = verus_syn::parse2(expanded)?;
        let mut items = Vec::new();
        crate::blocks::items_of(&file.items, &mut items);
        let mut out = Vec::new();
        let bare = |name: String| name.strip_prefix("r#").map_or(name.clone(), str::to_string);
        let functions: Vec<String> = items
            .iter()
            .filter_map(|item| match item {
                Item::Fn(f) => Some(f.sig.ident.to_string()),
                _ => None,
            })
            .collect();
        for item in &items {
            match item {
                Item::Struct(s) => out.push((String::new(), bare(s.ident.to_string()))),
                Item::Enum(e) => out.push((String::new(), bare(e.ident.to_string()))),
                Item::Trait(t) => out.push((String::new(), bare(t.ident.to_string()))),
                Item::Fn(f) => out.push((String::new(), bare(f.sig.ident.to_string()))),
                Item::BroadcastGroup(g) => out.push((String::new(), bare(g.ident.to_string()))),
                Item::Macro(m) => {
                    if let Some(ident) = &m.ident {
                        out.push((String::new(), bare(ident.to_string())));
                    }
                }
                Item::Impl(implementation) if implementation.trait_.is_none() => {
                    let Some(ty) = crate::blocks::type_name(&implementation.self_ty) else {
                        continue;
                    };
                    if !numbers.contains(&ty) {
                        continue;
                    }
                    for inner in &implementation.items {
                        match inner {
                            verus_syn::ImplItem::Fn(f) => {
                                out.push((ty.clone(), bare(f.sig.ident.to_string())));
                            }
                            verus_syn::ImplItem::Const(c) => {
                                out.push((ty.clone(), bare(c.ident.to_string())));
                            }
                            _ => {}
                        }
                    }
                }
                Item::Mod(module) => anyhow::ensure!(
                    functions.contains(&module.ident.to_string()),
                    "the module `{}` stands beside no function of its name",
                    module.ident
                ),
                Item::Use(_) | Item::Impl(_) => {}
                other => anyhow::bail!(
                    "an item this test does not read, at line {}",
                    verus_syn::spanned::Spanned::span(other).start().line
                ),
            }
        }
        Ok(out)
    }

    /// Every block of the three examples is expanded, and the names `trustbelt_dsl::taken` gives
    /// for it are exactly the items the expansion declares at the top of the module and among the
    /// functions of each number, each once: the list the rule `taken` reads is what the macros
    /// write. A context written in parts is held gathered, and each part to the macro it becomes;
    /// the pieces of a context in parts take together what the whole context takes.
    #[test]
    fn the_names_a_block_takes_are_the_items_its_expansion_declares() -> Result<()> {
        use crate::blocks::Head;
        let mut blocks = 0;
        // The shop again with `invariants: none`, the one form the examples do not write, where
        // the context writes no `ShopInvariant`.
        let mut quiet = domain_files("shop")?;
        let (_, lib) = quiet
            .first_mut()
            .context("the shop is written in one file")?;
        let invariants = lib
            .split_once("    invariants {")
            .and_then(|(_, rest)| rest.split_once("\n    }\n"))
            .map(|(inside, _)| format!("    invariants {{{inside}\n    }}\n"))
            .context("the shop states invariants")?;
        *lib = lib.replace(&invariants, "    invariants: none,\n");
        assert!(!lib.contains("paid_orders_are_packed"), "{lib}");
        let domains = [
            ("shop", domain_files("shop")?),
            ("grammar", domain_files("grammar")?),
            ("lender", domain_files("lender")?),
            ("shop with invariants: none", quiet),
        ];
        for (domain, files) in domains {
            let mut pieces: BTreeSet<(String, String)> = BTreeSet::new();
            for (path, text) in &files {
                let file = verus_syn::parse_file(text)?;
                let mut imports = Vec::new();
                for item in &file.items {
                    if let Item::Use(used) = item {
                        imports_of(&used.tree, &mut Vec::new(), false, &mut imports);
                    }
                }
                for item in &file.items {
                    let Item::Macro(call) = item else { continue };
                    let Some((name, Ok(()))) = crate::blocks::block_call(&call.mac.path, &imports)
                    else {
                        continue;
                    };
                    let input = &call.mac.tokens;
                    let text = crate::blocks::text_of(&name, input);
                    let at = format!("{}:{}", path.display(), call.mac.path.span().start().line);
                    assert!(!text.taken.is_empty(), "{domain} {at} takes no name");
                    let taken = taken_set(&text.taken);
                    assert_eq!(taken.len(), text.taken.len(), "{at} takes a name twice");
                    blocks += 1;
                    let expanded = crate::blocks::expand(&name, input.clone())
                        .map_err(|(line, why)| anyhow::anyhow!("{at}: line {line}: {why}"))?;
                    let declared = declared_items(expanded, &text.numbers)?;
                    match &text.head {
                        Some(Head::Part { .. }) => {
                            let made: BTreeSet<(String, String)> = text
                                .taken
                                .iter()
                                .filter(|t| t.name.starts_with(crate::blocks::PART_MACRO))
                                .map(|t| (String::new(), t.name.clone()))
                                .collect();
                            assert_eq!(declared.into_iter().collect::<BTreeSet<_>>(), made);
                            pieces.extend(
                                taken
                                    .into_iter()
                                    .filter(|(_, n)| !n.starts_with(crate::blocks::PART_MACRO)),
                            );
                        }
                        Some(Head::Declaring { parts, .. }) if !parts.is_empty() => {
                            pieces.extend(taken);
                        }
                        Some(_) | None => {
                            let set: BTreeSet<(String, String)> =
                                declared.iter().cloned().collect();
                            assert_eq!(set.len(), declared.len(), "{at} declares a name twice");
                            assert_eq!(set, taken, "{domain} {at}");
                        }
                    }
                }
            }
            let written: Vec<(&Path, &str)> = files
                .iter()
                .map(|(path, text)| (path.as_path(), text.as_str()))
                .collect();
            for gathering in crate::parts::gatherings(&written) {
                let tokens = gathering.tokens();
                let whole = taken_set(&crate::blocks::taken_of("bounded_context", &tokens));
                let expanded = crate::blocks::expand("bounded_context", tokens)
                    .map_err(|(line, why)| anyhow::anyhow!("line {line}: {why}"))?;
                let declared: BTreeSet<(String, String)> =
                    declared_items(expanded, &[])?.into_iter().collect();
                assert_eq!(declared, whole, "{domain}: the context gathered");
                assert_eq!(pieces, whole, "{domain}: the pieces of the context");
            }
        }
        assert!(blocks > 60, "{blocks} blocks read");
        Ok(())
    }

    /// The names of the rule `taken`'s rejected case are refused at the author's lines, each
    /// with the block that takes it, what it writes, what to rename and an example.
    #[test]
    fn a_name_a_block_takes_is_refused_at_the_authors_line() {
        let found: Vec<Finding> = findings_in(TAKEN_REJECTED)
            .into_iter()
            .filter(|f| f.rule == "taken")
            .collect();
        let line_of = |written: &str| -> usize {
            TAKEN_REJECTED
                .lines()
                .position(|line| line.contains(written))
                .map_or(0, |at| at + 1)
        };
        let shown: Vec<(usize, &str)> =
            found.iter().map(|f| (f.line, f.message.as_str())).collect();
        assert_eq!(found.len(), 2, "{shown:#?}");
        for finding in &found {
            assert!(!finding.message.contains("  "), "{}", finding.message);
        }
        let operation = found
            .iter()
            .find(|f| f.line == line_of("fn spec_at_most_two"))
            .expect("the operation is refused at its line");
        for said in [
            "`spec_at_most_two` is the operation `spec_at_most_two` of `Reopens`",
            "takes this name: it writes the formula of the operation `at_most_two` of `Reopens`",
            "among the functions of `Reopens`",
            "rename the operation `at_most_two`",
            "For example, the shop's `Quantity` has the operation `plus`",
        ] {
            assert!(
                operation.message.contains(said),
                "{said}: {}",
                operation.message
            );
        }
        let value = found
            .iter()
            .find(|f| f.line == line_of("OpenTicket {"))
            .expect("the value is refused at its line");
        for said in [
            "`OpenTicket` is the record `OpenTicket` of `value_objects!`",
            "`aggregate!` `Ticket` at src/lib.rs:",
            "the struct of what the state `Open` of `Ticket` holds",
            "at the top of the module",
            "rustc would report the name defined twice",
            "give yours another name, or rename the state `Open` or the aggregate `Ticket`",
            "the lender's open loan is the state `Outstanding`",
        ] {
            assert!(value.message.contains(said), "{said}: {}", value.message);
        }
    }

    /// Each way a name is taken twice: a name every context writes given to a value, a lemma
    /// written by hand under the name of a command's kinds, a helper written by hand under the
    /// name of a context's invariant, a helper under the name of a scenario, and one name two
    /// aggregates make; each refused once, at the author's line or the later block's. A name a
    /// block takes among the functions of a number does not meet a function at the top of the
    /// module, and a value may be named `CommandId`, which the frame names, not the context.
    #[test]
    fn every_name_a_block_takes_meets_every_other() -> Result<()> {
        let shop = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/shop/domain/src/lib.rs"),
        )?;
        let path = Path::new("src/lib.rs");
        let taken = |text: &str| -> Vec<(usize, String)> {
            let scanned = scan(&Source {
                path,
                text,
                kind: Kind::Domain,
            });
            let mut found: Vec<(usize, String)> =
                together(&[(path, &scanned.facts)], &Shared::default())
                    .into_iter()
                    .filter(|f| f.rule == "taken")
                    .map(|f| (f.line, f.message))
                    .collect();
            found.sort();
            found
        };
        assert_eq!(taken(&shop), Vec::new());
        let line_of = |text: &str, written: &str| -> usize {
            text.lines()
                .position(|line| line.contains(written))
                .map_or(0, |at| at + 1)
        };
        // Each case: the edits of the shop, the line the finding stands at, how it begins.
        type Case<'a> = (&'a [(&'a str, &'a str)], &'a str, &'a str);
        let cases: [Case; 4] = [
            (
                &[(
                    "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }",
                    "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n\n    /// A request.\n    Request(u64);",
                )],
                "    Request(u64);",
                "`Request` is the number `Request` of `value_objects!`, which `value_objects!` writes here, and `bounded_context!` `Shop` at src/lib.rs:",
            ),
            (
                &[(
                    "lemma_recording_a_payment_keeps_the_invariants",
                    "PlaceOrderKind",
                )],
                "proof fn PlaceOrderKind",
                "`PlaceOrderKind` is a proof written by hand here, and `command!` `PlaceOrder` at src/lib.rs:",
            ),
            (
                &[(
                    "verus! {\n",
                    "verus! {\n\n/// Whether the shop packs what is paid for.\npub open spec fn paid_orders_are_packed(shop: Shop) -> bool {\n    true\n}\n",
                )],
                "pub open spec fn paid_orders_are_packed",
                "`paid_orders_are_packed` is a helper formula written by hand here, and the formula of the invariant `paid_orders_are_packed` of `Shop`, which `bounded_context!` `Shop` writes at src/lib.rs:",
            ),
            (
                &[(
                    "verus! {\n",
                    "verus! {\n\n/// The shop after the last payment failed.\npub open spec fn the_last_failed_payment_closes_the_order() -> bool {\n    true\n}\n",
                )],
                "pub open spec fn the_last_failed_payment_closes_the_order()",
                "`the_last_failed_payment_closes_the_order` is a helper formula written by hand here, and the lemma of the scenario `the_last_failed_payment_closes_the_order` and the module `the_last_failed_payment_closes_the_order` of what it writes beside it, which `scenario!` `the_last_failed_payment_closes_the_order` writes at src/lib.rs:",
            ),
        ];
        for (changes, at, says) in cases {
            let mut text = shop.clone();
            for (from, to) in changes {
                assert!(text.contains(from), "{from}");
                text = text.replace(from, to);
            }
            let found = taken(&text);
            assert_eq!(found.len(), 1, "{at}: {found:#?}");
            assert_eq!(found[0].0, line_of(&text, at), "{at}: {found:#?}");
            assert!(found[0].1.starts_with(says), "{says}\n{}", found[0].1);
            assert!(!found[0].1.contains("  "), "{}", found[0].1);
        }
        // A helper under the name of what a scenario writes in its module is no clash, and
        // neither is one at the top of the module under the name of a formula among the
        // functions of `Quantity`.
        let text = shop.replace(
            "verus! {\n",
            "verus! {\n\n/// The shop after the last payment failed.\npub open spec fn the_last_failed_payment_closes_the_order_then() -> bool {\n    true\n}\n",
        );
        assert_eq!(taken(&text), Vec::new());
        let text = shop.replace(
            "verus! {\n",
            "verus! {\n\n/// The two quantities together.\npub open spec fn spec_plus(a: Quantity, b: Quantity) -> Quantity {\n    a.spec_plus(b)\n}\n",
        );
        assert_eq!(taken(&text), Vec::new());
        // The frame names a command, so a value of the domain may be named `CommandId`.
        let text = shop.replace(
            "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }",
            "    /// What the payment provider answered.\n    Payment { Succeeded, Failed }\n\n    /// A number of a command.\n    CommandId(u64);",
        );
        assert_ne!(text, shop, "the shop declares `Payment`");
        assert_eq!(taken(&text), Vec::new());
        // Two aggregates that make one name: `OpenBig` of `Ticket` and `Open` of `BigTicket`.
        let two = TAKEN_ACCEPTED
            .replace(
                "        Open { reopens: Reopens } invariant",
                "        OpenBig { reopens: Reopens } invariant",
            )
            .replace("initial: Open {", "initial: OpenBig {")
            .replace(
                "        Open => itself | Closed,",
                "        OpenBig => itself | Closed,",
            );
        let second = TAKEN_ACCEPTED
            .split_once("aggregate! {")
            .map(|(_, rest)| format!("aggregate! {{{rest}"))
            .context("the accepted case holds an aggregate")?
            .replace("    Ticket {", "    BigTicket {");
        let both = format!("{two}\n{second}");
        let found = taken(&both);
        assert_eq!(found.len(), 1, "{found:#?}");
        assert_eq!(
            found[0].0,
            line_of(&both, "        Open { reopens: Reopens } invariant"),
            "{found:#?}"
        );
        for said in [
            "`OpenBigTicket` is taken here for the struct of what the state `Open` of `BigTicket` holds",
            "for the struct of what the state `OpenBig` of `Ticket` holds",
            "rename the state `OpenBig` or the aggregate `Ticket`, or the state `Open` or the aggregate `BigTicket`",
        ] {
            assert!(found[0].1.contains(said), "{said}: {}", found[0].1);
        }
        Ok(())
    }
}

/// The rule `known` and the others a domain crate is held to, on the matrix of an author's
/// mistakes (`tests/matrix/mod.rs`): each row the gate `rules` stops is made in a copy of the
/// repository and read in-process, by the function the gate calls, and its first finding stands in
/// the changed file at the row's line, by its rule, and says what `tests/mistakes.txt` keeps of it.
/// What a block refuses itself of the names it uses (`bounded_context!` of what a row of `policies`
/// issues) is in the matrix too, as `unparsed`.
#[cfg(test)]
mod known_tests {
    use super::tests::{domain_files, findings_in_files};
    use super::*;
    use crate::matrix::{self, Gate, MISTAKES, Mistake};
    use crate::workspace::Workspace;
    use anyhow::{Context, Result};

    /// How many copies of the repository the rows are spread over.
    const COPIES: usize = 12;

    /// The findings of `rule` on the domain with `edits` made in the file whose path ends with
    /// `file`, each `(old, new)` replacing the first `old`.
    fn changed(domain: &str, file: &str, edits: &[(&str, &str)], rule: &str) -> Vec<Finding> {
        let mut files = domain_files(domain).expect("the example's files");
        let (_, text) = files
            .iter_mut()
            .find(|(path, _)| path.ends_with(file))
            .expect("the file the test changes");
        for (old, new) in edits {
            assert!(text.contains(old), "{domain} {file} no longer holds\n{old}");
            *text = text.replacen(old, new, 1);
        }
        findings_in_files(&files)
            .into_iter()
            .filter(|f| f.rule == rule)
            .collect()
    }

    #[test]
    fn the_examples_are_known_clean() {
        for domain in ["shop", "grammar", "lender"] {
            let found: Vec<Finding> =
                findings_in_files(&domain_files(domain).expect("the example's files"))
                    .into_iter()
                    .filter(|f| f.rule == "known")
                    .collect();
            assert!(found.is_empty(), "{domain}: {found:#?}");
        }
    }

    /// A permit that compares a field of its command nothing else reads holds nothing: the sender
    /// names themselves. Without its comparison of the borrower, the lender's `Repay` is so.
    #[test]
    fn a_permit_compares_a_value_that_something_reads() {
        let found = changed(
            "lender",
            "loan/repay.rs",
            &[(
                "if command.by != loan.borrower { reject NotTheBorrower }\n            else if command.amount.is_nothing()",
                "if command.amount.is_nothing()",
            )],
            "known",
        );
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(found[0].path.ends_with("loan/context.rs"), "{found:#?}");
        for says in [
            "the permit of `Repay` holds its sender to `command.by`, and nothing else reads `by`",
            "so any `Borrower` sends `Repay` by naming themselves in `by`, and the permit holds nothing",
            "`RepaidInPart { by: command.by, .. }` in `decide` with `by: PersonId` among what `RepaidInPart` carries",
            "`if command.by != .. { reject .. }`",
        ] {
            assert!(found[0].message.contains(says), "{says}\n{found:#?}");
        }
    }

    /// Every state of an aggregate a table holds by key, but its initial and its terminal ones,
    /// has a row of `waiting`: a state without one is refused at the table, `waiting: none` too
    /// where such a state stands, and a row of the initial or a terminal state is refused as
    /// following from the aggregate.
    #[test]
    fn every_state_that_lives_has_a_row_of_waiting() {
        let group = "        Parcel(id) {\n            // A packed parcel is shipped from outside, and nothing comes back.\n            Packed => nothing;\n        }\n";
        let found = changed("shop", "lib.rs", &[(group, "")], "known");
        assert_eq!(found.len(), 1, "{found:#?}");
        for says in [
            "`waiting` says nothing of `Packed`, a state of `Parcel` that is neither its initial state nor terminal",
            "`Parcel(id) { Packed => Packed(id: OrderId), asked by AskPacked(id); }`",
            "or `Parcel(id) { Packed => nothing; }`",
        ] {
            assert!(found[0].message.contains(says), "{says}\n{found:#?}");
        }
        let table = "    waiting {\n        Order(id) {\n            /// An open order waits for a payment, which the provider was asked for.\n            Open => Payment(id: OrderId), asked by AskPayment(id);\n        }\n";
        let found = changed(
            "shop",
            "lib.rs",
            &[
                (group, ""),
                (&format!("{table}    }}\n"), "    waiting: none,\n"),
            ],
            "known",
        );
        assert!(
            found.iter().any(|f| f.message.starts_with("`waiting: none` says nothing of `Packed`")
                && f.message.contains("`waiting: none` is written only where no aggregate has a state but its initial and its terminal ones")),
            "{found:#?}"
        );
        let found = changed(
            "shop",
            "lib.rs",
            &[
                (
                    "            Packed => nothing;",
                    "            NotPacked | Packed => nothing;",
                ),
                (
                    "asked by AskPayment(id);\n        }",
                    "asked by AskPayment(id);\n            Paid => nothing;\n        }",
                ),
            ],
            "known",
        );
        let said: Vec<&str> = found.iter().map(|f| f.message.as_str()).collect();
        assert_eq!(
            said,
            [
                "`waiting` names `Paid`, a terminal state of `Order` (`terminal`): nothing comes after it, so nothing is awaited of it, and what follows from the aggregate is not written; delete the row",
                "`waiting` names `NotPacked`, the initial state of `Parcel` (`initial`): nothing stands under its key yet, so nothing is awaited of it, and what follows from the aggregate is not written; take `NotPacked` out of the row",
            ],
            "{found:#?}"
        );
    }

    /// A closure whose parameter takes the name a row binds, or `command`, reads another value
    /// under it: what it reads through that name is no field of the state or of the command.
    /// Outside the closure the name is read as before (a row of the matrix).
    #[test]
    fn a_closure_that_binds_a_name_again_reads_its_own_value() {
        let found = changed(
            "shop",
            "lib.rs",
            &[
                (
                    "|total: Quantity, line: Line| total.plus(line.quantity)",
                    "|total: Quantity, order: Line| total.plus(order.quantity)",
                ),
                (
                    "command.lines.all(|line: Line| line.quantity.at_least_one())",
                    "command.lines.all(|command: Line| command.quantity.at_least_one())",
                ),
            ],
            "known",
        );
        assert!(found.is_empty(), "{found:#?}");
    }

    /// An operation called on a value that does not have it is refused at the operation's name,
    /// with the value's type and the operations it has: a text has none and nothing looks into
    /// one, a list has the frame's, a number those it declares, a record none; inside an
    /// operation, `self` is the integer the number holds. A chain stops at the first operation
    /// unknown (`first`, not `unwrap`), and a receiver whose type is not written (a closure's
    /// parameter without its type) is not read.
    #[test]
    fn an_operation_a_value_does_not_have_is_refused_at_its_name() {
        let decide = "            if command.lines.is_empty() ||";
        let cases: [(&str, &str, &[&str]); 7] = [
            (
                decide,
                "            if command.address.is_empty() || command.lines.is_empty() ||",
                &[
                    "`command.address` is of type `Address`, a text, and a text has no operations, so no `is_empty`",
                    "nothing looks into one",
                ],
            ),
            (
                decide,
                "            if command.lines.last().quantity == Quantity::NONE || command.lines.is_empty() ||",
                &[
                    "`command.lines` is of type `Lines`, a list of `Line` that holds at most 10, and a list has no operation `last`",
                    "`all(|line: Line| ..)`",
                    "`first(|line: Line| .., otherwise)`",
                    "no last",
                ],
            ),
            (
                "else if order.attempts.more_than_one()",
                "else if order.attempts.more_than_two()",
                &[
                    "`order.attempts` is of type `Attempts`, and `Attempts` has no operation `more_than_two`: those of `Attempts` are `at_least_one`, `more_than_one`, `count` and `one_fewer`",
                    "`Attempts(u8) { /// What it says. fn more_than_two(self) -> bool { .. } }`",
                ],
            ),
            (
                "lines.all(|line: Line| line.quantity.at_least_one())\n",
                "lines.all(|line: Line| line.quantity.positive())\n",
                &[
                    "`line.quantity` is of type `Quantity`, and `Quantity` has no operation `positive`: those of `Quantity` are `at_least_one` and `plus`",
                ],
            ),
            (
                "total.plus(line.quantity)",
                "total.plus(line.amount())",
                &[
                    "`line` is of type `Line`, a record of `value_objects!`, and a record has no operations, so no `amount`: read one of its fields, `item` or `quantity`",
                    "`Quantity(u16) { /// What it says. fn amount(self) -> bool { .. } }`",
                ],
            ),
            (
                "if command.payment == Payment::Succeeded {",
                "if command.payment.succeeded() {",
                &[
                    "`command.payment` is of type `Payment`, a choice of `value_objects!`, and a choice has no operations, so no `succeeded`: compare it with one of its variants, `command.payment == Payment::Succeeded`, or `match` it",
                ],
            ),
            (
                "fn more_than_one(self) -> bool { self > ONE }",
                "fn more_than_one(self) -> bool { self.at_least_one() && self != ONE }",
                &[
                    "inside an operation of `Attempts`, `self` stands for the `u8` it holds, and `at_least_one` is an operation of `Attempts`, not of the `u8`",
                ],
            ),
        ];
        for (old, new, says) in cases {
            let found = changed("shop", "lib.rs", &[(old, new)], "known");
            assert_eq!(found.len(), 1, "{new}\n{found:#?}");
            let line = new.lines().next().unwrap_or_default().trim();
            let files = domain_files("shop").expect("the shop's files");
            let text = files[0].1.replacen(old, new, 1);
            let at = text
                .lines()
                .position(|l| l.contains(line))
                .map(|index| index + 1);
            assert_eq!(Some(found[0].line), at, "{new}\n{found:#?}");
            for said in says {
                assert!(found[0].message.contains(said), "{said}\n{found:#?}");
            }
        }
        // A closure's parameter written without its type, or bound again, is not read.
        let found = changed(
            "shop",
            "lib.rs",
            &[
                (
                    "command.lines.all(|line: Line| line.quantity.at_least_one())",
                    "command.lines.all(|line| line.quantity.positive())",
                ),
                (
                    "|total: Quantity, line: Line| total.plus(line.quantity)",
                    "|total: Quantity, order: Line| total.plus(order.quantity)",
                ),
            ],
            "known",
        );
        assert!(found.is_empty(), "{found:#?}");
    }

    /// The fact that holds `Join`'s field `card_use`, which comes `from facts`, as the tool hire
    /// writes it, with the doc comment of its row.
    const JOIN_FACT: &str = "        /// Whether a member who joined holds the card already, as the command says: the fact\n        /// walks every member.\n        external Join(id) creates members, sent by Staff,\n            facts: (command.card_use == CardUse::Taken) == members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            }),\n";

    /// A command with a field `from facts` whose row says `facts: none` is refused at the row,
    /// with the field named and a condition shown.
    #[test]
    fn a_field_from_facts_is_refused_with_facts_none() {
        let found = changed(
            "grammar",
            "lib.rs",
            &[(
                JOIN_FACT,
                "        external Join(id) creates members, sent by Staff, facts: none,\n",
            )],
            "known",
        );
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(
            found[0]
                .message
                .contains("`Join` declares `card_use` `from facts`")
                && found[0].message.contains("the row says `facts: none`")
                && found[0].message.contains("holds `command.card_use` true"),
            "{found:#?}"
        );
    }

    /// A fact that does not read a field `from facts` of its command is refused, with the field
    /// named; one that reads it passes.
    #[test]
    fn a_fact_reads_each_field_from_facts() {
        let found = changed(
            "grammar",
            "lib.rs",
            &[(
                "facts: (command.card_use == CardUse::Taken) == members.any(",
                "facts: members.any(",
            )],
            "known",
        );
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(
            found[0]
                .message
                .contains("its fact does not read `command.card_use`"),
            "{found:#?}"
        );
    }

    /// A fact that reads no field `from facts` is a condition on the context alone, a rejection
    /// written in no `decide`: the shop's `RecordPayment`, answered `Untrue` for an order of lines
    /// the condition refuses, is refused at its condition, with the lender's cure.
    #[test]
    fn a_fact_on_the_context_alone_is_refused() {
        let found = changed(
            "shop",
            "lib.rs",
            &[(
                "        external RecordPayment(id) on orders, sent by PaymentProvider, facts: none,\n",
                "        /// Whether the order's lines are each of one at least.\n        external RecordPayment(id) on orders, sent by PaymentProvider,\n            facts: match orders.get(id) {\n                Some(Open(order)) => order.lines.all(|line: Line| line.quantity.at_least_one()),\n                Some(NotPlaced) | Some(Paid) | Some(Closed) | None => true,\n            },\n",
            )],
            "known",
        );
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(
            found[0]
                .message
                .contains("the fact of `RecordPayment` reads no field `from facts`")
                && found[0]
                    .message
                    .contains("a condition on the context alone is a rejection nobody reads")
                && found[0].message.contains("`room: BookRoom from facts`")
                && found[0]
                    .message
                    .contains("`if command.room == BookRoom::Full { reject BookFull }`"),
            "{found:#?}"
        );
        let shop = domain_files("shop").expect("the example's files");
        let row = shop
            .iter()
            .find(|(path, _)| path.ends_with("lib.rs"))
            .and_then(|(_, text)| {
                text.lines().position(|line| {
                    line.contains("external RecordPayment(id) on orders, sent by PaymentProvider")
                })
            })
            .expect("the row of `RecordPayment`");
        // The doc comment and the row stand before the condition, on the lines of the old row.
        assert_eq!(
            found[0].line,
            row + 3,
            "the finding stands at the condition: {found:#?}"
        );
    }

    /// A fact says exactly when a field `from facts` is which value: one that says it under `||`,
    /// compares it with itself or lists its values is refused at the field, with the form shown.
    /// With the first, two members of the tool hire hold one card.
    #[test]
    fn a_fact_says_exactly_when_a_field_from_facts_is_which() {
        let fact = "(command.card_use == CardUse::Taken) == members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            })";
        for (written, place) in [
            (
                "command.card_use == CardUse::Free || members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            })",
                "under `||`",
            ),
            (
                "command.card_use == command.card_use",
                "compared with itself",
            ),
            (
                "command.card_use == CardUse::Free || command.card_use == CardUse::Taken",
                "under `||`",
            ),
            (
                "!(command.card_use == CardUse::Free) || members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            })",
                "under `||`",
            ),
            (
                "command.card_use == CardUse::Free",
                "compared with a constant alone",
            ),
            (
                "if members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            }) { command.card_use == CardUse::Taken } else { true }",
                "",
            ),
        ] {
            let found = changed("grammar", "lib.rs", &[(fact, written)], "known");
            if place.is_empty() {
                // The branch that compares with a constant is told too.
                assert_eq!(found.len(), 2, "{written}: {found:#?}");
                assert!(
                    found.iter().any(|f| f
                        .message
                        .contains("`true` here says nothing of `command.card_use`")),
                    "{written}: {found:#?}"
                );
            } else {
                assert_eq!(found.len(), 1, "{written}: {found:#?}");
                assert!(
                    found[0].message.contains(
                        "the fact must say exactly when `command.card_use` is which value"
                    ) && found[0]
                        .message
                        .contains(&format!("and here it stands {place}"))
                        && found[0]
                            .message
                            .contains("`(command.card_use == CardUse::Taken) == members.any(..)`"),
                    "{written}: {found:#?}"
                );
            }
        }
    }

    /// The forms a fact writes pass: an equality whose field is compared with a value the context
    /// gives, `command.f == <value>`, beside `(command.f == Case) == <condition>` as every example
    /// writes it (`the_examples_are_known_clean` holds those, the lender's `match` with two fields
    /// among them); and a part beside it under `&&` that reads no field `from facts` is refused.
    #[test]
    fn a_fact_says_what_a_field_from_facts_equals() {
        let fact = "(command.card_use == CardUse::Taken) == members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            })";
        let walk = "members.any(|member| match member {\n                Joined(held) | Rewarded(held) => held.card == command.card,\n                NotJoined => false,\n            })";
        let valued =
            format!("command.card_use == if {walk} {{ CardUse::Taken }} else {{ CardUse::Free }}");
        let branches = format!(
            "if command.card <= command.card {{ (command.card_use == CardUse::Taken) == {walk} }} else {{ ((command.card_use == CardUse::Taken) == {walk}) }}"
        );
        for written in [valued.as_str(), branches.as_str()] {
            let found = changed("grammar", "lib.rs", &[(fact, written)], "known");
            assert!(found.is_empty(), "{written}: {found:#?}");
        }
        let beside = format!("({fact}) && {walk}");
        let found = changed("grammar", "lib.rs", &[(fact, &beside)], "known");
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(
            found[0]
                .message
                .contains("this part of the fact reads no field `from facts`"),
            "{found:#?}"
        );
    }

    /// A fact determines each field `from facts` on every way through it, so that one value of
    /// each is true and the unit of work reads it: the lender's `AcceptOffer` as it was written
    /// before facts were read, with `true` for the states nobody applied in, an arm that says
    /// nothing of `room`, and a field said twice under `&&`, are each refused at the place.
    #[test]
    fn a_fact_determines_each_field_from_facts_on_every_way_through_it() {
        let file = "application/context.rs";
        let whole = domain_files("lender").expect("the lender's files");
        let text = &whole
            .iter()
            .find(|(path, _)| path.ends_with(file))
            .expect("the lender's applications")
            .1;
        let start = text
            .find("((command.open_loans == OpenLoans::HasOne) == match applications.get(id) {")
            .expect("the fact of `AcceptOffer`");
        let end = text[start..]
            .find("),\n            proved by lemma_accepting_an_offer_keeps_the_invariants,")
            .expect("the end of the fact")
            + start
            + 1;
        let fact = &text[start..end];
        let room = &fact[fact.find("((command.room").expect("the fact of the room")..];
        // On the side of the value, `true` is a value: the arm says the applicant has a loan.
        let found = changed(
            "lender",
            file,
            &[(
                "                Some(NotApplied) | None => false,\n            })",
                "                Some(NotApplied) | None => true,\n            })",
            )],
            "known",
        );
        assert!(found.is_empty(), "{found:#?}");
        let before = "match applications.get(id) {\n                Some(Offered(application)) =>\n                    ((command.open_loans == OpenLoans::HasOne) == loans.any(|loan| match loan {\n                        Outstanding(open) => open.borrower == application.applicant,\n                        NotOpened | Closed => false,\n                    }))\n                    && ((command.room == BookRoom::HasRoom)\n                        == (book.receivable.debit.can_add(application.terms.principal)\n                            && book.cash.credit.can_add(application.terms.principal))),\n                Some(AwaitingKyc(application)) | Some(Scoring(application)) | Some(AwaitingDecision(application))\n                | Some(Accepted(application)) | Some(Declined(application)) | Some(Expired(application)) =>\n                    (command.open_loans == OpenLoans::HasOne) == loans.any(|loan| match loan {\n                        Outstanding(open) => open.borrower == application.applicant,\n                        NotOpened | Closed => false,\n                    }),\n                Some(NotApplied) | None => SILENT,\n            }";
        let refused = |written: &str, said: &str, holding: &str| {
            let found = changed("lender", file, &[(fact, written)], "known");
            assert_eq!(found.len(), 1, "{written}\n{found:#?}");
            assert!(
                found[0]
                    .message
                    .contains("`AcceptOffer` declares `open_loans` and `room` `from facts`")
                    && found[0].message.contains(said),
                "{said}\n{found:#?}"
            );
            // The line of the fact's first line, and the line in the fact where it is told.
            let first = text[..start].lines().count();
            let offset = written
                .lines()
                .collect::<Vec<_>>()
                .iter()
                .rposition(|l| l.contains(holding))
                .expect("the line told");
            assert_eq!(found[0].line, first + offset, "{holding}\n{found:#?}");
        };
        // As the lender wrote it before its facts were read: `true` where nobody applied, and,
        // in every state but the offer, nothing of the room.
        refused(
            &before.replace("SILENT", "true"),
            "`true` here says nothing of `command.open_loans` and `command.room`",
            "Some(NotApplied) | None => true,",
        );
        refused(
            &before.replace(
                "SILENT",
                "(command.open_loans == OpenLoans::HasOne) == loans.any(|loan| match loan {\n                        Outstanding(open) => open.borrower == command.by,\n                        NotOpened | Closed => false,\n                    })",
            ),
            "this arm says nothing of `command.room`, which the fact says in another",
            "Some(AwaitingKyc(application)) | Some(Scoring(application))",
        );
        refused(
            &format!("{fact}\n                && {room}"),
            "the fact says what `command.room` equals twice on one way through it",
            "                && ((command.room == BookRoom::HasRoom) == match applications.get(id) {",
        );
    }

    /// `(command.f == Case) == <condition>` says what the field is where the condition is false
    /// only on a choice of two variants that carry nothing: with a third variant of the lender's
    /// `PanUse`, the fact of `Register` is refused at its field, with the variants named and the
    /// forms that say what it equals in every case.
    #[test]
    fn a_fact_says_one_case_of_a_choice_of_two_only() {
        let found = changed(
            "lender",
            "facts.rs",
            &[("PanUse { Free, Taken }", "PanUse { Free, Taken, Reserved }")],
            "known",
        );
        assert_eq!(found.len(), 1, "{found:#?}");
        let message = &found[0].message;
        for part in [
            "`Register` declares `taken` `from facts`",
            "`(command.taken == PanUse::Taken) == <condition>` says when `command.taken` is `PanUse::Taken`, and `PanUse` has 3 variants, `Free`, `Taken` and `Reserved`: where the condition is false the field may be any of the others",
            "`command.taken == match t.get(k) { Some(State) => PanUse::Taken, .. }`",
            "`command.taken == if <condition> { PanUse::Taken } else { .. }`",
        ] {
            assert!(message.contains(part), "{part}\n{found:#?}");
        }
        assert!(found[0].path.ends_with("person.rs"), "{found:#?}");
    }

    /// A command with a field `from facts` is external only: an `internal` row and a row of
    /// `policies` that issues it are each refused.
    #[test]
    fn a_field_from_facts_is_refused_in_an_internal_command() {
        let found = changed(
            "grammar",
            "lib.rs",
            &[(
                "    Take { amount: Money } creates Payment;",
                "    Take { amount: Money from facts } creates Payment;",
            )],
            "known",
        );
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(
            found.iter().any(|f| f
                .message
                .contains("facts enter only with an external command")
                && f.message.contains("route `Take` `external`")),
            "{found:#?}"
        );
        assert!(
            found
                .iter()
                .any(|f| f.message.contains("and a row of `policies` issues it")),
            "{found:#?}"
        );
    }

    /// A command that changes an aggregate no arrow leads back to the initial state of names that
    /// state nowhere: a row of `decide` that names it is shown without it, and an arrow from it
    /// and an example given it are refused.
    #[test]
    fn a_command_that_changes_names_no_initial_state() {
        let row = changed(
            "shop",
            "lib.rs",
            &[(
                "        Paid | Closed => nothing,\n",
                "        NotPlaced | Paid | Closed => nothing,\n",
            )],
            "known",
        );
        assert_eq!(row.len(), 1, "{row:#?}");
        assert!(
            row[0]
                .message
                .contains("`decide` of `RecordPayment` names `NotPlaced`")
                && row[0]
                    .message
                    .contains("the frame rejects it where no `Order` stands under its key")
                && row[0]
                    .message
                    .contains("delete `NotPlaced` from this row, `Paid | Closed => nothing,`"),
            "{row:#?}"
        );
        let arrow = changed(
            "shop",
            "lib.rs",
            &[(
                "        ClosedOnLastAttempt:    Open => Closed,",
                "        ClosedOnLastAttempt:    Open | NotPlaced => Closed,",
            )],
            "known",
        );
        assert!(
            arrow.iter().any(|f| f
                .message
                .contains("the arrow of `ClosedOnLastAttempt` starts from `NotPlaced`")),
            "{arrow:#?}"
        );
        let example = changed(
            "shop",
            "lib.rs",
            &[(
                "        Paid:                   given open, when RecordPayment",
                "        Paid:                   given NotPlaced, when RecordPayment",
            )],
            "known",
        );
        assert!(
            example.iter().any(|f| f
                .message
                .contains("the example of `Paid` is given `NotPlaced`")),
            "{example:#?}"
        );
        // Where an arrow leads back to the initial state, the frame meets it, and `decide` names it.
        let met = changed(
            "shop",
            "lib.rs",
            &[(
                "        ClosedOnLastAttempt:    Open => Closed,",
                "        ClosedOnLastAttempt:    Open => NotPlaced,",
            )],
            "known",
        );
        assert!(
            met.iter().any(|f| f
                .message
                .contains("`decide` of `RecordPayment` says nothing of `NotPlaced`")),
            "{met:#?}"
        );
    }

    /// The repository this crate is developed in, copied into `to`, without what is built.
    fn copy_into(to: &Path) -> Result<()> {
        let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let skipped = ["target", ".git", ".verus"];
        let walk = walkdir::WalkDir::new(&from)
            .into_iter()
            .filter_entry(|e| !skipped.iter().any(|s| e.file_name() == *s));
        for entry in walk {
            let entry = entry?;
            let target = to.join(entry.path().strip_prefix(&from)?);
            if entry.file_type().is_dir() {
                std::fs::create_dir_all(&target)?;
            } else if entry.file_type().is_file() {
                std::fs::copy(entry.path(), &target)?;
            }
        }
        Ok(())
    }

    /// What one row met in a copy: every finding of the gate `rules`, in the order it prints
    /// them, and the texts of the edited files as the edits left them.
    struct Met {
        findings: Vec<Finding>,
        texts: Vec<(&'static str, String)>,
    }

    /// Makes the edits of `mistake` in `copy`, reads the findings of the gate `rules` on its
    /// example as `trustbelt check -p <example>` does, and puts the copy back. A row that edits a
    /// manifest reads the workspace again; the lock file is put back with it.
    fn made(copy: &Path, workspace: &Workspace, mistake: &Mistake) -> Result<Met> {
        let mut kept: Vec<(PathBuf, String)> = Vec::new();
        let mut texts: Vec<(&'static str, String)> = Vec::new();
        for edit in mistake.edits {
            if !texts.iter().any(|(file, _)| *file == edit.file) {
                let path = copy.join(edit.file);
                let text = std::fs::read_to_string(&path)?;
                kept.push((path, text.clone()));
                texts.push((edit.file, text));
            }
            let text = &mut texts
                .iter_mut()
                .find(|(file, _)| *file == edit.file)
                .context("no text")?
                .1;
            anyhow::ensure!(
                text.matches(edit.old).count() == 1,
                "{} no longer holds exactly once the text this mistake changes:\n{}\nbring the \
                 mistake in line with the example",
                edit.file,
                edit.old
            );
            *text = text.replacen(edit.old, edit.new, 1);
        }
        let manifest = mistake.edits.iter().any(|e| e.file.ends_with("Cargo.toml"));
        if manifest {
            let lock = copy.join("Cargo.lock");
            kept.push((lock.clone(), std::fs::read_to_string(&lock)?));
        }
        for (file, text) in &texts {
            std::fs::write(copy.join(file), text)?;
        }
        let read = (|| -> Result<Vec<Finding>> {
            let again;
            let workspace = if manifest {
                again = Workspace::at(copy)?;
                &again
            } else {
                workspace
            };
            let package = workspace
                .members()
                .into_iter()
                .find(|p| p.name.as_str() == mistake.example.package())
                .context("the example is a member")?;
            let kind = workspace.kind(package).context("the example is held")?;
            let (whole, crates) = crate::check::rules_findings(workspace, &[(package, kind)])?;
            Ok(whole
                .into_iter()
                .chain(crates.into_iter().flat_map(|(_, _, found)| found))
                .collect())
        })();
        for (path, text) in &kept {
            std::fs::write(path, text)?;
        }
        Ok(Met {
            findings: read?,
            texts,
        })
    }

    /// What is wrong with what a row met against the table: its first finding at another place
    /// or by another rule.
    fn held(mistake: &Mistake, met: &Met, copy: &Path) -> Result<Vec<String>> {
        let mut wrong = Vec::new();
        let Some(first) = met.findings.first() else {
            return Ok(vec!["no finding".to_string()]);
        };
        let (file, _, _) = mistake.at;
        let text = match met.texts.iter().find(|(edited, _)| *edited == file) {
            Some((_, text)) => text.clone(),
            None => std::fs::read_to_string(copy.join(file))?,
        };
        match matrix::line_of(&text, mistake.at) {
            Some(line) if first.path == Path::new(file) && first.line == line => {}
            Some(line) => wrong.push(format!(
                "it stands at {}:{}, not at {file}:{line}",
                first.path.display(),
                first.line
            )),
            None => wrong.push(format!(
                "`{}` (after `{}`) is not a line of {file} once the edits are made",
                mistake.at.2, mistake.at.1
            )),
        }
        if first.rule != mistake.by {
            wrong.push(format!("it is `{}`, not `{}`", first.rule, mistake.by));
        }
        Ok(wrong)
    }

    /// Every row of the matrix the gate `rules` stops meets its first finding as the table says,
    /// and as `tests/mistakes.txt` keeps it; and a rule whose finding never stands first is met
    /// in its row's findings.
    #[test]
    fn every_mistake_the_rules_stop_is_met_as_the_matrix_says() -> Result<()> {
        let rows: Vec<&'static Mistake> =
            MISTAKES.iter().filter(|m| m.gate == Gate::Rules).collect();
        let root = tempfile::tempdir()?;
        let copies: Vec<PathBuf> = (0..COPIES)
            .map(|index| root.path().join(index.to_string()))
            .collect();
        let met: Vec<(&'static Mistake, Result<Met>, &Path)> = std::thread::scope(|scope| {
            let rows = &rows;
            let running: Vec<_> = copies
                .iter()
                .enumerate()
                .map(|(index, copy)| {
                    scope.spawn(move || {
                        let share = rows.iter().skip(index).step_by(COPIES).copied();
                        let workspace = copy_into(copy).and_then(|()| Workspace::at(copy));
                        share
                            .map(|mistake| {
                                let met = match &workspace {
                                    Ok(workspace) => made(copy, workspace, mistake),
                                    Err(error) => Err(anyhow::anyhow!("{error:#}")),
                                };
                                (mistake, met, copy.as_path())
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            running
                .into_iter()
                .flat_map(|handle| handle.join().unwrap_or_default())
                .collect()
        });
        assert_eq!(
            met.len(),
            rows.len(),
            "a copy stopped before its rows were made"
        );
        let mut wrong = Vec::new();
        let mut now: Vec<(&Mistake, String)> = Vec::new();
        for (mistake, met, copy) in &met {
            match met {
                Err(error) => wrong.push(format!("{}: {error:#}", mistake.name)),
                Ok(met) => {
                    for what in held(mistake, met, copy)? {
                        wrong.push(format!("{}: {what}", mistake.name));
                    }
                    let words = met.findings.first().map_or(String::new(), |first| {
                        matrix::spaced(&first.message).replace(&format!("{}/", copy.display()), "")
                    });
                    now.push((mistake, words));
                }
            }
        }
        for later in matrix::LATER {
            let ran = met
                .iter()
                .find(|(mistake, _, _)| mistake.name == later.row)
                .and_then(|(_, met, _)| met.as_ref().ok())
                .context("a row of `LATER` is a row the gate `rules` stops")?;
            let (file, _, _) = later.at;
            let line = ran
                .texts
                .iter()
                .find(|(edited, _)| *edited == file)
                .and_then(|(_, text)| matrix::line_of(text, later.at));
            let found = ran.findings.iter().any(|f| {
                f.rule == later.rule
                    && f.path == Path::new(file)
                    && Some(f.line) == line
                    && later
                        .says
                        .iter()
                        .all(|says| matrix::spaced(&f.message).contains(&matrix::spaced(says)))
            });
            if !found {
                wrong.push(format!(
                    "{}: its findings hold none of `{}` at {file}:{} that says {:?}: {:#?}",
                    later.row,
                    later.rule,
                    line.map_or("?".to_string(), |l| l.to_string()),
                    later.says,
                    ran.findings
                ));
            }
        }
        now.sort_by_key(|(m, _)| MISTAKES.iter().position(|n| std::ptr::eq(n, *m)));
        wrong.extend(matrix::against_kept(
            Path::new(env!("CARGO_MANIFEST_DIR")),
            &now,
        ));
        assert!(
            wrong.is_empty(),
            "{} rows of the matrix are not met as it says; bring the matrix in line with the tool, \
             or the tool with the matrix:\n\n{}",
            wrong.len(),
            wrong.join("\n\n")
        );
        Ok(())
    }

    /// The frame's reasons to put a command off are the variants of `policy::Deferral`.
    #[test]
    fn the_reasons_to_put_off_are_the_frames() -> Result<()> {
        let policy = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../trustbelt-domain/src/policy.rs"),
        )?;
        let start = policy
            .find("pub enum Deferral {")
            .context("the frame's `Deferral`")?;
        let body = &policy[start..];
        let body = &body[..body.find("\n}").context("its end")?];
        let variants: Vec<&str> = body
            .lines()
            .skip(1)
            .map(str::trim)
            .filter(|line| !line.starts_with("///") && !line.is_empty())
            .map(|line| line.trim_end_matches(','))
            .collect();
        assert_eq!(variants, trustbelt_dsl::DEFERRALS);
        Ok(())
    }
}

#[cfg(test)]
mod shared_tests {
    use super::*;
    use anyhow::{Context, Result};

    /// A member of the scratch workspace: its name, its dependencies and its files. Each is
    /// proved, and a member whose name ends in `-application` is an application crate.
    type Member<'a> = (&'a str, &'a [&'a str], &'a [(&'a str, &'a str)]);

    /// A workspace of crates in a scratch directory, each `(name, its dependencies, its files)`,
    /// with every package as `cargo metadata` reads it, by name.
    fn crates(members: &[Member]) -> Result<(tempfile::TempDir, BTreeMap<String, Package>)> {
        let dir = tempfile::tempdir()?;
        let names: Vec<String> = members
            .iter()
            .map(|(name, _, _)| format!("{name:?}"))
            .collect();
        std::fs::write(
            dir.path().join("Cargo.toml"),
            format!(
                "[workspace]\nresolver = \"3\"\nmembers = [{}]\n\n[workspace.lints.rust]\n\
                 unsafe_code = \"forbid\"\n",
                names.join(", ")
            ),
        )?;
        for (name, dependencies, files) in members {
            let member = dir.path().join(name);
            let dependencies: Vec<String> = dependencies
                .iter()
                .map(|dependency| format!("{dependency} = {{ path = \"../{dependency}\" }}"))
                .collect();
            std::fs::create_dir_all(&member)?;
            let layer = if name.ends_with("-application") {
                "\n[package.metadata.trustbelt]\nlayer = \"application\"\n"
            } else {
                ""
            };
            std::fs::write(
                member.join("Cargo.toml"),
                format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\n\
                     [dependencies]\n{}\n\n[package.metadata.verus]\nverify = true\n{layer}\n\
                     [lints]\nworkspace = true\n",
                    dependencies.join("\n")
                ),
            )?;
            for (path, text) in *files {
                let path = member.join(path);
                std::fs::create_dir_all(path.parent().context("no parent")?)?;
                std::fs::write(path, text)?;
            }
        }
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(dir.path())
            .no_deps()
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let packages = metadata
            .packages
            .iter()
            .map(|package| (package.name.to_string(), package.clone()))
            .collect();
        Ok((dir, packages))
    }

    const VALUES: &str = r#"use trustbelt_macros::value_objects;
use vstd::prelude::*;

value_objects! {
    /// Who a customer is, the same in every context.
    CustomerId(u64);

    /// A sum of money, in cents.
    Money(u64) {
        const LIMIT = 100000;
        fn at_most(self, other: Money) -> bool { self <= other }
    }
}

verus! {

/// Whether a sum may be charged without a person looking at it.
pub open spec fn within_limit(amount: Money) -> bool {
    amount.spec_at_most(Money::LIMIT)
}

/// Whether the sum is nothing: no block of this crate calls it, and a context may.
pub open spec fn is_nothing(amount: Money) -> bool {
    amount.spec_at_most(Money::LIMIT) && !amount.spec_at_most(Money::LIMIT)
}

pub open spec fn undocumented(amount: Money) -> bool {
    amount.spec_at_most(Money::LIMIT)
}

} // verus!
"#;

    const DESK: &str = r#"#[cfg(verus_only)]
use values::within_limit;
use values::{CustomerId, Money};
use trustbelt_macros::aggregate;

aggregate! {
    /// A charge of a customer.
    Ticket {
        /// Open, for a customer and a sum within the limit.
        Open { customer: CustomerId, amount: Money } invariant within_limit(amount) refuses { customer: CustomerId(1), amount: Money(100001) },
        /// Closed for good.
        Closed,
    }
    handles: Reopen,
    initial: Closed,
    terminal: none,
    may become {
        Open => itself | Closed,
        Closed => itself,
    }
}
"#;

    /// The findings of the rules this test speaks of, `(rule, path, line)`, and their messages.
    fn of_interest(found: &[Finding]) -> (Vec<(&str, String, usize)>, Vec<&str>) {
        let kept: Vec<&Finding> = found
            .iter()
            .filter(|f| {
                ["literals", "inside", "hidden", "named", "taken", "manifest"].contains(&f.rule)
                    && !f.message.contains("depends on `vstd`")
                    && !f.message.contains("trustbelt-")
            })
            .collect();
        (
            kept.iter()
                .map(|f| (f.rule, f.path.display().to_string(), f.line))
                .collect(),
            kept.iter().map(|f| f.message.as_str()).collect(),
        )
    }

    /// A context reads the values of the crate of shared values it depends on as its own: their
    /// numbers in example data, a helper imported for proofs alone, and a helper the crate offers
    /// and no block of its own calls. Without the dependency read, the same text is refused.
    #[test]
    fn a_context_reads_the_values_of_a_crate_of_shared_values_as_its_own() -> Result<()> {
        let (dir, packages) = crates(&[
            ("values", &[], &[("src/lib.rs", VALUES)]),
            ("desk", &["values"], &[("src/lib.rs", DESK)]),
        ])?;
        let root = dir.path().canonicalize()?;
        let values = packages.get("values").context("values")?;
        let desk = packages.get("desk").context("desk")?;

        let found = check_crate(
            values,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[],
            &root,
        )?;
        let (found, messages) = of_interest(&found);
        assert_eq!(
            found,
            [("named", "values/src/lib.rs".to_string(), 27)],
            "{messages:#?}"
        );
        assert!(
            messages[0].starts_with(
                "`spec fn undocumented` is a statement: a crate of shared values offers"
            ),
            "{messages:#?}"
        );

        let found = check_crate(
            desk,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[values],
            &root,
        )?;
        let (found, messages) = of_interest(&found);
        assert!(found.is_empty(), "{found:?} {messages:#?}");

        let alone = check_crate(
            desk,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[],
            &root,
        )?;
        let (alone, messages) = of_interest(&alone);
        assert_eq!(
            alone,
            [
                ("hidden", "desk/src/lib.rs".to_string(), 2),
                ("literals", "desk/src/lib.rs".to_string(), 10),
                ("literals", "desk/src/lib.rs".to_string(), 10),
            ],
            "{messages:#?}"
        );
        Ok(())
    }

    /// A domain crate depends on crates of shared values alone: one that holds a block of a
    /// bounded context is refused at its line of the manifest, with what to do instead.
    #[test]
    fn a_context_does_not_depend_on_a_crate_that_holds_an_aggregate() -> Result<()> {
        let (dir, packages) = crates(&[
            ("values", &[], &[("src/lib.rs", VALUES)]),
            ("desk", &["values"], &[("src/lib.rs", DESK)]),
            ("help", &["desk"], &[("src/lib.rs", "use desk as _;\n")]),
        ])?;
        let root = dir.path().canonicalize()?;
        let desk = packages.get("desk").context("desk")?;
        let help = packages.get("help").context("help")?;
        let found = check_crate(
            help,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[desk],
            &root,
        )?;
        let manifest: Vec<&Finding> = found
            .iter()
            .filter(|f| f.rule == "manifest" && f.message.starts_with("depends on `desk`, a"))
            .collect();
        assert_eq!(manifest.len(), 1, "{found:#?}");
        assert_eq!(manifest[0].line, 7, "{found:#?}");
        assert!(
            manifest[0].message.starts_with(
                "depends on `desk`, a domain crate that holds `aggregate!` `Ticket` at \
                 desk/src/lib.rs:6: a bounded context does not read another's aggregates"
            ),
            "{}",
            manifest[0].message
        );
        assert!(
            manifest[0]
                .message
                .contains("a crate of `value_objects!` alone")
        );
        Ok(())
    }

    /// An application crate as its author writes it, by hand inside `verus!`, modelled on the
    /// frame's own `application.rs`: a `Said` of the desk, a port of its own, and imports for
    /// proofs alone under `#[cfg(verus_only)]`, from the frame and from the domain crate below it.
    const DESK_APPLICATION: &str = r#"//! What a customer of the help desk says, and the desk's post.

use desk::{Ticket, TicketId};
#[cfg(verus_only)]
use desk::DeskInvariant;
use trustbelt_domain::application::{Asked, Outside, Said};
#[cfg(verus_only)]
use trustbelt_domain::context::BoundedContext;
use vstd::prelude::*;

verus! {

/// The post of the desk: a port, which a plain crate implements.
pub trait Post {
    fn send(&mut self, ticket: TicketId);
}

/// Whether a desk holds no broken invariant: for proofs alone.
pub open spec fn kept<C: BoundedContext>(context: C, invariant: DeskInvariant) -> bool {
    context.sound()
}

/// A ticket, read: no proof needs more of it.
pub fn read(ticket: Ticket) -> Ticket {
    ticket
}

} // verus!
"#;

    /// An application crate above a domain crate passes every rule: it depends on the frame and
    /// on domain crates, whatever they hold, imports for proofs alone from them, and implements
    /// `Said` and `Outside`; the same files read as a domain crate break `blocks`. Each way its
    /// manifest goes wrong is refused at its line: the frame's blocks, a crate of the world, and
    /// a domain crate below an application crate.
    #[test]
    fn an_application_crate_stands_above_the_domain_crates_it_depends_on() -> Result<()> {
        let (dir, packages) = crates(&[
            ("values", &[], &[("src/lib.rs", VALUES)]),
            ("desk", &["values"], &[("src/lib.rs", DESK)]),
            (
                "desk-application",
                &["desk", "values"],
                &[("src/lib.rs", DESK_APPLICATION)],
            ),
        ])?;
        let root = dir.path().canonicalize()?;
        let values = packages.get("values").context("values")?;
        let desk = packages.get("desk").context("desk")?;
        let application = packages.get("desk-application").context("application")?;
        assert_eq!(
            crate::workspace::kind(application, true, false),
            Some(Kind::Application)
        );
        let domain = BTreeSet::from(["values", "desk"]);
        let applications = BTreeSet::from(["desk-application"]);
        let found = check_crate(
            application,
            Kind::Application,
            &domain,
            &applications,
            &[desk, values],
            &root,
        )?;
        // `vstd` and the frame are not members of the scratch workspace, so the dependencies
        // the crate does not name are all it is told of.
        assert!(found.is_empty(), "{found:#?}");
        // Without the domain crates it depends on, its imports for proofs alone come from
        // nowhere the rule `hidden` knows.
        let alone = check_crate(
            application,
            Kind::Application,
            &domain,
            &applications,
            &[],
            &root,
        )?;
        let hidden: Vec<usize> = alone
            .iter()
            .filter(|f| f.rule == "hidden")
            .map(|f| f.line)
            .collect();
        assert_eq!(hidden, [5], "{alone:#?}");
        // Read as a domain crate, what an application crate writes by hand is refused.
        let as_domain = check_crate(
            application,
            Kind::Domain,
            &domain,
            &BTreeSet::new(),
            &[],
            &root,
        )?;
        assert!(
            as_domain.iter().any(|f| f.rule == "blocks"),
            "{as_domain:#?}"
        );

        // A domain crate below an application crate is refused at the line of the dependency.
        let (dir, packages) = crates(&[
            ("desk-application", &[], &[("src/lib.rs", DESK_APPLICATION)]),
            ("desk", &["desk-application"], &[("src/lib.rs", DESK)]),
        ])?;
        let root = dir.path().canonicalize()?;
        let desk = packages.get("desk").context("desk")?;
        let found = check_crate(
            desk,
            Kind::Domain,
            &BTreeSet::new(),
            &applications,
            &[],
            &root,
        )?;
        let manifest: Vec<&Finding> = found.iter().filter(|f| f.rule == "manifest").collect();
        assert_eq!(manifest.len(), 1, "{found:#?}");
        assert_eq!(manifest[0].line, 7, "{found:#?}");
        assert_eq!(
            manifest[0].message,
            "depends on `desk-application`, an application crate; the layers stand one way, the \
             application above the domain, so that no rule of the business rests on the code \
             that connects it to the world: delete the dependency, move what both need into this \
             crate or a crate of shared values, and let `desk-application` depend on it"
        );
        Ok(())
    }

    /// The manifest of an application crate: the frame's blocks are refused with why, and so is
    /// a crate of the world, with where the world comes in; `layer` is no key `manifest` refuses.
    #[test]
    fn an_application_crate_depends_on_the_frame_and_domain_crates_alone() -> Result<()> {
        let dir = tempfile::tempdir()?;
        std::fs::write(
            dir.path().join("Cargo.toml"),
            "[workspace]\nmembers = [\"desk-application\"]\n\n[workspace.lints.rust]\n\
             unsafe_code = \"forbid\"\n",
        )?;
        let member = dir.path().join("desk-application");
        std::fs::create_dir_all(member.join("src"))?;
        std::fs::write(member.join("src/lib.rs"), "")?;
        std::fs::write(
            member.join("Cargo.toml"),
            format!(
                "[package]\nname = \"desk-application\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
                 [dependencies]\nvstd = \"=0.0.0-2026-11-01-0251\"\ntrustbelt-domain = \"=0.1.0\"\n\
                 trustbelt-macros = \"=0.1.0\"\nchrono = \"0.4\"\ndesk-domain = \"0.1.0\"\n\n\
                 {}\n\n[lints]\nworkspace = true\n",
                crate::workspace::APPLICATION_LINES
            ),
        )?;
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(&member)
            .no_deps()
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let package = metadata.packages.first().context("no package")?;
        let found = manifest(
            package,
            Kind::Application,
            &BTreeSet::from(["desk-domain"]),
            &BTreeSet::from(["desk-application"]),
        );
        let mut found = found;
        found.sort_by_key(|f| f.line);
        let lines: Vec<usize> = found.iter().map(|f| f.line).collect();
        assert_eq!(lines, [9, 10], "{found:#?}");
        assert_eq!(
            found[0].message,
            "depends on `trustbelt-macros`, the crate of the frame's blocks; an application \
             crate is written by hand inside `verus!`, and the forms of an application are not \
             built: delete the dependency, and write the domain it needs in the blocks of a \
             domain crate it depends on"
        );
        assert_eq!(
            found[1].message,
            "depends on `chrono`; an application crate depends only on vstd, trustbelt-domain \
             and the workspace's domain crates: let what it needs of the world arrive through a \
             trait it declares, which a plain crate implements"
        );
        Ok(())
    }

    /// A value of a crate of shared values imported by name into a file whose block declares that
    /// name again is refused at the import, before rustc says it is defined twice.
    #[test]
    fn a_shared_value_imported_and_declared_again_is_refused_at_the_import() -> Result<()> {
        let again = DESK.replace(
            "use trustbelt_macros::aggregate;\n",
            "use trustbelt_macros::{aggregate, value_objects};\n\nvalue_objects! {\n    /// A sum, \
             again.\n    Money(u64);\n}\n",
        );
        let (dir, packages) = crates(&[
            ("values", &[], &[("src/lib.rs", VALUES)]),
            ("desk", &["values"], &[("src/lib.rs", &again)]),
        ])?;
        let root = dir.path().canonicalize()?;
        let values = packages.get("values").context("values")?;
        let desk = packages.get("desk").context("desk")?;
        let found = check_crate(
            desk,
            Kind::Domain,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &[values],
            &root,
        )?;
        let taken: Vec<&Finding> = found.iter().filter(|f| f.rule == "taken").collect();
        assert_eq!(taken.len(), 1, "{found:#?}");
        assert_eq!(taken[0].line, 3);
        assert!(
            taken[0].message.starts_with(
                "`use values::Money` brings in `Money`, a value of `values` \
                 (values/src/lib.rs:9), and at line 8 `value_objects!` declares `Money` too"
            ),
            "{}",
            taken[0].message
        );
        Ok(())
    }
}
