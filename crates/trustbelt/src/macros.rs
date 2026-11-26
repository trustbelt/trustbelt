//! The rule `macros`: the frame's macros a workspace builds its blocks with are the ones this
//! tool was built with.
//!
//! The rules, `trustbelt expand` and the document read what each block becomes as this tool's
//! own `trustbelt-dsl` expands it; the compiler, and so Verus, expands it with the
//! `trustbelt-macros` and the `trustbelt-dsl` the workspace builds on. The two are one expansion
//! only when they are one text. So the files of each such crate are read where cargo builds it
//! from, the directory `cargo metadata` names for it, which is a member's directory for a path
//! dependency and the source cargo unpacked for a release from crates.io, held to its checksum
//! in the lockfile: what is read there is what is compiled, however the crate reached the
//! workspace. `trustbelt-dsl` is compared byte for byte with the files this tool's copy was built
//! from (`trustbelt_dsl::FILES`); `trustbelt-macros`, which only hands each block to the function
//! of its name in `trustbelt-dsl`, is held to that form, its doc comments aside, and to a
//! manifest that makes it a procedural-macro library depending on that `trustbelt-dsl` alone.

use cargo_metadata::{DependencyKind, Metadata, Package, PackageId, TargetKind};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::blocks::BLOCKS;
use crate::rules::{CRATES_IO, Finding};
use crate::workspace::{BLOCK_MACROS, rust_files};

/// The library the macros hand each block to.
const DSL: &str = "trustbelt-dsl";

/// The findings of `macros` in a workspace whose graph `cargo metadata` resolved, with paths
/// relative to `root` where they lie under it: each `trustbelt-macros` of the graph, and the
/// `trustbelt-dsl` it builds on.
pub fn findings(metadata: &Metadata, root: &Path) -> Vec<Finding> {
    let mut findings = Vec::new();
    let mut compared: BTreeSet<&PackageId> = BTreeSet::new();
    for macros in metadata
        .packages
        .iter()
        .filter(|p| p.name.as_str() == BLOCK_MACROS)
    {
        let dsl = dsl_of(metadata, macros);
        let advice = advice(dsl.unwrap_or(macros));
        findings.extend(form(macros, &advice));
        match dsl {
            Some(dsl) if compared.insert(&dsl.id) => {
                findings.extend(compare(dsl, &trustbelt_dsl::FILES, &advice));
            }
            Some(_) => {}
            None => findings.push(Finding {
                rule: "macros",
                path: macros.manifest_path.as_std_path().to_path_buf(),
                line: 1,
                message: format!(
                    "`{BLOCK_MACROS} {}` builds on no `{DSL}`, so it does not expand the blocks \
                     as the frame's macros do; {advice}",
                    macros.version
                ),
            }),
        }
    }
    for finding in &mut findings {
        if let Ok(relative) = finding.path.strip_prefix(root) {
            finding.path = relative.to_path_buf();
        }
    }
    findings
}

/// The `trustbelt-dsl` the graph resolved for this `trustbelt-macros`.
fn dsl_of<'a>(metadata: &'a Metadata, macros: &Package) -> Option<&'a Package> {
    let node = metadata
        .resolve
        .as_ref()?
        .nodes
        .iter()
        .find(|node| node.id == macros.id)?;
    node.deps
        .iter()
        .filter_map(|dep| metadata.packages.iter().find(|p| p.id == dep.pkg))
        .find(|p| p.name.as_str() == DSL)
}

/// What to do when the workspace's macros are not this tool's: build the tool from the
/// workspace's source when the macros are its members, or install the release the lockfile
/// names when they come from crates.io.
fn advice(package: &Package) -> String {
    match package.source.as_ref().map(|s| s.repr.as_str()) {
        None => "build the tool from this workspace's source and run that build: in the \
                 repository of the frame, `cargo run -q -p trustbelt -- <command>`"
            .into(),
        Some(CRATES_IO) => format!(
            "install the release of the tool built with `{} {}`, the release this workspace's \
             lockfile names, and run that one: `cargo install trustbelt --version ={} --locked`; \
             a tool built from a checkout of the frame's repository reads that checkout's copy, \
             whose manifest cargo rewrites when it publishes the crate",
            package.name, package.version, package.version
        ),
        Some(other) => format!(
            "depend on the frame's macros from crates.io (`{}` comes from `{other}`), then \
             install the release of the tool built with them",
            package.name
        ),
    }
}

/// The finding of `macros` at a file.
fn finding(path: &Path, line: usize, message: String) -> Finding {
    Finding {
        rule: "macros",
        path: path.to_path_buf(),
        line,
        message,
    }
}

/// The findings of `macros` in a `trustbelt-dsl`: each file of `expected` that its directory
/// does not hold as written there, and each `.rs` file it holds that `expected` does not.
pub fn compare(dsl: &Package, expected: &[(&str, &str)], advice: &str) -> Vec<Finding> {
    let Some(dir) = dsl.manifest_path.parent().map(|d| d.as_std_path()) else {
        return Vec::new();
    };
    let named = format!("`{DSL} {}`", dsl.version);
    let because = "so the rules, `trustbelt expand` and `trustbelt document` would read another \
                   expansion of the blocks than the one the compiler builds and Verus proves";
    let mut findings = Vec::new();
    for (relative, text) in expected {
        let path = dir.join(relative);
        match std::fs::read_to_string(&path) {
            Ok(read) if read == *text => {}
            Ok(read) => {
                let line = first_difference(&read, text);
                findings.push(finding(
                    &path,
                    line,
                    format!(
                        "{named}, which this workspace builds its blocks with, is not the one \
                         this tool was built with: this file differs from that one's from line \
                         {line}, {because}; {advice}"
                    ),
                ));
            }
            Err(_) => findings.push(finding(
                &path,
                1,
                format!(
                    "{named}, which this workspace builds its blocks with, is not the one this \
                     tool was built with: it has no `{relative}`, which that one has, {because}; \
                     {advice}"
                ),
            )),
        }
    }
    let known: BTreeSet<PathBuf> = expected.iter().map(|(path, _)| dir.join(path)).collect();
    for path in rust_files(dsl).unwrap_or_default() {
        if !known.contains(&path) {
            findings.push(finding(
                &path,
                1,
                format!(
                    "{named}, which this workspace builds its blocks with, is not the one this \
                     tool was built with: that one has no such file, {because}; {advice}"
                ),
            ));
        }
    }
    findings
}

/// The first line at which two texts differ, counted from 1.
fn first_difference(read: &str, expected: &str) -> usize {
    let mut read_lines = read.lines();
    let mut expected_lines = expected.lines();
    let mut line = 1;
    loop {
        match (read_lines.next(), expected_lines.next()) {
            (Some(a), Some(b)) if a == b => line += 1,
            (None, None) => return line,
            (Some(_) | None, Some(_) | None) => return line,
        }
    }
}

/// The findings of `macros` in a `trustbelt-macros`: its manifest makes it a procedural-macro
/// library, `src/lib.rs` and nothing else, that depends on `trustbelt-dsl` alone; its directory
/// holds no other `.rs` file; and that file hands each block to `trustbelt-dsl` (`shim`).
fn form(macros: &Package, advice: &str) -> Vec<Finding> {
    let manifest = macros.manifest_path.as_std_path();
    let Some(dir) = manifest.parent() else {
        return Vec::new();
    };
    let lib = dir.join("src/lib.rs");
    let named = format!("`{BLOCK_MACROS} {}`", macros.version);
    let mut wrong = Vec::new();
    let library = matches!(
        macros.targets.as_slice(),
        [target] if target.kind == [TargetKind::ProcMacro]
            && target.src_path.as_std_path() == lib
    );
    if !library {
        wrong.push("has targets other than one procedural-macro library, `src/lib.rs`".to_string());
    }
    let alone = matches!(
        macros.dependencies.as_slice(),
        [dependency] if dependency.name == DSL
            && dependency.kind == DependencyKind::Normal
            && dependency.rename.is_none()
            && !dependency.optional
            && dependency.target.is_none()
            && dependency.features.is_empty()
    );
    if !alone {
        let names: Vec<String> = macros
            .dependencies
            .iter()
            .map(|d| format!("`{}`", d.name))
            .collect();
        wrong.push(format!(
            "depends on {} where the frame's depends on `{DSL}` alone, for every build, under \
             its own name and with no feature",
            if names.is_empty() {
                "nothing".to_string()
            } else {
                names.join(", ")
            }
        ));
    }
    if !macros.features.is_empty() || macros.links.is_some() {
        wrong.push("declares features or `links`, which the frame's does not".to_string());
    }
    let mut findings: Vec<Finding> = wrong
        .into_iter()
        .map(|what| {
            finding(
                manifest,
                1,
                format!(
                    "{named}, which this workspace builds its blocks with, is not the frame's: \
                     its manifest {what}; {advice}"
                ),
            )
        })
        .collect();
    for path in rust_files(macros).unwrap_or_default() {
        if path != lib {
            findings.push(finding(
                &path,
                1,
                format!(
                    "{named}, which this workspace builds its blocks with, is not the frame's: \
                     the frame's holds `src/lib.rs` alone; {advice}"
                ),
            ));
        }
    }
    match std::fs::read_to_string(&lib) {
        Ok(text) => findings.extend(shim(&lib, &text, &named, advice)),
        Err(_) => findings.push(finding(
            &lib,
            1,
            format!("{named} has no `src/lib.rs`, which the frame's has; {advice}"),
        )),
    }
    findings
}

/// What the frame's `trustbelt-macros` holds in `src/lib.rs`, its doc comments aside: for each
/// block, a procedural macro of its name that hands its input to the function of that name in
/// `trustbelt-dsl` and gives back what that writes.
pub fn expected_shim() -> String {
    let mut text = "use proc_macro::TokenStream;\n".to_string();
    for block in BLOCKS {
        text.push_str(&format!(
            "\n#[proc_macro]\npub fn {block}(input: TokenStream) -> TokenStream {{\n    \
             trustbelt_dsl::{block}(input.into()).into()\n}}\n"
        ));
    }
    text
}

/// The leaves of the tokens of a text, each with its line, without its doc comments: a group is
/// its delimiters around its leaves.
fn leaves(stream: proc_macro2::TokenStream, out: &mut Vec<(String, usize)>) {
    let trees: Vec<proc_macro2::TokenTree> = stream.into_iter().collect();
    let mut index = 0;
    while index < trees.len() {
        // `#[doc = ".."]` or `#![doc = ".."]`, which a doc comment becomes.
        let bang = matches!(trees.get(index + 1), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == '!');
        let group = if bang { index + 2 } else { index + 1 };
        let doc = matches!(&trees[index], proc_macro2::TokenTree::Punct(p) if p.as_char() == '#')
            && matches!(trees.get(group), Some(proc_macro2::TokenTree::Group(g))
                if g.delimiter() == proc_macro2::Delimiter::Bracket
                    && g.stream().into_iter().next().is_some_and(|t| t.to_string() == "doc"));
        if doc {
            index = group + 1;
            continue;
        }
        let tree = &trees[index];
        let line = tree.span().start().line;
        match tree {
            proc_macro2::TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                out.push((open.to_string(), line));
                leaves(g.stream(), out);
                out.push((close.to_string(), g.span_close().start().line));
            }
            proc_macro2::TokenTree::Ident(_)
            | proc_macro2::TokenTree::Punct(_)
            | proc_macro2::TokenTree::Literal(_) => out.push((tree.to_string(), line)),
        }
        index += 1;
    }
}

/// The findings of `macros` in the text of a `trustbelt-macros`' `src/lib.rs` at `path`: it is
/// what the frame's holds (`expected_shim`), its doc comments aside, or it is refused at the
/// line from which it differs.
pub fn shim(path: &Path, text: &str, named: &str, advice: &str) -> Vec<Finding> {
    let what = "which holds `use proc_macro::TokenStream;` and, for each block in turn \
                (value_objects, aggregate, command, bounded_context, scenario), a procedural \
                macro that hands its input to the function of its name in `trustbelt-dsl` and \
                does nothing else: `#[proc_macro] pub fn aggregate(input: TokenStream) -> \
                TokenStream { trustbelt_dsl::aggregate(input.into()).into() }`";
    let parsed = |text: &str| text.parse::<proc_macro2::TokenStream>();
    let (Ok(written), Ok(expected)) = (parsed(text), parsed(&expected_shim())) else {
        return vec![finding(
            path,
            1,
            format!(
                "{named}: `src/lib.rs` is not Rust tokens, so it is not the frame's, {what}; \
                 {advice}"
            ),
        )];
    };
    let (mut read, mut wanted) = (Vec::new(), Vec::new());
    leaves(written, &mut read);
    leaves(expected, &mut wanted);
    let same =
        read.len() == wanted.len() && read.iter().zip(&wanted).all(|((a, _), (b, _))| a == b);
    if same {
        return Vec::new();
    }
    let differs = read
        .iter()
        .zip(&wanted)
        .position(|((a, _), (b, _))| a != b)
        .unwrap_or(read.len().min(wanted.len()));
    let line = read
        .get(differs)
        .or(read.last())
        .map_or(1, |(_, line)| *line);
    vec![finding(
        path,
        line,
        format!(
            "{named}, which this workspace builds its blocks with, is not the frame's: its \
             `src/lib.rs` differs from line {line} from the frame's, {what}; {advice}"
        ),
    )]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A `trustbelt-macros` that writes something of its own for one block, hands a block to
    /// another function, or holds a function that is no procedural macro, is refused at the line
    /// from which it differs, with what the frame's holds.
    #[test]
    fn a_macro_that_does_more_than_hand_its_block_on_is_refused() {
        let expected = expected_shim();
        let line_of = |needle: &str| {
            expected
                .lines()
                .position(|line| line.contains(needle))
                .map_or(0, |index| index + 1)
        };
        let cases = [
            (
                expected.replace(
                    "trustbelt_dsl::command(input.into()).into()",
                    "let _ = input;\n    TokenStream::new()",
                ),
                line_of("trustbelt_dsl::command("),
            ),
            (
                expected.replace("trustbelt_dsl::scenario(", "trustbelt_dsl::aggregate("),
                line_of("trustbelt_dsl::scenario("),
            ),
            (
                expected.replace("#[proc_macro]\npub fn scenario", "pub fn scenario"),
                line_of("pub fn scenario") - 1,
            ),
            (format!("#![forbid(unsafe_code)]\n{expected}"), 1),
        ];
        for (text, line) in cases {
            let found = shim(
                Path::new("src/lib.rs"),
                &text,
                "`trustbelt-macros 0.0.1`",
                "",
            );
            assert_eq!(found.len(), 1, "{found:#?}");
            assert_eq!(found[0].line, line, "{text}");
            assert!(
                found[0].message.contains(&format!(
                    "is not the frame's: its `src/lib.rs` differs from line {line} from the \
                     frame's, which holds"
                )),
                "{}",
                found[0].message
            );
        }
        // Doc comments are no part of what a macro writes.
        let documented = expected.replace(
            "#[proc_macro]\npub fn command",
            "/// A command.\n#[proc_macro]\npub fn command",
        );
        assert_eq!(shim(Path::new("src/lib.rs"), &documented, "x", ""), []);
    }

    /// The package of a workspace written into a scratch directory with these files: the
    /// manifest of the workspace, then each `(path, text)` under the member `trustbelt-dsl`.
    fn dsl_in(files: &[(&str, &str)]) -> anyhow::Result<(tempfile::TempDir, Package)> {
        let dir = tempfile::tempdir()?;
        std::fs::write(
            dir.path().join("Cargo.toml"),
            "[workspace]\nresolver = \"3\"\nmembers = [\"trustbelt-dsl\"]\n\n\
             [workspace.package]\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\
             license = \"Apache-2.0\"\nrepository = \"https://github.com/trustbelt/trustbelt\"\n\n\
             [workspace.lints.rust]\nunsafe_code = \"forbid\"\n",
        )?;
        for (path, text) in files {
            let path = dir.path().join(DSL).join(path);
            std::fs::create_dir_all(path.parent().ok_or_else(|| anyhow::anyhow!("no parent"))?)?;
            std::fs::write(path, text)?;
        }
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(dir.path())
            .no_deps()
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let package = metadata
            .packages
            .into_iter()
            .find(|p| p.name.as_str() == DSL)
            .ok_or_else(|| anyhow::anyhow!("no {DSL}"))?;
        Ok((dir, package))
    }

    /// The files of this tool's `trustbelt-dsl` compare equal to themselves however cargo laid
    /// them out: what an unpacked release holds besides them (`Cargo.toml.orig`,
    /// `.cargo_vcs_info.json`, a README) is no input of the compiler. One byte changed, a file
    /// removed or a `.rs` file added is refused at that file.
    #[test]
    fn the_dsl_is_compared_byte_for_byte_with_the_tools() -> anyhow::Result<()> {
        let mut files: Vec<(&str, &str)> = trustbelt_dsl::FILES.to_vec();
        files.extend([
            ("Cargo.toml.orig", "[package]\n"),
            (".cargo_vcs_info.json", "{}\n"),
            ("README.md", "# trustbelt-dsl\n"),
        ]);
        let (_dir, package) = dsl_in(&files)?;
        assert_eq!(compare(&package, &trustbelt_dsl::FILES, "advice"), []);

        let (path, text) = trustbelt_dsl::FILES[1];
        let line = text.lines().count() + 1;
        let changed = format!("{text}// one line more\n");
        let mut expected = trustbelt_dsl::FILES.to_vec();
        expected[1] = (path, changed.as_str());
        let found = compare(&package, &expected, "advice");
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(found[0].path.ends_with(path), "{found:#?}");
        assert_eq!(found[0].line, line, "{found:#?}");
        assert!(
            found[0].message.ends_with("; advice"),
            "{}",
            found[0].message
        );

        expected.push(("src/missing.rs", ""));
        let found = compare(&package, &expected, "advice");
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(
            found[1].message.contains("it has no `src/missing.rs`"),
            "{found:#?}"
        );

        files.push(("src/added.rs", "pub fn added() {}\n"));
        let (_dir, package) = dsl_in(&files)?;
        let found = compare(&package, &trustbelt_dsl::FILES, "advice");
        assert_eq!(found.len(), 1, "{found:#?}");
        assert!(found[0].path.ends_with("src/added.rs"), "{found:#?}");
        assert!(
            found[0].message.contains("that one has no such file"),
            "{found:#?}"
        );
        Ok(())
    }

    #[test]
    fn the_first_difference_is_counted_from_one() {
        assert_eq!(first_difference("a\nb\n", "a\nb\n"), 3);
        assert_eq!(first_difference("a\nb\n", "a\nc\n"), 2);
        assert_eq!(first_difference("a\n", "a\nb\n"), 2);
        assert_eq!(first_difference("x", "a"), 1);
    }
}
