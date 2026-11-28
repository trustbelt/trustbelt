//! The files the compiler read against the files the rules checked.
//!
//! `modules::files` follows the `mod` declarations of a crate by itself, as the compiler would.
//! What the compiler really read is in the dep-info it writes beside each library it builds. The
//! rules gate asks cargo for the libraries of the Clippy gate before it, which are fresh, so it
//! costs no second build, and refuses a source file the compiler read that the rules did not
//! check, and a file outside the crate's directory: either is code no rule held, and maybe no
//! proof.

use anyhow::{Context, Result, bail};
use cargo_metadata::{Message, Package, PackageId};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufReader;
use std::path::{Path, PathBuf};
use std::process::Stdio;

use crate::rules::Finding;
use crate::run::Tools;
use crate::workspace;

/// The files the compiler read for the library of each package built by `cargo clippy` with
/// `args`, as its dep-info lists them, by package.
pub fn read_by_compiler(
    tools: &Tools,
    root: &Path,
    args: &[&str],
) -> Result<BTreeMap<PackageId, Vec<PathBuf>>> {
    let mut clippy = tools.cargo(root, &["clippy"])?;
    // The same arguments as the Clippy gate, and only the form of its messages changed, so that
    // cargo finds every library fresh and builds nothing.
    clippy
        .arg("--message-format=json")
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    let mut child = clippy.spawn().context("cannot start cargo clippy")?;
    let mut read = BTreeMap::new();
    if let Some(stdout) = child.stdout.take() {
        for message in Message::parse_stream(BufReader::new(stdout)) {
            let Message::CompilerArtifact(artifact) = message? else {
                continue;
            };
            if !artifact.target.is_lib() {
                continue;
            }
            let Some(info) = artifact
                .filenames
                .iter()
                .find_map(|output| dep_info_of(output.as_std_path()))
            else {
                continue;
            };
            let text = std::fs::read_to_string(&info)
                .with_context(|| format!("cannot read the dep-info {}", info.display()))?;
            read.insert(artifact.package_id, dependencies(root, &text));
        }
    }
    let status = child.wait()?;
    if !status.success() {
        bail!("cargo clippy, run again to read what the compiler read, failed ({status})");
    }
    Ok(read)
}

/// The dep-info rustc writes beside a library: `deps/libdesk-1a2b.rmeta` has `deps/desk-1a2b.d`.
pub(crate) fn dep_info_of(output: &Path) -> Option<PathBuf> {
    let stem = output.file_stem()?.to_str()?;
    let name = stem.strip_prefix("lib").unwrap_or(stem);
    Some(output.parent()?.join(format!("{name}.d")))
}

/// The files a dep-info lists, each on a line of its own that ends with `:`, relative to the
/// directory the compiler ran in, which is the workspace's root.
pub fn dependencies(root: &Path, text: &str) -> Vec<PathBuf> {
    text.lines()
        .filter(|line| !line.starts_with('#'))
        .filter_map(|line| line.strip_suffix(':'))
        .filter(|path| !path.contains(": "))
        .map(|path| workspace::normal(&root.join(path.replace("\\ ", " "))))
        .collect()
}

/// A path as the file system names it, or as written when it does not exist.
fn real(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

/// Refuses each file the compiler read for the library of `package` that is outside the crate's
/// directory or that the rules did not check (`checked`); and a domain crate the compiler left no
/// record of. Clippy also reads the manifest it takes its lints from, the workspace's or the
/// crate's own; these two are settings, not code, and pass.
pub fn compare(
    package: &Package,
    read: &BTreeMap<PackageId, Vec<PathBuf>>,
    checked: &[PathBuf],
    root: &Path,
) -> Vec<Finding> {
    let manifest = package.manifest_path.as_std_path();
    let dir = real(manifest.parent().unwrap_or(Path::new("")));
    let show = |path: &Path| {
        path.strip_prefix(real(root))
            .map(Path::to_path_buf)
            .unwrap_or_else(|_| path.to_path_buf())
    };
    let Some(files) = read.get(&package.id) else {
        return vec![Finding {
            rule: "unverified",
            path: show(&real(manifest)),
            line: 1,
            message: "the compiler left no record of the files it read for this crate's \
                      library, so nothing shows the rules checked them all; run `trustbelt \
                      check` again"
                .into(),
        }];
    };
    let checked: BTreeSet<PathBuf> = checked.iter().map(|path| real(path)).collect();
    let settings = [real(&root.join("Cargo.toml")), real(manifest)];
    let mut findings = Vec::new();
    for file in files {
        let file = real(file);
        let message = if settings.contains(&file) {
            continue;
        } else if !file.starts_with(&dir) {
            "the compiler read this file for the crate's library, and it lies outside the \
             crate's directory, where no rule of the crate reads; write the code in a module of \
             the crate, declared with `mod name;`, and bring nothing in from elsewhere"
        } else if !checked.contains(&file) {
            "the compiler read this file for the crate's library, and the rules did not check \
             it: no `mod name;` the rules follow reaches it; declare it with `mod name;` in the \
             module above it, outside any macro, or delete what brings it in"
        } else {
            continue;
        };
        findings.push(Finding {
            rule: "unverified",
            path: show(&file),
            line: 1,
            message: message.into(),
        });
    }
    findings
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_files_of_a_dep_info_are_read_from_its_lines_that_end_with_a_colon() {
        let text = "/w/target/debug/deps/libdesk-1a2b.rmeta: desk/src/lib.rs desk/src/a\\ b.rs \
                    /elsewhere/x.rs\n\ndesk/src/lib.rs:\ndesk/src/a\\ b.rs:\n/elsewhere/x.rs:\n\n\
                    # env-dep:CARGO_PKG_NAME=desk\n";
        assert_eq!(
            dependencies(Path::new("/w"), text),
            [
                PathBuf::from("/w/desk/src/lib.rs"),
                PathBuf::from("/w/desk/src/a b.rs"),
                PathBuf::from("/elsewhere/x.rs"),
            ]
        );
        assert_eq!(
            dep_info_of(Path::new("/w/target/debug/deps/libdesk-1a2b.rmeta")),
            Some(PathBuf::from("/w/target/debug/deps/desk-1a2b.d"))
        );
    }
}
