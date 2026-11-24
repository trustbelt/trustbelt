//! Which files are a crate: the root of each of its targets, and every file a `mod name;`
//! reaches from a root, followed as the compiler follows it.
//!
//! The rules read exactly these files, every one of them alike: a domain crate
//! holds no test, so no file is set apart as test code, whatever reaches it. Where a file lies
//! decides nothing. The rules also read each file a `mod` should reach and does not, but only to
//! say what else is wrong in it.
//!
//! What the compiler would follow and this reader does not is refused: `#[path]` on a `mod` (the
//! rule `unverified` finds it), a `mod` that names no file or two, and a `.rs` file under the
//! library's source directory that no `mod` reaches.

use anyhow::{Context, Result};
use cargo_metadata::{Package, TargetKind};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use verus_syn::{Attribute, File, Item};

use crate::rules::Finding;

/// The files of a crate, in the order they are reached, and what stops them being known exactly.
#[derive(Debug, Default)]
pub struct Files {
    pub files: Vec<PathBuf>,
    /// The `.rs` files under the library's source directory that no `mod` reaches. They are no
    /// part of the crate; each is a finding, and the rules read it only to say what else is wrong
    /// in it.
    pub orphans: Vec<PathBuf>,
    /// Findings of the rule `unverified`.
    pub findings: Vec<Finding>,
    /// The module each file is, as a path from the crate's root names it: `["loan", "context"]`
    /// for `src/loan/context.rs` reached by `mod loan;` and `mod context;`, none for the root.
    pub modules: Vec<(PathBuf, Vec<String>)>,
}

/// The files of a package, from the roots of its targets, the library's first. Build scripts are
/// left out: the manifest rule refuses them, and every target but the library.
pub fn files(package: &Package) -> Result<Files> {
    let mut roots: Vec<(PathBuf, bool)> = Vec::new();
    for target in &package.targets {
        if target.kind.contains(&TargetKind::CustomBuild) {
            continue;
        }
        roots.push((target.src_path.as_std_path().to_path_buf(), target.is_lib()));
    }
    roots.sort_by_key(|(_, library)| !*library);
    let library = package
        .targets
        .iter()
        .find(|t| t.is_lib())
        .and_then(|t| t.src_path.parent())
        .map(|dir| dir.as_std_path().to_path_buf());
    let mut walk = Walk::default();
    for (root, _) in &roots {
        let dir = root.parent().unwrap_or(Path::new("")).to_path_buf();
        walk.root = dir.clone();
        walk.file(root, &dir)?;
    }
    if let Some(library) = library {
        walk.orphans(&library)?;
    }
    Ok(Files {
        files: walk.order,
        orphans: walk.orphans,
        findings: walk.findings,
        modules: walk.modules,
    })
}

#[derive(Default)]
struct Walk {
    reached: BTreeSet<PathBuf>,
    order: Vec<PathBuf>,
    orphans: Vec<PathBuf>,
    findings: Vec<Finding>,
    /// The directory of the root being walked, from which a file's module is named.
    root: PathBuf,
    modules: Vec<(PathBuf, Vec<String>)>,
}

impl Walk {
    fn found(&mut self, path: &Path, line: usize, message: String) {
        self.findings.push(Finding {
            rule: "unverified",
            path: path.to_path_buf(),
            line,
            message,
        });
    }

    /// Reaches a file whose `mod name;` declarations stand for files in `dir`.
    fn file(&mut self, path: &Path, dir: &Path) -> Result<()> {
        if !self.reached.insert(path.to_path_buf()) {
            return Ok(());
        }
        self.order.push(path.to_path_buf());
        // A file's `mod name;` declarations stand for files in `dir`, the directory of its
        // module: the module's path from the root.
        let module = dir
            .strip_prefix(&self.root)
            .map(|inner| {
                inner
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect()
            })
            .unwrap_or_default();
        self.modules.push((path.to_path_buf(), module));
        let text = std::fs::read_to_string(path)
            .with_context(|| format!("cannot read {}", path.display()))?;
        // A file that does not parse is a finding of `unparsed`; the files it would declare are
        // then reached by nothing, and each is a finding below.
        let Ok(parsed) = verus_syn::parse_file(&text) else {
            return Ok(());
        };
        self.items(path, &parsed.items, dir)
    }

    fn items(&mut self, path: &Path, items: &[Item], dir: &Path) -> Result<()> {
        for item in items {
            match item {
                Item::Macro(macro_) if is_verus(&macro_.mac.path) => {
                    let tokens = verus_syn::rejoin_tokens(macro_.mac.tokens.clone());
                    if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                        self.items(path, &inside.items, dir)?;
                    }
                }
                Item::Mod(module) => {
                    let name = module.ident.to_string();
                    let inner = dir.join(&name);
                    match &module.content {
                        Some((_, items)) => self.items(path, items, &inner)?,
                        // `unverified` refuses `#[path]`; the file it names is not followed.
                        None if has_path(&module.attrs) => {}
                        None => {
                            let line = module.ident.span().start().line;
                            self.declared(path, line, &name, dir)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Follows `mod name;`, declared on `line` of `path`, to `dir/name.rs` or `dir/name/mod.rs`.
    fn declared(&mut self, path: &Path, line: usize, name: &str, dir: &Path) -> Result<()> {
        let flat = dir.join(format!("{name}.rs"));
        let nested = dir.join(name).join("mod.rs");
        // Each file as seen from the file that declares it.
        let here = path.parent().unwrap_or(Path::new(""));
        let seen = |file: &Path| {
            file.strip_prefix(here)
                .unwrap_or(file)
                .display()
                .to_string()
        };
        match (flat.is_file(), nested.is_file()) {
            (true, false) => self.file(&flat, &dir.join(name)),
            (false, true) => self.file(&nested, &dir.join(name)),
            (true, true) => {
                self.found(
                    path,
                    line,
                    format!(
                        "`mod {name};` stands for both `{}` and `{}`, which the compiler \
                         refuses; delete one of them",
                        seen(&flat),
                        seen(&nested)
                    ),
                );
                Ok(())
            }
            (false, false) => {
                self.found(
                    path,
                    line,
                    format!(
                        "`mod {name};` names no file: neither `{}` nor `{}` exists beside this \
                         file; write one of them, or delete the declaration",
                        seen(&flat),
                        seen(&nested)
                    ),
                );
                Ok(())
            }
        }
    }

    /// Every `.rs` file under the library's source directory that no `mod` reaches.
    fn orphans(&mut self, library: &Path) -> Result<()> {
        let mut orphans = Vec::new();
        for entry in walkdir::WalkDir::new(library).sort_by_file_name() {
            let entry = entry?;
            let path = entry.path();
            if !entry.file_type().is_dir()
                && path.extension().is_some_and(|e| e == "rs")
                && !self.reached.contains(path)
            {
                orphans.push(path.to_path_buf());
            }
        }
        for orphan in &orphans {
            self.found(
                orphan,
                1,
                "no `mod` declaration reaches this file from the crate's root, so it is no part \
                 of the crate and nothing checks it; declare it with `mod name;` in the module \
                 above it, or delete it"
                    .into(),
            );
        }
        self.orphans = orphans;
        Ok(())
    }
}

fn is_verus(path: &verus_syn::Path) -> bool {
    path.segments
        .last()
        .is_some_and(|segment| segment.ident == "verus")
}

/// Whether one of the attributes is `#[path = ...]`, written with any path.
pub fn has_path(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path()
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "path")
    })
}

#[cfg(test)]
pub mod tests {
    use super::*;

    /// A package of the files given, its manifest included, read by `cargo metadata`.
    pub fn temporary(files: &[(&str, &str)]) -> Result<(tempfile::TempDir, Package)> {
        let dir = tempfile::tempdir()?;
        let manifest = "[package]\nname = \"desk\"\nversion = \"0.0.1\"\nedition = \"2024\"\n";
        std::fs::write(dir.path().join("Cargo.toml"), manifest)?;
        for (path, text) in files {
            let path = dir.path().join(path);
            std::fs::create_dir_all(path.parent().context("no parent")?)?;
            std::fs::write(path, text)?;
        }
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(dir.path())
            .no_deps()
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let package = metadata.packages.first().context("no package")?.clone();
        Ok((dir, package))
    }

    /// The files, and the findings, `(path, message)`.
    type Shown = (Vec<String>, Vec<(String, String)>);

    fn relative(dir: &Path, files: &Files) -> Shown {
        let dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
        let show = |path: &Path| {
            path.strip_prefix(&dir)
                .unwrap_or(path)
                .display()
                .to_string()
        };
        (
            files
                .files
                .iter()
                .map(|path| show(path.as_path()))
                .collect(),
            files
                .findings
                .iter()
                .map(|f| (show(&f.path), f.message.clone()))
                .collect(),
        )
    }

    /// A module under `#[cfg(test)]` is followed like any other: the rule `hidden` refuses the
    /// condition, and every rule reads the file.
    #[test]
    fn modules_are_followed_as_the_compiler_follows_them() -> Result<()> {
        let (dir, package) = temporary(&[
            (
                "src/lib.rs",
                "mod a; verus! { mod b; } mod c { mod d; } #[cfg(test)] mod tests;",
            ),
            ("src/a.rs", "mod inner;"),
            ("src/a/inner.rs", ""),
            ("src/b/mod.rs", "mod deep;"),
            ("src/b/deep.rs", ""),
            ("src/c/d.rs", ""),
            ("src/tests.rs", "mod helper;"),
            ("src/tests/helper.rs", ""),
        ])?;
        let (files, findings) = relative(dir.path(), &super::files(&package)?);
        assert_eq!(
            files,
            [
                "src/lib.rs",
                "src/a.rs",
                "src/a/inner.rs",
                "src/b/mod.rs",
                "src/b/deep.rs",
                "src/c/d.rs",
                "src/tests.rs",
                "src/tests/helper.rs",
            ]
        );
        assert_eq!(findings, []);
        Ok(())
    }

    /// The reviewer's layouts: a file under `target/`, beside a manifest, reached through
    /// `#[path]`, or marked as test code by a file no `mod` reaches. Each is now either read like
    /// every other file or a finding.
    #[test]
    fn where_a_file_lies_hides_nothing() -> Result<()> {
        let sound = "verus! { impl Sound for Desk {} }";
        // `target/` and a nested manifest under the source are read like any other directory.
        let (dir, package) = temporary(&[
            ("src/lib.rs", "mod target; mod sound;"),
            ("src/target/mod.rs", sound),
            ("src/sound/mod.rs", sound),
            ("src/sound/Cargo.toml", ""),
        ])?;
        let (files, findings) = relative(dir.path(), &super::files(&package)?);
        assert!(files.contains(&"src/target/mod.rs".into()), "{files:?}");
        assert!(files.contains(&"src/sound/mod.rs".into()), "{files:?}");
        assert_eq!(findings, []);

        // `#[path]` is not followed; the file it names, under the source, is an orphan.
        let (dir, package) = temporary(&[
            (
                "src/lib.rs",
                "#[path = \"sound.inc\"] mod sound; #[path = \"x.rs\"] mod x;",
            ),
            ("src/sound.inc", sound),
            ("src/x.rs", sound),
        ])?;
        let (files, findings) = relative(dir.path(), &super::files(&package)?);
        assert_eq!(files, ["src/lib.rs"]);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].0, "src/x.rs");
        assert!(
            findings[0]
                .1
                .starts_with("no `mod` declaration reaches this file")
        );

        // An orphan `mod.rs` that says `#[cfg(test)] mod sound;` changes nothing: `sound.rs` is
        // read as `lib.rs` reaches it, and the orphan is a finding, kept for the rules to read.
        let (dir, package) = temporary(&[
            ("src/lib.rs", "mod sound;"),
            ("src/sound.rs", sound),
            ("src/mod.rs", "#[cfg(test)] mod sound;"),
        ])?;
        let (files, findings) = relative(dir.path(), &super::files(&package)?);
        assert!(files.contains(&"src/sound.rs".into()), "{files:?}");
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert_eq!(findings[0].0, "src/mod.rs");
        let orphans = super::files(&package)?.orphans;
        assert_eq!(orphans.len(), 1, "{orphans:?}");
        assert!(orphans[0].ends_with("src/mod.rs"), "{orphans:?}");
        Ok(())
    }

    #[test]
    fn a_module_without_a_file_or_with_two_is_a_finding() -> Result<()> {
        let (dir, package) = temporary(&[
            ("src/lib.rs", "mod gone;\nmod twice;"),
            ("src/twice.rs", ""),
            ("src/twice/mod.rs", ""),
        ])?;
        let (_, findings) = relative(dir.path(), &super::files(&package)?);
        let messages: Vec<&str> = findings.iter().map(|(_, m)| m.as_str()).collect();
        assert!(
            messages[0].starts_with(
                "`mod gone;` names no file: neither `gone.rs` nor `gone/mod.rs` exists"
            ),
            "{messages:?}"
        );
        assert!(
            messages[1].starts_with("`mod twice;` stands for both `twice.rs` and `twice/mod.rs`"),
            "{messages:?}"
        );
        // Neither of the two is reached, so each is also a file of no module.
        assert_eq!(findings.len(), 4, "{findings:?}");
        Ok(())
    }

    #[test]
    fn an_integration_test_is_read_like_any_file_and_a_file_outside_the_source_only_if_reached()
    -> Result<()> {
        let (dir, package) = temporary(&[
            ("src/lib.rs", ""),
            ("tests/it.rs", "mod common;"),
            ("tests/common/mod.rs", ""),
            ("sketch/refund.rs", "verus! { impl Decider for Refund {} }"),
        ])?;
        let (files, findings) = relative(dir.path(), &super::files(&package)?);
        assert_eq!(files, ["src/lib.rs", "tests/it.rs", "tests/common/mod.rs"]);
        assert_eq!(findings, []);
        Ok(())
    }
}
