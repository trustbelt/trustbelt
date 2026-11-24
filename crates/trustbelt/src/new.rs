//! `trustbelt new <name>`: a new domain crate, written from the frame's template, that passes
//! every gate as written.
//!
//! The crate is `<name>-domain`, in `<name>/domain` under the current directory: one aggregate of
//! two states, one external command with its event and its error, the bounded context, and a
//! scenario from `initial`, the template `trustbelt_dsl::reference::TEMPLATE`, whose blocks are
//! the complete examples `trustbelt explain <block>` prints. It is added to the workspace's
//! members and its document written. Everything is written, or nothing: a step that fails takes
//! back what the steps before it wrote.

use anyhow::{Context, Result, bail};
use std::path::{Path, PathBuf};

use crate::document;
use crate::workspace::{BLOCK_MACROS, FRAME, Workspace};

/// What `new` says of a workspace that does not hold the frame.
const NO_FRAME: &str = "a domain crate depends on the frame, `trustbelt-domain` and \
                        `trustbelt-macros`, and this workspace has neither among its members. \
                        Their crates are not published yet, so a domain crate is written in a \
                        workspace that holds them: a checkout of the TrustBelt repository";

/// The bounded context a name gives: `tool-hire` is `ToolHire`, in words `tool hire`; or why the
/// name is refused.
fn context_of(name: &str) -> Result<(String, String)> {
    let words: Vec<&str> = name.split('-').collect();
    let plain = words.iter().all(|word| {
        word.chars().next().is_some_and(|c| c.is_ascii_lowercase())
            && word
                .chars()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
    });
    if !plain {
        bail!(
            "`{name}` is not the name of a bounded context: write it in small words of letters \
             and digits joined by `-`, each starting with a letter, as `desk` or `tool-hire`; \
             the crate is then `desk-domain` and the context `Desk`"
        );
    }
    let upper: String = words
        .iter()
        .map(|word| {
            let mut chars = word.chars();
            chars.next().map_or_else(String::new, |first| {
                first.to_ascii_uppercase().to_string() + chars.as_str()
            })
        })
        .collect();
    let taken = trustbelt_dsl::CONTEXT_TYPES
        .iter()
        .map(|(fixed, _)| *fixed)
        .chain(placeholders());
    if taken.into_iter().any(|t| t == upper) {
        bail!(
            "the bounded context `{upper}` would take a name the crate `new` writes already \
             holds, or one every bounded context writes: choose another name"
        );
    }
    Ok((upper, words.join(" ")))
}

/// The names of the template, each word that starts with a capital letter, and those the blocks
/// make of them by adding a word (`ItemEvent`): a bounded context of such a name would clash.
fn placeholders() -> Vec<&'static str> {
    let mut out = Vec::new();
    for word in trustbelt_dsl::reference::TEMPLATE
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|w| w.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
    {
        if !out.contains(&word) {
            out.push(word);
        }
    }
    out
}

/// A path relative to `from`, written with `/`, as a manifest names one.
fn relative(path: &Path, from: &Path) -> Result<String> {
    let path = path
        .canonicalize()
        .with_context(|| format!("cannot read {}", path.display()))?;
    let from = from
        .canonicalize()
        .with_context(|| format!("cannot read {}", from.display()))?;
    let common = path
        .components()
        .zip(from.components())
        .take_while(|(a, b)| a == b)
        .count();
    let mut parts: Vec<String> = from
        .components()
        .skip(common)
        .map(|_| "..".into())
        .collect();
    parts.extend(
        path.components()
            .skip(common)
            .map(|c| c.as_os_str().to_string_lossy().into_owned()),
    );
    Ok(if parts.is_empty() {
        ".".into()
    } else {
        parts.join("/")
    })
}

/// The manifest of the new crate, at `dir`: each key the workspace states for its members taken
/// from it, the frame and `vstd` as the workspace names them, and Verus told to prove it.
fn manifest(
    workspace: &Workspace,
    root: &toml_edit::DocumentMut,
    package: &str,
    dir: &Path,
) -> Result<String> {
    let shared = |table: &str, key: &str| {
        root.get("workspace")
            .and_then(|w| w.get(table))
            .and_then(|t| t.get(key))
            .is_some()
    };
    let mut text = format!("[package]\nname = \"{package}\"\n");
    for (key, own) in [
        ("version", "\"0.1.0\""),
        ("edition", "\"2024\""),
        ("publish", "false"),
    ] {
        if shared("package", key) {
            text.push_str(&format!("{key}.workspace = true\n"));
        } else {
            text.push_str(&format!("{key} = {own}\n"));
        }
    }
    text.push_str("\n[dependencies]\n");
    if shared("dependencies", "vstd") {
        text.push_str("vstd.workspace = true\n");
    } else {
        text.push_str(&format!("vstd = \"={}\"\n", workspace.settings.verus.vstd));
    }
    for frame in [FRAME, BLOCK_MACROS] {
        if shared("dependencies", frame) {
            text.push_str(&format!("{frame}.workspace = true\n"));
            continue;
        }
        let member = workspace
            .members()
            .into_iter()
            .find(|p| p.name.as_str() == frame)
            .context(NO_FRAME)?;
        let at = member
            .manifest_path
            .parent()
            .context("a manifest with no directory")?;
        text.push_str(&format!(
            "{frame} = {{ path = \"{}\" }}\n",
            relative(at.as_std_path(), dir)?
        ));
    }
    text.push_str("\n[package.metadata.verus]\nverify = true\n");
    if root.get("workspace").and_then(|w| w.get("lints")).is_some() {
        text.push_str("\n[lints]\nworkspace = true\n");
    }
    Ok(text)
}

/// What `new` wrote, to take back when a later step fails.
struct Written {
    dir: Option<PathBuf>,
    manifest: Option<(PathBuf, String)>,
}

impl Written {
    fn take_back(&self) {
        if let Some((path, text)) = &self.manifest {
            // The manifest as it was; a failure here leaves the member named, and says nothing
            // more than the error that brought us here.
            let _ignored = std::fs::write(path, text);
        }
        if let Some(dir) = &self.dir {
            let _ignored = std::fs::remove_dir_all(dir);
        }
    }
}

/// `trustbelt new <name>`.
pub fn new(name: &str) -> Result<bool> {
    let (context, words) = context_of(name)?;
    let workspace = Workspace::here().context(NO_FRAME)?;
    for frame in [FRAME, BLOCK_MACROS] {
        if !workspace.members().iter().any(|p| p.name.as_str() == frame) {
            bail!("{NO_FRAME}");
        }
    }
    let package = format!("{name}-domain");
    if workspace
        .metadata
        .packages
        .iter()
        .any(|p| p.name.as_str() == package)
    {
        bail!("a package `{package}` already stands in this workspace: choose another name");
    }
    let cwd = std::env::current_dir().context("cannot read the current directory")?;
    let top = cwd.join(name);
    let dir = top.join("domain");
    if top.exists() {
        bail!(
            "{} already exists: `new` writes the crate in a directory of its own, `{name}/domain`",
            top.display()
        );
    }
    let root_manifest = workspace.root().join("Cargo.toml");
    let before = std::fs::read_to_string(&root_manifest)
        .with_context(|| format!("cannot read {}", root_manifest.display()))?;
    let mut root: toml_edit::DocumentMut = before
        .parse()
        .with_context(|| format!("cannot read {}", root_manifest.display()))?;

    let mut written = Written {
        dir: None,
        manifest: None,
    };
    let outcome = (|| -> Result<()> {
        std::fs::create_dir_all(dir.join("src"))
            .with_context(|| format!("cannot write {}", dir.display()))?;
        written.dir = Some(top.clone());
        let text = manifest(&workspace, &root, &package, &dir)?;
        std::fs::write(dir.join("Cargo.toml"), text)?;
        std::fs::write(
            dir.join("src/lib.rs"),
            trustbelt_dsl::reference::template(&context, &words),
        )?;
        let member = relative(&dir, workspace.root())?;
        let members = root
            .get_mut("workspace")
            .and_then(|w| w.get_mut("members"))
            .and_then(toml_edit::Item::as_array_mut)
            .context("the root Cargo.toml has no `[workspace] members = [..]`")?;
        members.push(member.as_str());
        std::fs::write(&root_manifest, root.to_string())?;
        written.manifest = Some((root_manifest.clone(), before.clone()));
        let workspace = Workspace::here()?;
        if !document::document(&workspace, &package, document::Mode::Write)? {
            bail!("the document of `{package}` was not written");
        }
        println!(
            "new: wrote `{package}` in {member}, a member of the workspace, with its document; \
             next: `trustbelt check -p {package}`, then rename its placeholders and grow its \
             blocks (`trustbelt explain <block>`)"
        );
        Ok(())
    })();
    match outcome {
        Ok(()) => Ok(true),
        Err(error) => {
            written.take_back();
            Err(error.context(format!("`new` wrote nothing: `{package}` was not created")))
        }
    }
}
