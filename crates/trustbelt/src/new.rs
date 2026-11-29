//! `trustbelt new <name>`: a new domain crate, written from the frame's template, that passes
//! every gate as written.
//!
//! The crate is `<name>-domain`, in `<name>/domain` under the current directory: one aggregate of
//! two states, one external command with its event and its error, the bounded context, and a
//! scenario from `initial`, the template `trustbelt_dsl::reference::TEMPLATE`, whose blocks are
//! the complete examples `trustbelt docs blocks` prints. It is added to the workspace's
//! members and its document written. Everything is written, or nothing: a step that fails takes
//! back what the steps before it wrote.
//!
//! In the frame's own workspace, a checkout of the TrustBelt repository, the crate depends on the
//! frame and its macros by path; in any other, on their release from crates.io at this tool's
//! own version, the release whose macros it was built with (the rule `macros`).

use anyhow::{Context, Result, bail};
use std::path::{Path, PathBuf};

use crate::document;
use crate::workspace::{BLOCK_MACROS, FRAME, LINTS, Root, Workspace, declares_verus_only};

/// The release of the frame and its macros a crate `new` writes outside the frame's workspace
/// depends on: this tool's own.
const RELEASE: &str = env!("CARGO_PKG_VERSION");

/// What `new` says of the frame's workspace whose members hold the frame and not its macros.
const NO_MACROS: &str = "this workspace holds the frame, `trustbelt-domain`, among its members, \
                         and not its macros, `trustbelt-macros`, which a domain crate is written \
                         in: in the frame's own workspace both are members, as in a checkout of \
                         the TrustBelt repository";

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

/// Where the frame and its macros come from for a new crate: the members of the frame's own
/// workspace, at their directories, or the release of crates.io this tool was built with.
enum Frame {
    Members { frame: PathBuf, macros: PathBuf },
    Released,
}

/// The manifest of the new crate, at `dir`: each key the workspace states for its members taken
/// from it, the frame and `vstd` as the workspace names them (or the frame from `from`, and
/// `vstd` at its pin), Verus told to prove it, and the workspace's lints.
fn manifest(
    root: &toml_edit::DocumentMut,
    vstd: &str,
    from: &Frame,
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
        text.push_str(&format!("vstd = \"={vstd}\"\n"));
    }
    for frame in [FRAME, BLOCK_MACROS] {
        if shared("dependencies", frame) {
            text.push_str(&format!("{frame}.workspace = true\n"));
            continue;
        }
        match from {
            Frame::Members {
                frame: at_frame,
                macros,
            } => {
                let at = if frame == FRAME { at_frame } else { macros };
                text.push_str(&format!(
                    "{frame} = {{ path = \"{}\" }}\n",
                    relative(at, dir)?
                ));
            }
            Frame::Released => text.push_str(&format!("{frame} = \"={RELEASE}\"\n")),
        }
    }
    text.push_str("\n[package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n");
    Ok(text)
}

/// Where the frame and its macros come from in a workspace whose root manifest is `root`: its
/// members when it holds the frame, crates.io otherwise; and the packages it already has. A
/// workspace of no members, which `cargo metadata` refuses, has neither.
fn frame_of(root: &toml_edit::DocumentMut, dir: &Path) -> Result<(Frame, Vec<String>)> {
    let members = root
        .get("workspace")
        .and_then(|w| w.get("members"))
        .and_then(toml_edit::Item::as_array)
        .is_some_and(|members| !members.is_empty());
    if !members && root.get("package").is_none() {
        return Ok((Frame::Released, Vec::new()));
    }
    let workspace = Workspace::at(dir)?;
    let packages = workspace
        .metadata
        .packages
        .iter()
        .map(|p| p.name.to_string())
        .collect();
    if !workspace.holds_the_frame() {
        return Ok((Frame::Released, packages));
    }
    let at = |name: &str| -> Result<PathBuf> {
        let member = workspace
            .members()
            .into_iter()
            .find(|p| p.name.as_str() == name)
            .context(NO_MACROS)?;
        Ok(member
            .manifest_path
            .parent()
            .context("a manifest with no directory")?
            .as_std_path()
            .to_path_buf())
    };
    Ok((
        Frame::Members {
            frame: at(FRAME)?,
            macros: at(BLOCK_MACROS)?,
        },
        packages,
    ))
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
    let found = Root::here()?;
    let root_manifest = found.dir.join("Cargo.toml");
    let before = found.text.clone();
    let mut root: toml_edit::DocumentMut = before
        .parse()
        .with_context(|| format!("cannot read {}", root_manifest.display()))?;
    let lints = root.get("workspace").and_then(|w| w.get("lints")).is_some();
    if !lints || !declares_verus_only(&root) {
        let missing = if lints {
            "its `[workspace.lints.rust]` does not declare `cfg(verus_only)` among the \
             `check-cfg` of `unexpected_cfgs`"
        } else {
            "it has no `[workspace.lints]`, which a domain crate takes its lints from (`[lints] \
             workspace = true`, the rule `manifest`)"
        };
        bail!(
            "the root Cargo.toml, {}: {missing}. The blocks write `#[cfg(verus_only)]` on what the \
             plain build erases, which the compiler takes for an unexpected condition, and Clippy \
             refuses, unless the lint table declares it. The smallest lint table that does is\n\n\
             {LINTS}",
            root_manifest.display()
        );
    }
    let (from, packages) = frame_of(&root, &found.dir)?;
    let package = format!("{name}-domain");
    if packages.contains(&package) {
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

    let mut written = Written {
        dir: None,
        manifest: None,
    };
    let outcome = (|| -> Result<()> {
        std::fs::create_dir_all(dir.join("src"))
            .with_context(|| format!("cannot write {}", dir.display()))?;
        written.dir = Some(top.clone());
        let text = manifest(&root, &found.settings.verus.vstd, &from, &package, &dir)?;
        std::fs::write(dir.join("Cargo.toml"), text)?;
        std::fs::write(
            dir.join("src/lib.rs"),
            trustbelt_dsl::reference::template(&context, &words),
        )?;
        let member = relative(&dir, &found.dir)?;
        let table = root
            .get_mut("workspace")
            .and_then(toml_edit::Item::as_table_like_mut)
            .context("the root Cargo.toml's `workspace` is not a table")?;
        // A workspace of no members yet is given its first.
        let members = table
            .entry("members")
            .or_insert(toml_edit::value(toml_edit::Array::new()))
            .as_array_mut()
            .context("the root Cargo.toml's `[workspace] members` is not a list")?;
        members.push(member.as_str());
        std::fs::write(&root_manifest, root.to_string())?;
        written.manifest = Some((root_manifest.clone(), before.clone()));
        let workspace = Workspace::here()?;
        if !document::document(&workspace, &package, document::Mode::Write)? {
            bail!("the document of `{package}` was not written");
        }
        let frame = match from {
            Frame::Members { .. } => "the frame and its macros of this workspace".to_string(),
            Frame::Released => format!("the frame and its macros {RELEASE} from crates.io"),
        };
        println!(
            "new: wrote `{package}` in {member}, a member of the workspace, on {frame}, with its \
             document; next: `trustbelt check -p {package}`, then rename its placeholders and \
             grow its blocks, a change at a time (`trustbelt docs start loop`); every form of a \
             block: `trustbelt docs blocks`"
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

/// What a crate of the workspace declares, read from the heads of its blocks: its context, or the
/// tie it holds with that tie's left; whether the context writes `open`; and the contexts of each
/// `joins` it holds.
struct Declared {
    name: String,
    tie_of: Option<String>,
    opens: bool,
    joined: Vec<String>,
    /// The tables its block declares, by name, in its order: a tie names them bare.
    tables: Vec<String>,
}

/// The names of the tables a declaring block of the context `name` holds: the first braces after
/// its name, each entry's word before its `:`.
fn tables_of(tokens: &proc_macro2::TokenStream, name: &str) -> Vec<String> {
    use proc_macro2::{Delimiter, TokenTree};
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let Some(at) = trees
        .iter()
        .position(|t| matches!(t, TokenTree::Ident(w) if w == name))
    else {
        return Vec::new();
    };
    let Some(TokenTree::Group(group)) = trees.get(at + 1) else {
        return Vec::new();
    };
    if group.delimiter() != Delimiter::Brace {
        return Vec::new();
    }
    let inside: Vec<TokenTree> = group.stream().into_iter().collect();
    let mut tables = Vec::new();
    let mut entry_starts = true;
    for (i, tree) in inside.iter().enumerate() {
        match tree {
            TokenTree::Punct(p) if p.as_char() == ',' => entry_starts = true,
            TokenTree::Ident(word) if entry_starts => {
                if matches!(inside.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':') {
                    tables.push(word.to_string());
                }
                entry_starts = false;
            }
            TokenTree::Punct(p) if p.as_char() == '#' => {}
            TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => {}
            _ => entry_starts = false,
        }
    }
    tables
}

fn declared(workspace: &Workspace, package: &str) -> Result<Declared> {
    let found = workspace
        .members()
        .into_iter()
        .find(|p| p.name.as_str() == package);
    let Some(found) = found else {
        let like: Vec<String> = workspace
            .members()
            .into_iter()
            .map(|p| p.name.to_string())
            .filter(|n| n.starts_with(&format!("{package}-")))
            .collect();
        match like.as_slice() {
            [] => bail!(
                "no crate `{package}` stands in this workspace: name a crate of a bounded context as its manifest names it"
            ),
            [one] => bail!(
                "no crate `{package}` stands in this workspace: `trustbelt new {package}` names its crate `{one}`; name `{one}`"
            ),
            _ => bail!(
                "no crate `{package}` stands in this workspace: name one of {}",
                like.iter()
                    .map(|n| format!("`{n}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    };
    let mut context = None;
    let mut tie = None;
    let mut opens = false;
    let mut joined = Vec::new();
    let mut tables = Vec::new();
    for path in crate::modules::files(found)?.files {
        let text = std::fs::read_to_string(&path)?;
        for (_, _, tokens) in crate::tied::blocks_of(&path, &text) {
            match crate::blocks::head_of(&tokens) {
                crate::blocks::Head::Declaring { name, .. } => {
                    opens = tokens
                        .clone()
                        .into_iter()
                        .any(|t| matches!(t, proc_macro2::TokenTree::Ident(w) if w == "open"));
                    tables = tables_of(&tokens, &name.0);
                    context = Some(name.0);
                }
                crate::blocks::Head::Tie { left, .. } => tie = Some(left.0),
                crate::blocks::Head::Joins { rows, .. } => {
                    joined.extend(rows.into_iter().map(|(context, _)| context.0));
                }
                _ => {}
            }
        }
    }
    match (context, tie) {
        (Some(context), _) => Ok(Declared {
            name: context,
            tie_of: None,
            opens,
            joined,
            tables,
        }),
        (None, Some(left)) => Ok(Declared {
            name: format!("{left}Tie"),
            tie_of: Some(left),
            opens: false,
            joined,
            tables: Vec::new(),
        }),
        (None, None) => Ok(Declared {
            name: String::new(),
            tie_of: None,
            opens: false,
            joined,
            tables: Vec::new(),
        }),
    }
}

/// The context a crate of the workspace declares, refused where it declares none or writes no
/// `open`, since a tie and a `joins` read only a context joined with others.
fn joinable(workspace: &Workspace, package: &str) -> Result<String> {
    let found = declared(workspace, package)?;
    if found.name.is_empty() || found.tie_of.is_some() {
        bail!(
            "`{package}` declares no bounded context: `--tie-of`, `--to` and `--joins` name the \
             crates of contexts"
        );
    }
    if !found.opens {
        bail!(
            "`{}` of `{package}` writes no `open`, and a tie and a `joins` read only a context \
             joined with others: write `open: nothing,` last in its block, or what it opens to the \
             contexts tied to it (`trustbelt docs blocks tie open`), then run `new` again",
            found.name
        );
    }
    Ok(found.name)
}

/// The ties of the workspace, by the context each ties, with its crate.
fn ties_in(workspace: &Workspace) -> Result<Vec<(String, String)>> {
    let mut ties = Vec::new();
    for package in workspace.members() {
        if let Ok(found) = declared(workspace, package.name.as_str())
            && let Some(left) = found.tie_of
        {
            ties.push((left, package.name.to_string()));
        }
    }
    Ok(ties)
}

/// The contexts some `joins` of the workspace joins already, each with the crate of that `joins`.
fn joined_in(workspace: &Workspace) -> Result<Vec<(String, String)>> {
    let mut joined = Vec::new();
    for package in workspace.members() {
        if let Ok(found) = declared(workspace, package.name.as_str()) {
            joined.extend(
                found
                    .joined
                    .into_iter()
                    .map(|context| (context, package.name.to_string())),
            );
        }
    }
    Ok(joined)
}

/// A crate of a tie or a `joins` written beside the workspace's others: its manifest, which
/// depends on the crates it names, and its one file; added to the members, its document written.
fn write_tied(name: &str, depends: &[String], lib: String, what: &str) -> Result<bool> {
    let found = Root::here()?;
    let root_manifest = found.dir.join("Cargo.toml");
    let before = found.text.clone();
    let mut root: toml_edit::DocumentMut = before
        .parse()
        .with_context(|| format!("cannot read {}", root_manifest.display()))?;
    let (from, packages) = frame_of(&root, &found.dir)?;
    if packages.iter().any(|p| p == name) {
        bail!("a package `{name}` already stands in this workspace: choose another name");
    }
    let workspace = Workspace::at(&found.dir)?;
    let cwd = std::env::current_dir().context("cannot read the current directory")?;
    let dir = cwd.join(name);
    if dir.exists() {
        bail!(
            "{} already exists: `new` writes the crate in a directory of its own",
            dir.display()
        );
    }
    let mut written = Written {
        dir: None,
        manifest: None,
    };
    let outcome = (|| -> Result<()> {
        std::fs::create_dir_all(dir.join("src"))
            .with_context(|| format!("cannot write {}", dir.display()))?;
        written.dir = Some(dir.clone());
        let mut text = manifest(&root, &found.settings.verus.vstd, &from, name, &dir)?;
        let mut named = String::new();
        for depend in depends {
            let member = workspace
                .members()
                .into_iter()
                .find(|p| p.name.as_str() == depend)
                .with_context(|| format!("no crate `{depend}` stands in this workspace"))?;
            let at = member
                .manifest_path
                .parent()
                .context("a manifest with no directory")?
                .as_std_path()
                .to_path_buf();
            named.push_str(&format!(
                "{depend} = {{ path = \"{}\" }}\n",
                relative(&at, &dir)?
            ));
        }
        text = text.replacen(
            "\n[package.metadata.verus]",
            &format!("{named}\n[package.metadata.verus]"),
            1,
        );
        std::fs::write(dir.join("Cargo.toml"), text)?;
        std::fs::write(dir.join("src/lib.rs"), lib)?;
        let member = relative(&dir, &found.dir)?;
        let table = root
            .get_mut("workspace")
            .and_then(toml_edit::Item::as_table_like_mut)
            .context("the root Cargo.toml's `workspace` is not a table")?;
        let members = table
            .entry("members")
            .or_insert(toml_edit::value(toml_edit::Array::new()))
            .as_array_mut()
            .context("the root Cargo.toml's `[workspace] members` is not a list")?;
        members.push(member.as_str());
        std::fs::write(&root_manifest, root.to_string())?;
        written.manifest = Some((root_manifest.clone(), before.clone()));
        let workspace = Workspace::here()?;
        if !document::document(&workspace, name, document::Mode::Write)? {
            bail!("the document of `{name}` was not written");
        }
        println!(
            "new: wrote `{name}` in {member}, {what}, a member of the workspace, with its \
             document; next: `trustbelt check -p {name}`, then write what it states \
             (`trustbelt docs blocks tie`, `trustbelt docs blocks tie joins`)"
        );
        Ok(())
    })();
    match outcome {
        Ok(()) => Ok(true),
        Err(error) => {
            written.take_back();
            Err(error.context(format!("`new` wrote nothing: `{name}` was not created")))
        }
    }
}

/// `trustbelt new <name> --tie-of <crate> --to <crate>,..`: the crate of a tie of the context of
/// the first crate to those of the others, that states nothing yet.
pub fn tie(name: &str, left: &str, to: &[String]) -> Result<bool> {
    let workspace = Workspace::here()?;
    let left_context = joinable(&workspace, left)?;
    if let Some((_, tie_crate)) = ties_in(&workspace)?
        .into_iter()
        .find(|(tied, _)| *tied == left_context)
    {
        bail!(
            "`{left_context}` has a tie already, the crate `{tie_crate}`: a context has one tie in \
             a workspace, which names after `to` every context it is tied to; add the contexts to \
             `tie of {left_context} to ..;` there"
        );
    }
    let mut others = Vec::new();
    for crate_ in to {
        others.push(joinable(&workspace, crate_)?);
    }
    // A tie names the tables of the contexts it ties bare: no two of them hold one of a name.
    let mut seen: Vec<(String, String, String)> = Vec::new();
    for (crate_, context) in std::iter::once((left, &left_context))
        .chain(to.iter().map(String::as_str).zip(others.iter()))
    {
        for table in declared(&workspace, crate_)?.tables {
            if let Some((_, first, first_crate)) = seen.iter().find(|(t, _, _)| *t == table) {
                bail!(
                    "`{context}` of `{crate_}` holds a table `{table}`, and so does `{first}` of \
                     `{first_crate}`: a tie names the tables of the contexts it ties bare, so no \
                     two of them hold a table of one name. Rename the table `{table}` in \
                     `{context}` (its row in the block's tables, and each place the crate names \
                     it), or in `{first}`, then run `new` again"
                );
            }
            seen.push((table, context.clone(), crate_.to_string()));
        }
    }
    let mut uses: Vec<String> = std::iter::once((left, &left_context))
        .chain(to.iter().map(String::as_str).zip(others.iter()))
        .map(|(crate_, context)| format!("use {}::{context};", crate_.replace('-', "_")))
        .chain(["use trustbelt_macros::bounded_context;".to_string()])
        .collect();
    // In the order `cargo fmt` writes them, so that the format gate passes as written.
    uses.sort();
    let lib = format!(
        "//! What ties `{left_context}` to {}: the facts its commands state of them, what its \
         events issue into them at once, and the invariants across.\n\n{}\n\n\
         bounded_context! {{\n    /// What ties `{left_context}` to the contexts after it.\n    tie of {left_context} to {};\n\n    \
         facts: none,\n\n    policies: none,\n\n    invariants: none,\n\n    proofs: none,\n}}\n",
        others
            .iter()
            .map(|o| format!("`{o}`"))
            .collect::<Vec<_>>()
            .join(", "),
        uses.join("\n"),
        others.join(", "),
    );
    let mut depends = vec![left.to_string()];
    depends.extend(to.iter().cloned());
    write_tied(name, &depends, lib, "a tie")
}

/// `trustbelt new <name> --joins <crate>,..`: the crate that joins the contexts of these crates,
/// in this order, each tied by the tie of it the workspace holds, or `untied`.
pub fn joins(name: &str, crates: &[String]) -> Result<bool> {
    if crates.len() < 2 {
        bail!("`--joins` names the crates of two contexts or more, joined by `,`, in order");
    }
    let (joined, _) = context_of(name)?;
    let workspace = Workspace::here()?;
    let ties = ties_in(&workspace)?;
    let already = joined_in(&workspace)?;
    let mut uses = Vec::new();
    let mut rows = Vec::new();
    let mut depends = Vec::new();
    for (at, crate_) in crates.iter().enumerate() {
        let context = joinable(&workspace, crate_)?;
        if let Some((_, joins_crate)) = already.iter().find(|(c, _)| *c == context) {
            bail!(
                "`{context}` is joined already, by the crate `{joins_crate}`: a context is joined \
                 once, into one bounded context; add the other contexts to that `joins`"
            );
        }
        if at + 1 == crates.len()
            && let Some((_, tie_crate)) = ties.iter().find(|(left, _)| *left == context)
        {
            bail!(
                "`{context}` stands last, and its tie `{tie_crate}` ties it to contexts after it, \
                 which the last has none of: name `{crate_}` before the crates of the contexts its \
                 tie names"
            );
        }
        uses.push(format!("use {}::{context};", crate_.replace('-', "_")));
        depends.push(crate_.clone());
        let last = at + 1 == crates.len();
        match ties.iter().find(|(left, _)| *left == context) {
            Some((_, tie_crate)) if !last => {
                uses.push(format!(
                    "use {}::{context}Tie;",
                    tie_crate.replace('-', "_")
                ));
                depends.push(tie_crate.clone());
                rows.push(format!("        {context} tied by {context}Tie,"));
            }
            Some(_) | None if last => rows.push(format!("        {context},")),
            Some(_) | None => rows.push(format!("        {context} untied,")),
        }
    }
    uses.push("use trustbelt_macros::bounded_context;".to_string());
    // In the order `cargo fmt` writes them, so that the format gate passes as written.
    uses.sort();
    let lib = format!(
        "//! `{joined}`: the contexts it joins, in order, as one bounded context; each is tied only \
         to contexts after it.\n\n{}\n\n\
         bounded_context! {{\n    /// `{joined}`: the contexts it joins, as one bounded context.\n    {joined} joins {{\n{}\n    }}\n    theorems: none,\n}}\n",
        uses.join("\n"),
        rows.join("\n"),
    );
    write_tied(name, &depends, lib, "the contexts joined")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A root manifest of a workspace of no members, as `docs/start.md` writes it.
    fn own_root() -> toml_edit::DocumentMut {
        crate::workspace::root_example()
            .parse()
            .unwrap_or_else(|_| toml_edit::DocumentMut::new())
    }

    /// Outside the frame's workspace the crate depends on the frame and its macros of crates.io,
    /// at exactly this tool's version, whose macros are the ones it was built with, and on `vstd`
    /// at the workspace's pin; and takes its lints from the workspace.
    #[test]
    fn outside_the_frames_workspace_the_frame_comes_from_crates_io() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let text = manifest(
            &own_root(),
            "0.0.0-2026-11-01-0251",
            &Frame::Released,
            "desk-domain",
            dir.path(),
        )?;
        assert_eq!(
            text,
            format!(
                "[package]\nname = \"desk-domain\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
                 publish = false\n\n[dependencies]\nvstd = \"=0.0.0-2026-11-01-0251\"\n\
                 trustbelt-domain = \"={RELEASE}\"\ntrustbelt-macros = \"={RELEASE}\"\n\n\
                 [package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n"
            )
        );
        Ok(())
    }

    /// In the frame's own workspace the crate depends on the frame and its macros by path, and
    /// takes from the workspace each key and dependency it states for its members.
    #[test]
    fn in_the_frames_workspace_the_frame_comes_by_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        for crate_dir in [
            "crates/trustbelt-domain",
            "crates/trustbelt-macros",
            "desk/domain",
        ] {
            std::fs::create_dir_all(dir.path().join(crate_dir))?;
        }
        let root: toml_edit::DocumentMut = "[workspace]\nmembers = []\n\n[workspace.package]\n\
                                            version = \"0.1.0\"\nedition = \"2024\"\n\n\
                                            [workspace.dependencies]\nvstd = \"=1\"\n"
            .parse()?;
        let from = Frame::Members {
            frame: dir.path().join("crates/trustbelt-domain"),
            macros: dir.path().join("crates/trustbelt-macros"),
        };
        let text = manifest(
            &root,
            "1",
            &from,
            "desk-domain",
            &dir.path().join("desk/domain"),
        )?;
        assert_eq!(
            text,
            "[package]\nname = \"desk-domain\"\nversion.workspace = true\n\
             edition.workspace = true\npublish = false\n\n[dependencies]\n\
             vstd.workspace = true\n\
             trustbelt-domain = { path = \"../../crates/trustbelt-domain\" }\n\
             trustbelt-macros = { path = \"../../crates/trustbelt-macros\" }\n\n\
             [package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n"
        );
        Ok(())
    }

    /// The lint table a message shows declares the condition the blocks write, and one that
    /// does not is found.
    #[test]
    fn the_lint_table_declares_the_condition_the_blocks_write() -> Result<()> {
        assert!(declares_verus_only(&own_root()));
        let repository: toml_edit::DocumentMut =
            "[workspace.lints.rust]\nunexpected_cfgs = { level = \"deny\", check-cfg = \
             [\"cfg(verus_only)\", \"cfg(verus_keep_ghost)\"] }\n"
                .parse()?;
        assert!(declares_verus_only(&repository));
        let table: toml_edit::DocumentMut =
            "[workspace.lints.rust.unexpected_cfgs]\nlevel = \"warn\"\ncheck-cfg = \
             [\"cfg(verus_only)\"]\n"
                .parse()?;
        assert!(declares_verus_only(&table));
        for without in [
            "[workspace]\n",
            "[workspace.lints.rust]\nunsafe_code = \"forbid\"\n",
            "[workspace.lints.rust]\nunexpected_cfgs = { level = \"warn\", check-cfg = \
             [\"cfg(other)\"] }\n",
        ] {
            assert!(!declares_verus_only(&without.parse()?), "{without}");
        }
        Ok(())
    }
}
