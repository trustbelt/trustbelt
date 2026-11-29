//! What the tool reads about a workspace: its packages, the kind of each (the frame, its macros,
//! a domain crate, a plain crate, or one the rules leave alone), and the pins of
//! Verus and Rust in `[workspace.metadata.trustbelt]`.

use anyhow::{Context, Result, bail};
use cargo_metadata::{Metadata, MetadataCommand, Package, PackageId, TargetKind};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::run;

/// The package every domain crate depends on.
pub const FRAME: &str = "trustbelt-domain";

/// The frame's macros: `trustbelt-macros`, the procedural-macro crate a domain crate writes its
/// blocks with, and `trustbelt-dsl`, the library that parses and expands them, which the macros
/// and this tool share. A domain crate depends on the first; the second is the first's only
/// dependency of the workspace.
pub const MACROS: [&str; 2] = [BLOCK_MACROS, "trustbelt-dsl"];

/// The crate whose macros a domain crate writes its blocks with.
pub const BLOCK_MACROS: &str = "trustbelt-macros";

/// What a member of the workspace is, which decides the rules it is held to.
///
/// A crate is proved when its manifest sets `[package.metadata.verus] verify = true`: that is the
/// key `cargo verus` reads to decide which crates it verifies, and the tool reads the same key, so
/// a crate cannot be proved for Verus and plain for the rules, or the reverse. The rule
/// `declared` refuses every other key of that table, so nothing else can change what Verus does
/// with the crate. Only the domain is proved: every proved crate other than the frame and its
/// macros is a domain crate, and what stands around a domain (a store, an application, an adapter)
/// is a plain crate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// `trustbelt-domain`, the frame. It must be proved.
    Frame,
    /// A proved crate other than the frame, however it reaches the frame (directly, through
    /// another crate, or not at all).
    Domain,
    /// A crate Verus does not verify that reaches the frame, directly or through other crates,
    /// for any build, its tests' included: a crate of tests, a store, an application, an adapter.
    Plain,
    /// The frame's macros, `trustbelt-macros` and `trustbelt-dsl`, as members of the frame's own
    /// workspace: one whose members include the frame. They are known as the frame is, by name
    /// and by being members of that workspace; elsewhere a crate so named is no macro of the
    /// frame, and the rule `provenance` accepts the frame's macros only from crates.io, at the
    /// frame's version, where the names belong to the frame's maintainers.
    Macros,
}

/// The key of `[package.metadata.trustbelt]` that made a proved crate an application crate, until
/// the release that proved the domain alone: the rule `declared` refuses it, and says what to
/// write now.
pub const LAYER: &str = "layer";

/// `[workspace.metadata.trustbelt]` of the root manifest.
#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Settings {
    pub verus: Pins,
}

/// `[workspace.metadata.trustbelt.verus]`: which Verus and which Rust prove the workspace.
#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Pins {
    /// The release of Verus, such as `0.2026.11.02.8bf68ee`.
    pub release: String,
    /// The Rust toolchain that release was built with, such as `1.99.1`.
    pub toolchain: String,
    /// The version of `vstd` that release proves with, such as `0.0.0-2026-11-01-0251`. The
    /// lockfile must hold exactly this one, from crates.io with a checksum (rule `provenance`).
    pub vstd: String,
    /// The sha256 of the release's archive for each platform, such as `arm64-macos`.
    pub sha256: BTreeMap<String, String>,
}

/// The pins of the Verus this release of the tool was proved with, its frame and its macros: what
/// a message shows a workspace that has none, to paste into its root manifest. The tool reads
/// nothing from here, and has no default: a workspace states its pins. A test holds this text to
/// the root manifest of the repository the release is made from.
pub const PINS: &str = r#"[workspace.metadata.trustbelt.verus]
release = "0.2026.11.02.8bf68ee"
toolchain = "1.99.1"
vstd = "0.0.0-2026-11-01-0251"

[workspace.metadata.trustbelt.verus.sha256]
arm64-linux = "bc28850dd5efd1679a4cf4ffd3309921c3523c69fa4757079e5d12d4122d400d"
arm64-macos = "3086974d1afebf8b9f6fee2939b626486a12248c0dab528b9262ea652b863326"
arm64-win = "736715248fd3a3299a837bc41a4d12b8006cec61d443baf542dbf04acdd8a8b6"
x86-linux = "f3a0119292df8855e4435da8130bee1873b0e6a60c306accf81a08ea687bba3c"
x86-macos = "c43dc9bac0a35a7551ffd56c838abe6145b85867b50506200631eccf221acd2e"
x86-win = "221f471d5925c4b55362cbd20a1bb15333338962902c2283b3f2b4d4c8930456"
"#;

impl Settings {
    /// Reads the settings from the workspace's metadata, as `cargo metadata` gives it.
    pub fn read(metadata: &serde_json::Value) -> Result<Settings> {
        let paste = format!(
            "those of the Verus this release of the tool, `trustbelt {}`, was proved with are\n\n\
             {PINS}",
            env!("CARGO_PKG_VERSION")
        );
        let Some(table) = metadata.get("trustbelt") else {
            bail!(
                "the root Cargo.toml has no [workspace.metadata.trustbelt.verus]: the release of \
                 Verus, its Rust toolchain, its `vstd` and the sha256 of its archive for each \
                 platform, for which the tool has no default. Add them; {paste}"
            );
        };
        serde_json::from_value(table.clone()).with_context(|| {
            format!(
                "[workspace.metadata.trustbelt] of the root Cargo.toml is not \
                 {{ verus = {{ release, toolchain, vstd, sha256 = {{ <platform> = <hash> }} }} }}: \
                 {paste}"
            )
        })
    }
}

/// The root manifest of the workspace that holds a directory, read as written, with the pins it
/// states. `setup` and `new` read it so: `cargo metadata` refuses a workspace of no members, which
/// is what a workspace is before `new` writes its first crate.
pub struct Root {
    /// The directory of the root manifest.
    pub dir: PathBuf,
    /// The root manifest, as written.
    pub text: String,
    pub settings: Settings,
}

impl Root {
    /// The root manifest of the workspace that holds the current directory.
    pub fn here() -> Result<Root> {
        let cwd = std::env::current_dir().context("cannot read the current directory")?;
        Root::at(&cwd)
    }

    /// The root manifest of the workspace that holds `cwd`: the first `Cargo.toml` with a
    /// `[workspace]`, in `cwd` or a directory above it.
    pub fn at(cwd: &Path) -> Result<Root> {
        for dir in cwd.ancestors() {
            let path = dir.join("Cargo.toml");
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            let document: toml_edit::DocumentMut = text
                .parse()
                .with_context(|| format!("{} does not parse as TOML", path.display()))?;
            let Some(workspace) = document.get("workspace") else {
                continue;
            };
            let metadata = workspace
                .get("metadata")
                .map_or(serde_json::Value::Null, json);
            let settings = Settings::read(&metadata)?;
            return Ok(Root {
                dir: dir.to_path_buf(),
                text,
                settings,
            });
        }
        bail!(
            "neither {} nor a directory above it holds a `Cargo.toml` with `[workspace]`: the \
             tool works in a Cargo workspace, whose root manifest states the pins of Verus. \
             Write one at the root of your repository, as\n\n{}",
            cwd.display(),
            root_example()
        )
    }
}

/// The smallest lint table of a workspace of domain crates, what a message shows a workspace that
/// has none. A domain crate takes its lints from the workspace (`[lints] workspace = true`, the
/// rule `manifest`), and the blocks write `#[cfg(verus_only)]` on what the plain build erases
/// (the rule `hidden`), a condition the compiler does not know unless the table declares it.
pub const LINTS: &str = r#"[workspace.lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(verus_only)"] }
"#;

/// Whether a root manifest's lint table declares the condition the blocks write, `verus_only`
/// (`LINTS`).
pub fn declares_verus_only(root: &toml_edit::DocumentMut) -> bool {
    root.get("workspace")
        .and_then(|w| w.get("lints"))
        .and_then(|l| l.get("rust"))
        .and_then(|r| r.get("unexpected_cfgs"))
        .and_then(|u| u.get("check-cfg"))
        .and_then(toml_edit::Item::as_array)
        .is_some_and(|conditions| {
            conditions
                .iter()
                .any(|c| c.as_str() == Some("cfg(verus_only)"))
        })
}

/// A root manifest whole, for a workspace of one's own: what a message shows a directory that has
/// none.
pub fn root_example() -> String {
    format!("[workspace]\nresolver = \"3\"\nmembers = []\n\n{LINTS}\n{PINS}")
}

/// An item of a TOML document as the JSON value `cargo metadata` would give for it.
pub fn json(item: &toml_edit::Item) -> serde_json::Value {
    use serde_json::Value as Json;
    fn value(of: &toml_edit::Value) -> Json {
        match of {
            toml_edit::Value::String(s) => Json::String(s.value().clone()),
            toml_edit::Value::Integer(i) => Json::from(*i.value()),
            toml_edit::Value::Float(f) => Json::from(*f.value()),
            toml_edit::Value::Boolean(b) => Json::Bool(*b.value()),
            toml_edit::Value::Datetime(d) => Json::String(d.value().to_string()),
            toml_edit::Value::Array(array) => Json::Array(array.iter().map(value).collect()),
            toml_edit::Value::InlineTable(table) => Json::Object(
                table
                    .iter()
                    .map(|(key, v)| (key.to_string(), value(v)))
                    .collect(),
            ),
        }
    }
    match item {
        toml_edit::Item::None => Json::Null,
        toml_edit::Item::Value(v) => value(v),
        toml_edit::Item::Table(table) => Json::Object(
            table
                .iter()
                .map(|(key, item)| (key.to_string(), json(item)))
                .collect(),
        ),
        toml_edit::Item::ArrayOfTables(tables) => Json::Array(
            tables
                .iter()
                .map(|table| {
                    Json::Object(
                        table
                            .iter()
                            .map(|(key, item)| (key.to_string(), json(item)))
                            .collect(),
                    )
                })
                .collect(),
        ),
    }
}

impl Pins {
    /// The sha256 of the archive for `platform`, or a refusal that says to add it.
    pub fn sha256(&self, platform: &str) -> Result<&str> {
        match self.sha256.get(platform) {
            Some(hash) => Ok(hash),
            None => bail!(
                "no sha256 of Verus {} for {platform}: add `{platform} = \"<sha256 of \
                 verus-{}-{platform}.zip>\"` to [workspace.metadata.trustbelt.verus.sha256]",
                self.release,
                self.release,
            ),
        }
    }
}

/// The name Verus gives its release archive for an operating system and processor, as
/// `std::env::consts` names them.
pub fn platform(os: &str, arch: &str) -> Option<&'static str> {
    match (os, arch) {
        ("macos", "aarch64") => Some("arm64-macos"),
        ("macos", "x86_64") => Some("x86-macos"),
        ("linux", "x86_64") => Some("x86-linux"),
        ("linux", "aarch64") => Some("arm64-linux"),
        ("windows", "x86_64") => Some("x86-win"),
        ("windows", "aarch64") => Some("arm64-win"),
        _ => None,
    }
}

/// The platform this tool runs on.
pub fn this_platform() -> Result<&'static str> {
    let (os, arch) = (std::env::consts::OS, std::env::consts::ARCH);
    platform(os, arch).with_context(|| format!("Verus publishes no release for {os}-{arch}"))
}

/// The tool's own home, outside every workspace: `$TRUSTBELT_HOME`, by default `~/.trustbelt`.
pub fn tool_home() -> Result<PathBuf> {
    Ok(match std::env::var_os("TRUSTBELT_HOME") {
        Some(path) => PathBuf::from(path),
        None => run::home()?.join(".trustbelt"),
    })
}

/// Where `setup` installs a release of Verus: `$TRUSTBELT_HOME/verus/<release>/verus-<platform>`,
/// with `TRUSTBELT_HOME` by default `~/.trustbelt`.
pub fn verus_dir(release: &str, platform: &str) -> Result<PathBuf> {
    Ok(tool_home()?
        .join("verus")
        .join(release)
        .join(format!("verus-{platform}")))
}

/// A workspace as cargo describes it, with the tool's settings.
pub struct Workspace {
    pub metadata: Metadata,
    pub settings: Settings,
    /// The members that reach the frame through their dependencies, of any kind.
    pub reaching: BTreeSet<PackageId>,
}

impl Workspace {
    /// The workspace that holds the current directory.
    pub fn here() -> Result<Workspace> {
        let cwd = std::env::current_dir().context("cannot read the current directory")?;
        Workspace::at(&cwd)
    }

    /// The workspace that holds `cwd`.
    pub fn at(cwd: &Path) -> Result<Workspace> {
        // `cargo metadata` runs in the same cleared environment as every other process. Its
        // toolchain is the one installed in front of it; the pins are not known yet.
        let bin = run::cargo_bin()?;
        // With every dependency resolved: which crates reach the frame is read from the graph.
        let mut command = MetadataCommand::new()
            .cargo_path(bin.join("cargo"))
            .current_dir(cwd)
            .cargo_command();
        command
            .env_clear()
            .envs(run::passed_through(std::env::vars_os()))
            .env("PATH", &bin);
        let output = command.output().context("cannot start `cargo metadata`")?;
        if !output.status.success() {
            bail!(
                "`cargo metadata` failed in {}: {}",
                cwd.display(),
                String::from_utf8_lossy(&output.stderr).trim()
            );
        }
        let text =
            String::from_utf8(output.stdout).context("`cargo metadata` printed non-UTF-8")?;
        let metadata = MetadataCommand::parse(text).context("cannot read `cargo metadata`")?;
        let settings = Settings::read(&metadata.workspace_metadata)?;
        let reaching = reaching_frame(&metadata)?;
        Ok(Workspace {
            metadata,
            settings,
            reaching,
        })
    }

    /// What the member is, or `None` for a crate the rules leave alone: one Verus does not verify
    /// and that does not reach the frame, such as this tool.
    pub fn kind(&self, package: &Package) -> Option<Kind> {
        kind(
            package,
            self.reaching.contains(&package.id),
            self.holds_the_frame(),
        )
    }

    /// Whether this is the frame's own workspace: one whose members include the frame.
    pub fn holds_the_frame(&self) -> bool {
        self.members().iter().any(|p| p.name.as_str() == FRAME)
    }

    /// The names of the frame's macros among the members, which the rule `provenance` accepts
    /// from a path as it accepts the frame.
    pub fn macro_names(&self) -> BTreeSet<&str> {
        self.of_kind(Kind::Macros)
            .into_iter()
            .map(|p| p.name.as_str())
            .collect()
    }

    /// The members of a kind.
    pub fn of_kind(&self, wanted: Kind) -> Vec<&Package> {
        self.members()
            .into_iter()
            .filter(|p| self.kind(p) == Some(wanted))
            .collect()
    }

    /// The names of the proved crates.
    pub fn proved_names(&self) -> BTreeSet<&str> {
        self.proved().into_iter().map(|p| p.name.as_str()).collect()
    }

    /// The findings of the rules of the workspace as a whole: `patches` and `provenance`.
    pub fn findings(&self) -> Result<Vec<crate::rules::Finding>> {
        let mut found = crate::rules::workspace(
            self.root(),
            &self.settings.verus.vstd,
            &self.proved_names(),
            &self.macro_names(),
        )?;
        // How the contexts of a domain of several are tied and joined, over every domain crate.
        let mut blocks = Vec::new();
        for package in self.of_kind(Kind::Domain) {
            for path in crate::modules::files(package)?.files {
                let text = std::fs::read_to_string(&path)?;
                let shown = path.strip_prefix(self.root()).unwrap_or(&path);
                blocks.extend(crate::tied::blocks_in(&package.name, shown, &text));
            }
        }
        found.extend(crate::tied::tied(&blocks));
        Ok(found)
    }

    /// The names of the domain crates, which a domain crate may depend on.
    pub fn domain_names(&self) -> BTreeSet<&str> {
        self.names_of(Kind::Domain)
    }

    /// The names of the members of a kind.
    pub fn names_of(&self, wanted: Kind) -> BTreeSet<&str> {
        self.of_kind(wanted)
            .into_iter()
            .map(|p| p.name.as_str())
            .collect()
    }

    /// The domain crates of the workspace a package depends on directly, for every build: the
    /// crates whose values it may use, which the rule `manifest` holds to crates of shared values.
    pub fn domain_dependencies(&self, package: &Package) -> Vec<&Package> {
        let domain = self.of_kind(Kind::Domain);
        package
            .dependencies
            .iter()
            .filter(|dependency| dependency.kind != cargo_metadata::DependencyKind::Development)
            .filter_map(|dependency| {
                domain
                    .iter()
                    .find(|p| p.name.as_str() == dependency.name && p.id != package.id)
                    .copied()
            })
            .collect()
    }

    pub fn root(&self) -> &Path {
        self.metadata.workspace_root.as_std_path()
    }

    pub fn members(&self) -> Vec<&Package> {
        self.metadata.workspace_packages()
    }

    /// The members whose manifest sets `[package.metadata.verus] verify = true`.
    pub fn proved(&self) -> Vec<&Package> {
        self.members().into_iter().filter(|p| proved(p)).collect()
    }

    /// The members named, in the order given, or all of them when none is named.
    pub fn chosen(&self, names: &[String]) -> Result<Vec<&Package>> {
        let members = self.members();
        if names.is_empty() {
            return Ok(members);
        }
        names
            .iter()
            .map(|name| {
                members
                    .iter()
                    .find(|p| p.name.as_str() == name)
                    .copied()
                    .with_context(|| {
                        let known: Vec<_> = members.iter().map(|p| p.name.as_str()).collect();
                        format!(
                            "`{name}` is not a package of this workspace; its packages are: {}",
                            known.join(", ")
                        )
                    })
            })
            .collect()
    }

    /// Refuses a workspace whose frame's macros are not the ones this tool was built with, with
    /// the findings of the rule `macros` and what to do: the rules, `expand` and `document` read
    /// what this tool's copy of the macros writes, and the compiler builds what the workspace's
    /// write.
    pub fn refuse_other_macros(&self) -> Result<()> {
        let found = crate::macros::findings(&self.metadata, self.root());
        if !found.is_empty() {
            let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
            bail!(
                "{}\nrefused: {} findings of the rule `macros`: the frame's macros this workspace \
                 builds its blocks with are not the ones this tool was built with, so nothing it \
                 would read of the blocks is what the compiler builds and Verus proves",
                lines.join("\n"),
                found.len()
            );
        }
        Ok(())
    }

    /// Refuses a workspace in which one build could be proved and another shipped.
    pub fn refuse_unsafe_layout(&self) -> Result<()> {
        let proved: Vec<Proved> = self.proved().iter().map(|p| Proved::of(p)).collect();
        let found = unsafe_layout(self.root(), &proved);
        if !found.is_empty() {
            bail!("{}", found.join("\n"));
        }
        Ok(())
    }
}

/// Whether the package's manifest sets `[package.metadata.verus] verify = true`.
pub fn proved(package: &Package) -> bool {
    package.metadata["verus"]["verify"] == serde_json::Value::Bool(true)
}

impl Kind {
    /// How the tool names the kind to a person.
    pub fn name(self) -> &'static str {
        match self {
            Kind::Frame => "the frame",
            Kind::Domain => "domain",
            Kind::Plain => "plain",
            Kind::Macros => "the frame's macros",
        }
    }
    /// What the kind is, in a sentence of `explain`.
    pub fn described(self) -> &'static str {
        match self {
            Kind::Frame => "the frame, `trustbelt-domain`",
            Kind::Domain => {
                "a domain crate: a proved crate, one whose manifest sets \
                 `[package.metadata.verus] verify = true`, other than the frame"
            }
            Kind::Plain => {
                "a plain crate: one Verus does not verify that reaches the frame through its \
                 dependencies"
            }
            Kind::Macros => {
                "the frame's macros, `trustbelt-macros` and `trustbelt-dsl`, members of the \
                 workspace that holds the frame"
            }
        }
    }
}

/// The kind of a package, given whether it reaches the frame and whether its workspace is the
/// frame's own, the one that holds the frame as a member.
pub fn kind(package: &Package, reaches_frame: bool, frames_workspace: bool) -> Option<Kind> {
    if package.name.as_str() == FRAME {
        Some(Kind::Frame)
    } else if frames_workspace && MACROS.contains(&package.name.as_str()) {
        Some(Kind::Macros)
    } else if proved(package) {
        Some(Kind::Domain)
    } else if reaches_frame {
        Some(Kind::Plain)
    } else {
        None
    }
}

/// The members whose dependencies, of any kind and at any depth, include a package named as the
/// frame. Read from the graph cargo resolved, so a crate that reaches the frame through another
/// crate that re-exports it is found too.
pub fn reaching_frame(metadata: &Metadata) -> Result<BTreeSet<PackageId>> {
    let resolve = metadata
        .resolve
        .as_ref()
        .context("`cargo metadata` gave no graph of dependencies")?;
    let deps: BTreeMap<&PackageId, Vec<&PackageId>> = resolve
        .nodes
        .iter()
        .map(|node| (&node.id, node.deps.iter().map(|dep| &dep.pkg).collect()))
        .collect();
    let frames: BTreeSet<&PackageId> = metadata
        .packages
        .iter()
        .filter(|p| p.name.as_str() == FRAME)
        .map(|p| &p.id)
        .collect();
    let mut reaching = BTreeSet::new();
    for member in &metadata.workspace_members {
        let mut seen: BTreeSet<&PackageId> = BTreeSet::new();
        let mut next: Vec<&PackageId> = deps.get(member).cloned().unwrap_or_default();
        while let Some(id) = next.pop() {
            if !seen.insert(id) {
                continue;
            }
            if frames.contains(id) {
                reaching.insert(member.clone());
                break;
            }
            next.extend(deps.get(id).cloned().unwrap_or_default());
        }
    }
    Ok(reaching)
}

/// A path with `.` and `..` taken out, without asking the file system.
pub fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            other => out.push(other),
        }
    }
    out
}

/// The `.rs` files of a package, sorted, outside `target/`, hidden directories and nested
/// packages.
pub fn rust_files(package: &Package) -> Result<Vec<PathBuf>> {
    let dir = package
        .manifest_path
        .parent()
        .context("a manifest without a directory")?;
    let walk = walkdir::WalkDir::new(dir)
        .sort_by_file_name()
        .into_iter()
        .filter_entry(|entry| {
            let name = entry.file_name().to_string_lossy();
            entry.depth() == 0
                || !entry.file_type().is_dir()
                || !(name == "target"
                    || name.starts_with('.')
                    || entry.path().join("Cargo.toml").is_file())
        });
    let mut files = Vec::new();
    for entry in walk {
        let entry = entry?;
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
            files.push(entry.into_path());
        }
    }
    Ok(files)
}

/// What the layout check needs to know of a proved crate.
pub struct Proved {
    pub dir: PathBuf,
    pub build_scripts: Vec<PathBuf>,
}

impl Proved {
    pub fn of(package: &Package) -> Proved {
        let dir = package
            .manifest_path
            .parent()
            .map(|dir| dir.as_std_path().to_path_buf())
            .unwrap_or_default();
        let build_scripts = package
            .targets
            .iter()
            .filter(|t| t.kind.contains(&TargetKind::CustomBuild))
            .map(|t| t.src_path.as_std_path().to_path_buf())
            .collect();
        Proved { dir, build_scripts }
    }
}

/// What is wrong with the layout: a `.cargo/` directory at the root of the workspace or above it
/// (other than `$CARGO_HOME`), and a build script of a proved crate. Each would let a change
/// prove one build and ship another.
pub fn unsafe_layout(root: &Path, proved: &[Proved]) -> Vec<String> {
    let cargo_home = run::cargo_bin()
        .ok()
        .and_then(|bin| bin.parent().map(Path::to_path_buf));
    // Cargo reads the configuration of each `.cargo/` at the workspace or above it, `config.toml`
    // or `config`; anything else there (a cache, a cargo home of its own) it does not read.
    let mut found: Vec<String> = root
        .ancestors()
        .map(|dir| dir.join(".cargo"))
        .filter(|dir| dir.is_dir() && Some(dir) != cargo_home.as_ref())
        .flat_map(|dir| {
            ["config.toml", "config"]
                .into_iter()
                .map(move |name| dir.join(name))
                .filter(|file| file.is_file())
        })
        .map(|file| {
            let under = file
                .parent()
                .and_then(Path::parent)
                .map_or_else(String::new, |dir| dir.display().to_string());
            format!(
                "cargo reads {} for every build under {under}, this workspace's among them, and a \
                 configuration there can change what is built without changing what is proved, \
                 and no record holds it. Move the workspace out from under {under}, or move that \
                 configuration to `$CARGO_HOME`, which the record of each proof holds",
                file.display()
            )
        })
        .collect();
    for crate_ in proved {
        let mut scripts = crate_.build_scripts.clone();
        let default = crate_.dir.join("build.rs");
        if default.is_file() && !scripts.contains(&default) {
            scripts.push(default);
        }
        found.extend(scripts.iter().map(|script| {
            format!(
                "{} is a build script of a proved crate, which runs code Verus never sees; \
                 delete it",
                script.display()
            )
        }));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn pinned() -> serde_json::Value {
        json!({ "trustbelt": { "verus": {
            "release": "0.2026.11.02.8bf68ee",
            "toolchain": "1.99.1",
            "vstd": "0.0.0-2026-11-01-0251",
            "sha256": { "arm64-macos": "3086", "x86-linux": "f3a0" },
        }}})
    }

    #[test]
    fn the_pins_are_read_from_the_workspace_metadata() -> Result<()> {
        let settings = Settings::read(&pinned())?;
        assert_eq!(settings.verus.release, "0.2026.11.02.8bf68ee");
        assert_eq!(settings.verus.toolchain, "1.99.1");
        assert_eq!(settings.verus.sha256("arm64-macos")?, "3086");
        assert_eq!(settings.verus.sha256("x86-linux")?, "f3a0");
        Ok(())
    }

    #[test]
    fn missing_or_unknown_pins_are_refused() {
        assert!(Settings::read(&json!(null)).is_err());
        assert!(Settings::read(&json!({ "trustbelt": { "verus": { "release": "x" } } })).is_err());
        let mut extra = pinned();
        extra["trustbelt"]["verus"]["mirror"] = json!("https://example.com");
        assert!(Settings::read(&extra).is_err());
    }

    #[test]
    fn a_platform_without_a_hash_is_refused_with_what_to_add() -> Result<()> {
        let settings = Settings::read(&pinned())?;
        let refusal = settings
            .verus
            .sha256("x86-macos")
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default();
        assert!(refusal.contains("add `x86-macos = "), "{refusal}");
        assert!(refusal.contains("verus-0.2026.11.02.8bf68ee-x86-macos.zip"));
        Ok(())
    }

    #[test]
    fn platforms_are_named_as_verus_names_its_archives() {
        assert_eq!(platform("macos", "aarch64"), Some("arm64-macos"));
        assert_eq!(platform("linux", "x86_64"), Some("x86-linux"));
        assert_eq!(platform("macos", "x86_64"), Some("x86-macos"));
        assert_eq!(platform("freebsd", "x86_64"), None);
        assert_eq!(platform("linux", "riscv64"), None);
    }

    #[test]
    fn a_cargo_directory_and_a_build_script_are_refused_by_name() -> Result<()> {
        let root = tempfile::tempdir()?;
        let member = root.path().join("domain");
        std::fs::create_dir_all(&member)?;
        let proved = [Proved {
            dir: member.clone(),
            build_scripts: vec![],
        }];
        assert_eq!(unsafe_layout(root.path(), &proved), Vec::<String>::new());

        // A `.cargo/` cargo reads no configuration from, a cargo home of its own, is no matter.
        std::fs::create_dir_all(root.path().join(".cargo/registry"))?;
        assert_eq!(unsafe_layout(root.path(), &proved), Vec::<String>::new());
        std::fs::write(root.path().join(".cargo/config.toml"), "[build]\n")?;
        std::fs::write(member.join("build.rs"), "fn main() {}")?;
        let declared = Proved {
            dir: member.clone(),
            build_scripts: vec![member.join("generate.rs")],
        };
        let found = unsafe_layout(root.path(), &[declared]);
        assert_eq!(found.len(), 3, "{found:#?}");
        let config = root.path().join(".cargo/config.toml").display().to_string();
        assert!(
            found[0].starts_with(&format!("cargo reads {config}")),
            "{}",
            found[0]
        );
        assert!(
            found[0].contains("Move the workspace out from under"),
            "{}",
            found[0]
        );
        assert!(!found[0].contains("delete"), "{}", found[0]);
        assert!(found[1].starts_with(&member.join("generate.rs").display().to_string()));
        assert!(found[2].starts_with(&member.join("build.rs").display().to_string()));
        Ok(())
    }

    /// A workspace of path crates, each `(name, its manifest after [package], its dependencies)`,
    /// read by `cargo metadata` with the graph resolved.
    fn workspace_of(crates: &[(&str, &str, &[&str])]) -> Result<(tempfile::TempDir, Metadata)> {
        let dir = tempfile::tempdir()?;
        let members: Vec<String> = crates
            .iter()
            .map(|(name, _, _)| format!("{name:?}"))
            .collect();
        std::fs::write(
            dir.path().join("Cargo.toml"),
            format!(
                "[workspace]\nresolver = \"3\"\nmembers = [{}]\n",
                members.join(", ")
            ),
        )?;
        for (name, extra, deps) in crates {
            let member = dir.path().join(name);
            std::fs::create_dir_all(member.join("src"))?;
            std::fs::write(member.join("src/lib.rs"), "")?;
            let deps: Vec<String> = deps
                .iter()
                .map(|dep| format!("{dep} = {{ path = \"../{dep}\" }}"))
                .collect();
            std::fs::write(
                member.join("Cargo.toml"),
                format!(
                    "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\
                     {extra}\n[dependencies]\n{}\n",
                    deps.join("\n")
                ),
            )?;
        }
        let metadata = MetadataCommand::new()
            .current_dir(dir.path())
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        Ok((dir, metadata))
    }

    /// The kind of each crate is stated by the table Verus reads and found by the graph, however
    /// a crate reaches the frame; a proved crate is a domain crate, whatever `layer` its manifest
    /// says (the rule `declared` refuses the line); the frame's macros are known by name in the
    /// workspace that holds the frame, and nowhere else.
    #[test]
    fn every_crate_has_the_kind_its_manifest_and_its_dependencies_give() -> Result<()> {
        let proved = "[package.metadata.verus]\nverify = true\n";
        let application = "[package.metadata.verus]\nverify = true\n\n\
                           [package.metadata.trustbelt]\nlayer = \"application\"\n";
        let elsewhere = "[package.metadata.verus]\nverify = true\n\n\
                         [package.metadata.trustbelt]\nlayer = \"domain\"\n";
        let unproved = "[package.metadata.trustbelt]\nlayer = \"application\"\n";
        let (_dir, metadata) = workspace_of(&[
            (FRAME, proved, &[]),
            ("trustbelt-dsl", "", &[]),
            (BLOCK_MACROS, "", &["trustbelt-dsl"]),
            ("desk-domain", proved, &[FRAME, BLOCK_MACROS]),
            ("desk-application", application, &[FRAME, "desk-domain"]),
            ("desk-elsewhere", elsewhere, &[FRAME]),
            ("desk-unproved", unproved, &["desk-application"]),
            ("again", "", &[FRAME]),
            ("hidden-domain", proved, &["again"]),
            ("lonely-domain", proved, &[]),
            ("desk-store", "", &["desk-domain"]),
            (
                "desk-tests",
                "[package.metadata.verus]\nverify = false\n",
                &["again"],
            ),
            ("tool", "", &[]),
        ])?;
        let reaching = reaching_frame(&metadata)?;
        let mut kinds: Vec<(&str, Option<Kind>)> = metadata
            .workspace_packages()
            .into_iter()
            .map(|p| (p.name.as_str(), kind(p, reaching.contains(&p.id), true)))
            .collect();
        kinds.sort();
        assert_eq!(
            kinds,
            [
                ("again", Some(Kind::Plain)),
                ("desk-application", Some(Kind::Domain)),
                ("desk-domain", Some(Kind::Domain)),
                ("desk-elsewhere", Some(Kind::Domain)),
                ("desk-store", Some(Kind::Plain)),
                ("desk-tests", Some(Kind::Plain)),
                ("desk-unproved", Some(Kind::Plain)),
                ("hidden-domain", Some(Kind::Domain)),
                ("lonely-domain", Some(Kind::Domain)),
                ("tool", None),
                (FRAME, Some(Kind::Frame)),
                ("trustbelt-dsl", Some(Kind::Macros)),
                (BLOCK_MACROS, Some(Kind::Macros)),
            ]
        );
        Ok(())
    }

    /// In a workspace that does not hold the frame, a crate named as the frame's macros is not
    /// taken for them: it is the author's own crate, of the kind its manifest and graph give.
    #[test]
    fn a_crate_named_as_the_frames_macros_outside_the_frames_workspace_is_not_them() -> Result<()> {
        let proved = "[package.metadata.verus]\nverify = true\n";
        let (_dir, metadata) = workspace_of(&[
            (BLOCK_MACROS, "", &[]),
            ("desk-domain", proved, &[BLOCK_MACROS]),
        ])?;
        let reaching = reaching_frame(&metadata)?;
        let mut kinds: Vec<(&str, Option<Kind>)> = metadata
            .workspace_packages()
            .into_iter()
            .map(|p| (p.name.as_str(), kind(p, reaching.contains(&p.id), false)))
            .collect();
        kinds.sort();
        assert_eq!(
            kinds,
            [("desk-domain", Some(Kind::Domain)), (BLOCK_MACROS, None)]
        );
        Ok(())
    }
}
