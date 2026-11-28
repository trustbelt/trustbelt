//! The record of a proof: what `verify` writes under `target/trustbelt/proved/`, a file for each
//! crate, once Verus proved the crate with `--no-cheating` and no error, and what it reads on the
//! next run to leave the crate as it was proved when nothing it was proved from has changed.
//!
//! A record holds, each by its sha256, what the proof read and what it was made with:
//!
//! - every file the compiler read for the crate and for each crate of path or git it builds on
//!   (the frame's macros), as the dep-info of the build lists them, each held, when the record is
//!   written, to the BLAKE3 rustc wrote there for the text it read, so that a file changed while
//!   Verus ran is never recorded for the text proved; and beside each module's file, the other
//!   place the module could stand (`name.rs` or `name/mod.rs`), which must stay empty;
//! - the manifest of each of those crates, the root manifest, `Cargo.lock`, cargo's own
//!   configuration in `$CARGO_HOME`, and the crate's name, version, place and targets;
//! - what Verus wrote for the crate and for each crate it builds on that the record does not
//!   cover by its sources (`vstd`, the frame's macros), so that an export changed under `target/`
//!   is never imported unseen;
//! - the release of the tool, the pinned Verus and the digest of the record `setup` keeps of its
//!   install, which `verify` checks before anything runs, the toolchain and what its `rustc -vV`
//!   says, the flags of the proof, and the variables the tool gives cargo that could change it;
//! - the key of the record of each proved crate of the workspace it builds on, so that a crate
//!   proved again is proved again with every crate above it.
//!
//! The key of a record is the sha256 of all of it, and a record is sealed with a key of this
//! machine (`$TRUSTBELT_HOME/proved.key`), so that one copied from another machine, or written by
//! hand, stands for nothing. A record stands only when every part of it is what stands now; no
//! time is read anywhere.

use anyhow::{Context, Result, bail};
use cargo_metadata::{Artifact, DependencyKind, Metadata, Package, PackageId};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};

use crate::blake3;
use crate::record;
use crate::run::{self, Tools};
use crate::workspace::{self, Workspace};

/// The form of a record, which a record of another form is not read as.
pub const FORM: &str = "trustbelt proof 1";

/// The variables the tool gives cargo that a record holds whatever the crate read: where cargo
/// and rustup find their homes, which hold the registry, the toolchains and cargo's
/// configuration, each as they resolve it, so that a home named and the same home by default are
/// one (`cargo run` names `CARGO_HOME`, a shell may not). `TERM` and `TMPDIR` are held only by a
/// crate whose dep-info says it read them.
const HELD: [&str; 3] = ["HOME", "CARGO_HOME", "RUSTUP_HOME"];

/// What every proof of a run is made with, the same for each crate.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Made {
    /// The release of the tool and the form of its records.
    pub tool: String,
    /// The release of Verus, the platform, its directory, the sha256 of its archive the workspace
    /// pins, and the sha256 of the record `setup` keeps of its every file.
    pub verus: Vec<String>,
    /// The pinned toolchain and what its `rustc -vV` prints.
    pub toolchain: Vec<String>,
    /// What `cargo verus` is given, but the crates, the jobs and the threads.
    pub flags: Vec<String>,
    /// The variables of `HELD`, the homes as cargo and rustup resolve them, and `PATH` and
    /// `RUSTUP_TOOLCHAIN`, as the tool gives them.
    pub environment: Vec<(String, Option<String>)>,
    /// The root manifest, `Cargo.lock` and cargo's configuration in its home: each path with its
    /// sha256, or none where there is no file.
    pub settings: Vec<(String, Option<String>)>,
}

impl Made {
    /// What a proof made now is made with.
    pub fn now(
        tools: &Tools,
        root: &Path,
        verus: &[String],
        toolchain: &str,
        flags: &[String],
    ) -> Result<Made> {
        let mut rustc = tools.command("rustc", root)?;
        rustc.arg("-vV");
        let output = rustc.output().context("cannot start `rustc -vV`")?;
        if !output.status.success() {
            bail!(
                "`rustc -vV` of the toolchain {toolchain} failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            );
        }
        let given = tools.cargo(root, &[])?;
        let given: BTreeMap<String, Option<String>> = given
            .get_envs()
            .map(|(name, value)| {
                (
                    name.to_string_lossy().into_owned(),
                    value.map(|v| v.to_string_lossy().into_owned()),
                )
            })
            .collect();
        let home = run::home()?;
        let cargo_home = run::cargo_bin()?
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default();
        let rustup_home = given
            .get("RUSTUP_HOME")
            .cloned()
            .flatten()
            .map_or_else(|| home.join(".rustup"), PathBuf::from);
        let mut environment: Vec<(String, Option<String>)> = HELD
            .iter()
            .zip([&home, &cargo_home, &rustup_home])
            .map(|(name, path)| (name.to_string(), Some(shown(path))))
            .collect();
        for name in ["PATH", "RUSTUP_TOOLCHAIN"] {
            environment.push((name.to_string(), given.get(name).cloned().flatten()));
        }
        let settings = [
            root.join("Cargo.toml"),
            root.join("Cargo.lock"),
            cargo_home.join("config.toml"),
            cargo_home.join("config"),
        ]
        .iter()
        .map(|path| (shown(path), sha256_of(path)))
        .collect();
        Ok(Made {
            tool: format!("trustbelt {} ({FORM})", env!("CARGO_PKG_VERSION")),
            verus: verus.to_vec(),
            toolchain: vec![
                toolchain.to_string(),
                String::from_utf8_lossy(&output.stdout).trim().to_string(),
            ],
            flags: flags.to_vec(),
            environment,
            settings,
        })
    }

    /// What differs from `other`, said for a person, or `None`.
    pub fn differs(&self, other: &Made, root: &Path) -> Option<String> {
        if self.tool != other.tool {
            return Some(format!(
                "the tool is another release (`{}`, proved with `{}`)",
                other.tool, self.tool
            ));
        }
        if self.verus != other.verus {
            return Some("the Verus installed is another".into());
        }
        if self.toolchain != other.toolchain {
            return Some("the Rust toolchain is another".into());
        }
        if self.flags != other.flags {
            return Some(format!(
                "the flags of the proof are others (`{}`, proved with `{}`)",
                other.flags.join(" "),
                self.flags.join(" ")
            ));
        }
        if let Some(name) = first_difference(&self.environment, &other.environment) {
            return Some(format!("the variable {name} is another"));
        }
        if let Some(path) = first_difference(&self.settings, &other.settings) {
            return Some(format!("{} changed", relative(root, &path)));
        }
        None
    }
}

/// The first key whose value differs between two lists of pairs, or that only one holds.
fn first_difference<V: PartialEq>(a: &[(String, V)], b: &[(String, V)]) -> Option<String> {
    let a: BTreeMap<&String, &V> = a.iter().map(|(k, v)| (k, v)).collect();
    let b: BTreeMap<&String, &V> = b.iter().map(|(k, v)| (k, v)).collect();
    a.keys()
        .chain(b.keys())
        .find(|key| a.get(*key) != b.get(*key))
        .map(|key| (*key).clone())
}

/// Everything a record holds of one crate, from which its key is taken.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Inputs {
    pub form: String,
    pub made: Made,
    /// The crate's name, version, package and manifest, and each of its targets.
    pub identity: Vec<String>,
    /// Each proved crate of the workspace it builds on, with the key of its record.
    pub upstream: Vec<(String, String)>,
    /// Each other crate it builds on that a record holds: of path or git, and `vstd`.
    pub around: Vec<String>,
    /// The manifest of the crate and of each crate of path or git it builds on.
    pub manifests: Vec<(String, Option<String>)>,
    /// Each file the compiler read for the crate and for the crates of path or git it builds on.
    pub files: Vec<(String, String)>,
    /// The other place of each module, where no file stood.
    pub absent: Vec<String>,
    /// What the compiler and Verus wrote for the crate, and for each crate of `around`.
    pub outputs: Vec<(String, String)>,
    /// Each variable among those the tool passes and `Made` does not hold that the dep-info says
    /// the compiler read.
    pub environment: Vec<(String, Option<String>)>,
}

/// The record of one crate's proof.
#[derive(Serialize, Deserialize, Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub name: String,
    /// What Verus reported verified.
    pub verified: u64,
    /// The sha256 of `verified` and `inputs`.
    pub key: String,
    /// The keyed BLAKE3 of the form, the name, the count and the key, with this machine's key.
    pub seal: String,
    pub inputs: Inputs,
}

/// The sha256 of what a record holds: its count and its inputs.
pub fn key_of(verified: u64, inputs: &Inputs) -> String {
    let text = serde_json::to_vec(&(verified, inputs)).unwrap_or_default();
    record::hex(&Sha256::digest(&text))
}

/// The key this machine seals its records with.
pub struct Seal {
    key: [u8; 32],
}

impl Seal {
    /// The key in `$TRUSTBELT_HOME/proved.key`, made of 32 random bytes the first time.
    pub fn of_this_machine() -> Result<Seal> {
        let path = workspace::tool_home()?.join("proved.key");
        Seal::at(&path)
    }

    pub fn at(path: &Path) -> Result<Seal> {
        if !path.exists() {
            let dir = path.parent().context("a key without a directory")?;
            std::fs::create_dir_all(dir)
                .with_context(|| format!("cannot make {}", dir.display()))?;
            let fresh = dir.join(format!("proved.key.{}", std::process::id()));
            std::fs::write(&fresh, random()?)
                .with_context(|| format!("cannot write {}", fresh.display()))?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(&fresh, std::fs::Permissions::from_mode(0o600))?;
            }
            // A link fails where another run made the key first; that one is kept.
            let linked = std::fs::hard_link(&fresh, path);
            let _ = std::fs::remove_file(&fresh);
            if let Err(error) = linked
                && !path.exists()
            {
                bail!("cannot make {}: {error}", path.display());
            }
        }
        let bytes =
            std::fs::read(path).with_context(|| format!("cannot read {}", path.display()))?;
        let key: [u8; 32] = bytes.as_slice().try_into().map_err(|_| {
            anyhow::anyhow!(
                "{} holds {} bytes, not the 32 of a key; delete it, and the next run makes \
                 another (every crate is then proved again)",
                path.display(),
                bytes.len()
            )
        })?;
        Ok(Seal { key })
    }

    fn mark(&self, name: &str, verified: u64, key: &str) -> String {
        blake3::Hasher::keyed(&self.key)
            .update(format!("{FORM}\n{name}\n{verified}\n{key}\n").as_bytes())
            .hex()
    }
}

/// 32 bytes no one can guess.
fn random() -> Result<[u8; 32]> {
    let mut bytes = [0u8; 32];
    #[cfg(unix)]
    {
        use std::io::Read;
        std::fs::File::open("/dev/urandom")
            .and_then(|mut file| file.read_exact(&mut bytes))
            .context("cannot read /dev/urandom")?;
    }
    #[cfg(not(unix))]
    {
        use std::hash::{BuildHasher, Hasher};
        let mut hasher = blake3::Hasher::new();
        for _ in 0..8 {
            let mut one = std::collections::hash_map::RandomState::new().build_hasher();
            one.write_u128(
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos()),
            );
            one.write_u32(std::process::id());
            hasher.update(&one.finish().to_le_bytes());
        }
        bytes = hasher.finalize();
    }
    Ok(bytes)
}

/// Where the records of a workspace stand: `target/trustbelt/proved/`.
pub fn dir_of(workspace: &Workspace) -> PathBuf {
    workspace
        .metadata
        .target_directory
        .as_std_path()
        .join("trustbelt")
        .join("proved")
}

fn path_of(dir: &Path, name: &str) -> PathBuf {
    dir.join(format!("{name}.json"))
}

/// Writes a record, whole or not at all: a record half written is no record.
pub fn write(dir: &Path, record: &Record) -> Result<()> {
    std::fs::create_dir_all(dir).with_context(|| format!("cannot make {}", dir.display()))?;
    let path = path_of(dir, &record.name);
    let fresh = dir.join(format!("{}.json.{}", record.name, std::process::id()));
    std::fs::write(&fresh, serde_json::to_string_pretty(record)?)
        .with_context(|| format!("cannot write {}", fresh.display()))?;
    std::fs::rename(&fresh, &path).with_context(|| format!("cannot write {}", path.display()))
}

/// Removes the record of a crate, if there is one.
pub fn remove(dir: &Path, name: &str) -> Result<()> {
    match std::fs::remove_file(path_of(dir, name)) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(error) => Err(error).with_context(|| format!("cannot remove the record of {name}")),
    }
}

/// The sha256 of each file read in a run, read once.
#[derive(Default)]
pub struct Hashes {
    sha: HashMap<PathBuf, Option<String>>,
}

impl Hashes {
    /// The sha256 of a file, or `None` where it cannot be read.
    pub fn of(&mut self, path: &Path) -> Option<String> {
        self.sha
            .entry(path.to_path_buf())
            .or_insert_with(|| sha256_of(path))
            .clone()
    }
}

fn sha256_of(path: &Path) -> Option<String> {
    record::digest_of(path).ok()
}

/// A path as a record holds it.
fn shown(path: &Path) -> String {
    path.display().to_string()
}

/// A path as a person reads it: from the root of the workspace where it stands under it.
fn relative(root: &Path, path: &str) -> String {
    Path::new(path)
        .strip_prefix(root)
        .map_or(path.to_string(), |p| p.display().to_string())
}

/// What a proved crate of the workspace is and builds on, as the workspace describes it now.
pub struct Crate<'a> {
    pub package: &'a Package,
    pub identity: Vec<String>,
    /// The proved crates of the workspace it builds on, by name.
    pub upstream: Vec<&'a Package>,
    /// The crates of path or git it builds on, whose sources a record holds.
    pub sources: Vec<&'a Package>,
    /// The crates from a registry that Verus verifies, whose outputs a record holds: `vstd`.
    pub verified: Vec<&'a Package>,
    /// A proved crate of path outside the workspace it builds on, which no record covers.
    pub outside: Option<String>,
    /// The manifest of the crate and of each of `sources`, with its sha256 now.
    pub manifests: Vec<(String, Option<String>)>,
}

impl<'a> Crate<'a> {
    pub fn of(metadata: &'a Metadata, package: &'a Package, hashes: &mut Hashes) -> Crate<'a> {
        let mut identity = vec![
            package.name.to_string(),
            package.version.to_string(),
            package.id.repr.clone(),
            package.manifest_path.to_string(),
        ];
        for target in &package.targets {
            let kinds: Vec<String> = target.kind.iter().map(ToString::to_string).collect();
            identity.push(format!(
                "{} {} {}",
                kinds.join(","),
                target.name,
                target.src_path
            ));
        }
        let packages: HashMap<&PackageId, &Package> =
            metadata.packages.iter().map(|p| (&p.id, p)).collect();
        let members: BTreeSet<&PackageId> = metadata.workspace_members.iter().collect();
        let nodes: HashMap<&PackageId, &cargo_metadata::Node> = metadata
            .resolve
            .iter()
            .flat_map(|resolve| resolve.nodes.iter())
            .map(|node| (&node.id, node))
            .collect();
        let (mut upstream, mut sources, mut verified) = (Vec::new(), Vec::new(), Vec::new());
        let mut outside = None;
        let mut seen: BTreeSet<&PackageId> = BTreeSet::new();
        let mut next = vec![&package.id];
        while let Some(id) = next.pop() {
            let Some(node) = nodes.get(id) else { continue };
            for dep in &node.deps {
                // What builds the library: its dependencies and those of a build script, not those
                // of its tests.
                let builds = dep.dep_kinds.is_empty()
                    || dep
                        .dep_kinds
                        .iter()
                        .any(|kind| kind.kind != DependencyKind::Development);
                if !builds || dep.pkg == package.id || !seen.insert(&dep.pkg) {
                    continue;
                }
                let Some(found) = packages.get(&dep.pkg).copied() else {
                    continue;
                };
                let from_path_or_git = found
                    .source
                    .as_ref()
                    .is_none_or(|source| source.repr.starts_with("git+"));
                if members.contains(&found.id) && workspace::proved(found) {
                    upstream.push(found);
                } else if from_path_or_git {
                    if workspace::proved(found) {
                        outside = Some(found.name.to_string());
                    }
                    sources.push(found);
                    next.push(&found.id);
                } else if workspace::proved(found) {
                    verified.push(found);
                }
            }
        }
        upstream.sort_by(|a, b| a.name.cmp(&b.name));
        sources.sort_by(|a, b| a.id.cmp(&b.id));
        verified.sort_by(|a, b| a.id.cmp(&b.id));
        let manifests = std::iter::once(package)
            .chain(sources.iter().copied())
            .map(|p| {
                let path = p.manifest_path.as_std_path();
                (shown(path), hashes.of(path))
            })
            .collect();
        Crate {
            package,
            identity,
            upstream,
            sources,
            verified,
            outside,
            manifests,
        }
    }

    fn name(&self) -> &str {
        self.package.name.as_str()
    }

    fn around(&self) -> Vec<String> {
        self.sources
            .iter()
            .chain(self.verified.iter())
            .map(|p| p.id.repr.clone())
            .collect()
    }

    /// The proved crates it builds on with the keys of their records, or the first that has none.
    fn upstream_keys(
        &self,
        keys: &BTreeMap<String, String>,
    ) -> std::result::Result<Vec<(String, String)>, String> {
        self.upstream
            .iter()
            .map(|up| {
                let name = up.name.to_string();
                match keys.get(&name) {
                    Some(key) => Ok((name, key.clone())),
                    None => Err(name),
                }
            })
            .collect()
    }
}

/// The record of `krate` in `dir`, if it stands: sealed by this machine, of what the workspace
/// holds now, made as a proof made now would be (`made`), and above the records that stand of the
/// crates it builds on (`keys`, by name). Otherwise why not, for a person.
pub fn standing(
    dir: &Path,
    seal: &Seal,
    made: &Made,
    krate: &Crate,
    keys: &BTreeMap<String, String>,
    root: &Path,
    hashes: &mut Hashes,
) -> std::result::Result<Record, String> {
    let name = krate.name();
    let path = path_of(dir, name);
    let Ok(text) = std::fs::read_to_string(&path) else {
        return Err("no proof of it is recorded".into());
    };
    let Ok(record) = serde_json::from_str::<Record>(&text) else {
        return Err(format!(
            "{} is not a record this tool writes",
            relative(root, &shown(&path))
        ));
    };
    let inputs = &record.inputs;
    if record.name != name
        || record.key != key_of(record.verified, inputs)
        || record.seal != seal.mark(name, record.verified, &record.key)
    {
        return Err(
            "its record is not sealed by this machine's key, so nothing says a proof made here \
             wrote it"
                .into(),
        );
    }
    if inputs.form != FORM {
        return Err("its record is of another form".into());
    }
    if let Some(why) = inputs.made.differs(made, root) {
        return Err(why);
    }
    if inputs.identity != krate.identity {
        return Err("its name, version, place or targets changed".into());
    }
    match krate.upstream_keys(keys) {
        Err(up) => return Err(format!("it depends on `{up}`, which is proved again")),
        Ok(now) if now != inputs.upstream => {
            let up = first_difference(&inputs.upstream, &now).unwrap_or_default();
            return Err(format!(
                "`{up}`, which it depends on, was proved again since"
            ));
        }
        Ok(_) => {}
    }
    if inputs.around != krate.around() {
        return Err("the crates it builds on are others".into());
    }
    if let Some(path) = first_difference(&inputs.manifests, &krate.manifests) {
        return Err(format!("{} changed", relative(root, &path)));
    }
    for (path, digest) in &inputs.files {
        match hashes.of(Path::new(path)) {
            None => return Err(format!("{} is gone", relative(root, path))),
            Some(now) if now != *digest => {
                return Err(format!("{} changed", relative(root, path)));
            }
            Some(_) => {}
        }
    }
    if let Some(path) = inputs.absent.iter().find(|p| Path::new(p).exists()) {
        return Err(format!(
            "{} was added, where the module of a file it was proved from could stand",
            relative(root, path)
        ));
    }
    for (path, digest) in &inputs.outputs {
        if hashes.of(Path::new(path)).as_deref() != Some(digest.as_str()) {
            return Err(format!(
                "{}, which the compiler or Verus wrote, is gone or changed",
                relative(root, path)
            ));
        }
    }
    for (name, value) in &inputs.environment {
        if std::env::var(name).ok() != *value {
            return Err(format!(
                "the variable {name}, which its build read, is another"
            ));
        }
    }
    Ok(record)
}

/// What the dep-info of a library lists: the files the compiler read, the BLAKE3 it wrote for
/// each, and the variables it read.
#[derive(Debug, Default, PartialEq)]
pub struct DepInfo {
    pub files: Vec<PathBuf>,
    pub checksums: BTreeMap<PathBuf, String>,
    pub environment: Vec<(String, Option<String>)>,
}

/// Reads a dep-info, whose paths are relative to the workspace's root:
/// `# checksum:blake3=<hex> file_len:<n> <path>` and `# env-dep:<name>[=<value>]` beside the
/// lines of files.
pub fn dep_info(root: &Path, text: &str) -> DepInfo {
    let mut info = DepInfo {
        files: crate::compiled::dependencies(root, text),
        ..DepInfo::default()
    };
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("# checksum:blake3=")
            && let Some((digest, rest)) = rest.split_once(' ')
            && let Some((_, path)) = rest.split_once(' ')
        {
            let path = workspace::normal(&root.join(path.replace("\\ ", " ")));
            info.checksums.insert(path, digest.to_string());
        } else if let Some(rest) = line.strip_prefix("# env-dep:") {
            let (name, value) = match rest.split_once('=') {
                Some((name, value)) => (name, Some(value.to_string())),
                None => (rest, None),
            };
            info.environment.push((name.to_string(), value));
        }
    }
    info
}

/// The other place the module of a file could stand, where a file added would make the compiler
/// refuse the crate or read it instead: `a/b/mod.rs` for `a/b.rs`, and `a/b.rs` for `a/b/mod.rs`.
pub fn other_place(file: &Path) -> Option<PathBuf> {
    if file.extension().is_none_or(|e| e != "rs") {
        return None;
    }
    if file.file_name().is_some_and(|n| n == "mod.rs") {
        let dir = file.parent()?;
        Some(dir.with_extension("rs"))
    } else {
        Some(file.with_extension("").join("mod.rs"))
    }
}

/// What the compiler and Verus wrote for a library: the files cargo names, and the export of
/// Verus beside the metadata (`libdesk-1a2b.rmeta` has `libdesk-1a2b.vir`).
pub fn outputs_of(artifact: &Artifact) -> Vec<PathBuf> {
    let mut outputs: Vec<PathBuf> = Vec::new();
    for file in &artifact.filenames {
        let file = file.as_std_path().to_path_buf();
        let export = file.with_extension("vir");
        outputs.push(file);
        if export.is_file() {
            outputs.push(export);
        }
    }
    outputs.sort();
    outputs.dedup();
    outputs
}

/// The record of a proof just made of `krate`, from what cargo reported built in the run
/// (`built`): or why none can be written, for a person. `keys` are those of the records that stand
/// of the proved crates it builds on.
#[allow(clippy::too_many_arguments)]
pub fn take(
    seal: &Seal,
    made: &Made,
    krate: &Crate,
    keys: &BTreeMap<String, String>,
    built: &BTreeMap<PackageId, Vec<Artifact>>,
    verified: u64,
    root: &Path,
    hashes: &mut Hashes,
) -> std::result::Result<Record, String> {
    if let Some(outside) = &krate.outside {
        return Err(format!(
            "it builds on `{outside}`, a proved crate outside the workspace, which no record \
             covers"
        ));
    }
    let upstream = krate
        .upstream_keys(keys)
        .map_err(|up| format!("`{up}`, which it depends on, has no record that stands"))?;
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    let mut absent: BTreeSet<String> = BTreeSet::new();
    let mut outputs: BTreeMap<String, String> = BTreeMap::new();
    let mut environment: BTreeMap<String, Option<String>> = BTreeMap::new();
    let held: BTreeSet<&str> = made.environment.iter().map(|(n, _)| n.as_str()).collect();
    let with_sources = std::iter::once((krate.package, true))
        .chain(krate.sources.iter().map(|p| (*p, true)))
        .chain(krate.verified.iter().map(|p| (*p, false)));
    for (package, read) in with_sources {
        let artifacts = built.get(&package.id).map(Vec::as_slice).unwrap_or(&[]);
        if artifacts.is_empty() {
            return Err(format!("cargo reported no build of `{}`", package.name));
        }
        for artifact in artifacts {
            for output in outputs_of(artifact) {
                let digest = hashes
                    .of(&output)
                    .ok_or_else(|| format!("{} is gone", relative(root, &shown(&output))))?;
                outputs.insert(shown(&output), digest);
            }
            if !read {
                continue;
            }
            let info_path = artifact
                .filenames
                .iter()
                .filter_map(|output| crate::compiled::dep_info_of(output.as_std_path()))
                .find(|path| path.is_file())
                .ok_or_else(|| format!("the compiler left no dep-info of `{}`", package.name))?;
            let text = std::fs::read_to_string(&info_path)
                .map_err(|e| format!("cannot read {}: {e}", info_path.display()))?;
            let info = dep_info(root, &text);
            for file in &info.files {
                let show = relative(root, &shown(file));
                let Some(checksum) = info.checksums.get(file) else {
                    return Err(format!("rustc wrote no checksum of {show}"));
                };
                let content = std::fs::read(file)
                    .map_err(|_| format!("{show} is gone since Verus read it"))?;
                if blake3::hex(&content) != *checksum {
                    return Err(format!("{show} changed while Verus ran"));
                }
                files.insert(shown(file), record::hex(&Sha256::digest(&content)));
                if let Some(other) = other_place(file)
                    && !other.exists()
                {
                    absent.insert(shown(&other));
                }
            }
            for (name, value) in info.environment {
                if run::PASSED.contains(&name.as_str()) && !held.contains(name.as_str()) {
                    let now = std::env::var(&name).ok();
                    if now != value {
                        return Err(format!("the variable {name} changed while Verus ran"));
                    }
                    environment.insert(name, now);
                }
            }
        }
    }
    // What the manifests were when the run began, so that one changed while it ran is never
    // recorded as proved.
    let mut now = Hashes::default();
    for (path, digest) in &krate.manifests {
        if now.of(Path::new(path)) != *digest {
            return Err(format!("{} changed while Verus ran", relative(root, path)));
        }
    }
    let inputs = Inputs {
        form: FORM.to_string(),
        made: made.clone(),
        identity: krate.identity.clone(),
        upstream,
        around: krate.around(),
        manifests: krate.manifests.clone(),
        files: files.into_iter().collect(),
        absent: absent.into_iter().collect(),
        outputs: outputs.into_iter().collect(),
        environment: environment.into_iter().collect(),
    };
    let key = key_of(verified, &inputs);
    let name = krate.name().to_string();
    Ok(Record {
        seal: seal.mark(&name, verified, &key),
        name,
        verified,
        key,
        inputs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_dep_info_gives_its_files_their_checksums_and_its_variables() {
        let text = "/w/target/debug/deps/desk-1.d: desk/src/lib.rs desk/src/a\\ b.rs\n\n\
                    desk/src/lib.rs:\ndesk/src/a\\ b.rs:\n\n# env-dep:VERUSDOC\n\
                    # env-dep:TERM=dumb\n\
                    # checksum:blake3=00aa file_len:9 desk/src/lib.rs\n\
                    # checksum:blake3=11bb file_len:3 desk/src/a b.rs\n";
        let info = dep_info(Path::new("/w"), text);
        assert_eq!(
            info.files,
            [
                PathBuf::from("/w/desk/src/lib.rs"),
                PathBuf::from("/w/desk/src/a b.rs")
            ]
        );
        assert_eq!(
            info.checksums.get(Path::new("/w/desk/src/a b.rs")),
            Some(&"11bb".to_string())
        );
        assert_eq!(
            info.environment,
            [
                ("VERUSDOC".to_string(), None),
                ("TERM".to_string(), Some("dumb".to_string()))
            ]
        );
    }

    #[test]
    fn a_module_has_one_other_place() {
        assert_eq!(
            other_place(Path::new("/w/src/order.rs")),
            Some(PathBuf::from("/w/src/order/mod.rs"))
        );
        assert_eq!(
            other_place(Path::new("/w/src/order/mod.rs")),
            Some(PathBuf::from("/w/src/order.rs"))
        );
        assert_eq!(other_place(Path::new("/w/src/table.txt")), None);
    }

    /// A workspace of two proved crates, `values` and `desk` above it, and macros of path that
    /// `desk` builds on standing outside the workspace's directory; with what a run of Verus leaves
    /// of each under `target/`: its outputs, and its dep-info with the BLAKE3 of each file read.
    struct Fixture {
        _dir: tempfile::TempDir,
        root: PathBuf,
        metadata: Metadata,
        made: Made,
        seal: Seal,
        records: PathBuf,
    }

    const PROVED: &str = "\n[package.metadata.verus]\nverify = true\n";

    fn manifest(name: &str, deps: &str, extra: &str) -> String {
        format!(
            "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\n\
             [dependencies]\n{deps}{extra}"
        )
    }

    fn put(path: &Path, text: &str) -> Result<()> {
        std::fs::create_dir_all(path.parent().context("no parent")?)?;
        std::fs::write(path, text)?;
        Ok(())
    }

    fn fixture() -> Result<Fixture> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("w");
        put(
            &root.join("Cargo.toml"),
            "[workspace]\nresolver = \"3\"\nmembers = [\"values\", \"desk\"]\n",
        )?;
        put(
            &root.join("values/Cargo.toml"),
            &manifest("values", "", PROVED),
        )?;
        put(&root.join("values/src/lib.rs"), "pub fn v() {}\n")?;
        put(
            &root.join("desk/Cargo.toml"),
            &manifest(
                "desk",
                "values = { path = \"../values\" }\nmacros = { path = \"../../outside/macros\" }\n",
                PROVED,
            ),
        )?;
        put(&root.join("desk/src/lib.rs"), "mod order;\n")?;
        put(&root.join("desk/src/order.rs"), "pub fn o() {}\n")?;
        put(&root.join("desk/src/table.txt"), "a table\n")?;
        let outside = dir.path().join("outside/macros");
        put(&outside.join("Cargo.toml"), &manifest("macros", "", ""))?;
        put(&outside.join("src/lib.rs"), "pub fn m() {}\n")?;
        let metadata = cargo_metadata::MetadataCommand::new()
            .current_dir(&root)
            .other_options(vec!["--offline".to_string()])
            .exec()?;
        let made = Made {
            tool: "trustbelt test".into(),
            verus: vec!["verus".into()],
            toolchain: vec!["1.99.1".into()],
            flags: vec!["--no-cheating".into()],
            environment: vec![("HOME".into(), Some("/home/a".into()))],
            settings: vec![(
                shown(&root.join("Cargo.lock")),
                sha256_of(&root.join("Cargo.lock")),
            )],
        };
        let seal = Seal::at(&dir.path().join("home/proved.key"))?;
        let records = root.join("target/trustbelt/proved");
        Ok(Fixture {
            _dir: dir,
            root,
            metadata,
            made,
            seal,
            records,
        })
    }

    impl Fixture {
        fn package(&self, name: &str) -> Result<&Package> {
            self.metadata
                .packages
                .iter()
                .find(|p| p.name.as_str() == name)
                .context("no such package")
        }

        /// What a build of `name` leaves: its metadata and export, and its dep-info of `read`.
        fn build(&self, name: &str, read: &[PathBuf]) -> Result<Artifact> {
            let deps = self.root.join("target/debug/deps");
            let rmeta = deps.join(format!("lib{name}-1.rmeta"));
            put(&rmeta, &format!("metadata of {name}"))?;
            put(
                &deps.join(format!("lib{name}-1.vir")),
                &format!("export of {name}"),
            )?;
            let mut info = format!("{}: ", rmeta.display());
            let mut checksums = String::new();
            for file in read {
                info.push_str(&format!("{} ", file.display()));
                let bytes = std::fs::read(file)?;
                checksums.push_str(&format!(
                    "# checksum:blake3={} file_len:{} {}\n",
                    blake3::hex(&bytes),
                    bytes.len(),
                    file.display()
                ));
            }
            info.push_str("\n\n");
            for file in read {
                info.push_str(&format!("{}:\n", file.display()));
            }
            info.push_str(&format!("\n# env-dep:VERUSDOC\n{checksums}"));
            put(&deps.join(format!("{name}-1.d")), &info)?;
            let id = &self.package(name)?.id.repr;
            let json = format!(
                r#"{{"reason":"compiler-artifact","package_id":"{id}","manifest_path":"/m","target":{{"kind":["lib"],"crate_types":["lib"],"name":"{name}","src_path":"/s","edition":"2024","doc":true,"doctest":true,"test":true}},"profile":{{"opt_level":"0","debuginfo":0,"debug_assertions":true,"overflow_checks":true,"test":false}},"features":[],"filenames":["{}"],"executable":null,"fresh":false}}"#,
                rmeta.display()
            );
            Ok(serde_json::from_str(&json)?)
        }

        /// What a run of Verus on both crates leaves under `target/`, by package.
        fn built(&self) -> Result<BTreeMap<PackageId, Vec<Artifact>>> {
            let outside = self.root.join("../outside/macros/src/lib.rs");
            let mut built = BTreeMap::new();
            for (name, read) in [
                ("values", vec![self.root.join("values/src/lib.rs")]),
                (
                    "desk",
                    vec![
                        self.root.join("desk/src/lib.rs"),
                        self.root.join("desk/src/order.rs"),
                        self.root.join("desk/src/table.txt"),
                    ],
                ),
                ("macros", vec![workspace::normal(&outside)]),
            ] {
                built.insert(
                    self.package(name)?.id.clone(),
                    vec![self.build(name, &read)?],
                );
            }
            Ok(built)
        }

        /// Records both crates as proved, `values` first, and writes them.
        fn record(&self) -> Result<BTreeMap<String, Record>> {
            let built = self.built()?;
            let mut written = BTreeMap::new();
            let mut hashes = Hashes::default();
            for name in ["values", "desk"] {
                let krate = Crate::of(&self.metadata, self.package(name)?, &mut hashes);
                let keys = keys(&written);
                let record = take(
                    &self.seal,
                    &self.made,
                    &krate,
                    &keys,
                    &built,
                    7,
                    &self.root,
                    &mut hashes,
                )
                .map_err(|why| anyhow::anyhow!("{name}: {why}"))?;
                write(&self.records, &record)?;
                written.insert(name.to_string(), record);
            }
            Ok(written)
        }

        /// What stands of each crate now, as `verify` reads it, `values` first.
        fn standing(&self, made: &Made) -> Result<Vec<(String, std::result::Result<u64, String>)>> {
            let metadata = cargo_metadata::MetadataCommand::new()
                .current_dir(&self.root)
                .other_options(vec!["--offline".to_string()])
                .exec()?;
            let mut hashes = Hashes::default();
            let mut stands: BTreeMap<String, Record> = BTreeMap::new();
            let mut found = Vec::new();
            for name in ["values", "desk"] {
                let package = metadata
                    .packages
                    .iter()
                    .find(|p| p.name.as_str() == name)
                    .context("no such package")?;
                let krate = Crate::of(&metadata, package, &mut hashes);
                let outcome = standing(
                    &self.records,
                    &self.seal,
                    made,
                    &krate,
                    &keys(&stands),
                    &self.root,
                    &mut hashes,
                );
                if let Ok(record) = &outcome {
                    stands.insert(name.to_string(), record.clone());
                }
                found.push((name.to_string(), outcome.map(|r| r.verified)));
            }
            Ok(found)
        }
    }

    fn keys(records: &BTreeMap<String, Record>) -> BTreeMap<String, String> {
        records
            .iter()
            .map(|(name, record)| (name.clone(), record.key.clone()))
            .collect()
    }

    /// Both records stand while nothing changes, whatever the clocks say; the record of `desk`
    /// holds the key of `values`', its files, the outputs of both and of the macros it builds on,
    /// and the other place of each module.
    #[test]
    fn a_record_stands_while_nothing_it_holds_changes() -> Result<()> {
        let f = fixture()?;
        let written = f.record()?;
        let desk = &written["desk"].inputs;
        assert_eq!(
            desk.upstream,
            [("values".to_string(), written["values"].key.clone())]
        );
        assert!(
            desk.files
                .iter()
                .any(|(p, _)| p.ends_with("outside/macros/src/lib.rs"))
        );
        assert!(
            desk.files
                .iter()
                .any(|(p, _)| p.ends_with("desk/src/table.txt"))
        );
        assert!(
            desk.outputs
                .iter()
                .any(|(p, _)| p.ends_with("libmacros-1.vir"))
        );
        assert!(
            desk.absent
                .iter()
                .any(|p| p.ends_with("desk/src/order/mod.rs"))
        );
        assert!(
            desk.manifests
                .iter()
                .any(|(p, _)| p.ends_with("outside/macros/Cargo.toml"))
        );
        let all = [("values".to_string(), Ok(7)), ("desk".to_string(), Ok(7))];
        assert_eq!(f.standing(&f.made)?, all);
        // A file written again with what it held, at another time, changes nothing.
        let lib = f.root.join("desk/src/lib.rs");
        let text = std::fs::read(&lib)?;
        std::fs::write(&lib, &text)?;
        std::fs::File::options()
            .write(true)
            .open(&lib)?
            .set_modified(std::time::UNIX_EPOCH)?;
        assert_eq!(f.standing(&f.made)?, all);
        Ok(())
    }

    /// The why of each crate that does not stand, or `None` for one that does.
    fn whys(found: &[(String, std::result::Result<u64, String>)]) -> Vec<Option<String>> {
        found.iter().map(|(_, o)| o.clone().err()).collect()
    }

    /// Each change to what a proof read or was made with leaves the record of its crate standing
    /// for nothing, and that of every crate above it: a file read, through `include!` or
    /// otherwise, in the crate, in a dependency, in macros of path outside the workspace or behind
    /// a link; a file added where a module could stand instead; an output of Verus; a manifest; a
    /// target; and what the proof is made with.
    #[test]
    fn each_change_to_what_a_proof_read_proves_its_crate_again() -> Result<()> {
        type Change = fn(&Fixture) -> Result<()>;
        let cases: [(&str, Change, [Option<&str>; 2]); 9] = [
            (
                "a file of the crate below",
                |f| put(&f.root.join("values/src/lib.rs"), "pub fn v() { }\n"),
                [
                    Some("values/src/lib.rs changed"),
                    Some("it depends on `values`, which is proved again"),
                ],
            ),
            (
                "a file brought in by `include!`",
                |f| put(&f.root.join("desk/src/table.txt"), "another table\n"),
                [None, Some("desk/src/table.txt changed")],
            ),
            (
                "macros of path outside the workspace",
                |f| {
                    put(
                        &f.root.join("../outside/macros/src/lib.rs"),
                        "pub fn n() {}\n",
                    )
                },
                [None, Some("outside/macros/src/lib.rs changed")],
            ),
            (
                "a module's other place",
                |f| put(&f.root.join("desk/src/order/mod.rs"), "pub fn o() {}\n"),
                [None, Some("desk/src/order/mod.rs was added")],
            ),
            (
                "a file gone",
                |f| Ok(std::fs::remove_file(f.root.join("desk/src/order.rs"))?),
                [None, Some("desk/src/order.rs is gone")],
            ),
            (
                "an export of Verus under target/",
                |f| {
                    put(
                        &f.root.join("target/debug/deps/libvalues-1.vir"),
                        "a lemma that lies",
                    )
                },
                [
                    Some("libvalues-1.vir, which the compiler or Verus wrote, is gone or changed"),
                    Some("it depends on `values`, which is proved again"),
                ],
            ),
            (
                "a manifest",
                |f| {
                    let path = f.root.join("desk/Cargo.toml");
                    let text = std::fs::read_to_string(&path)?;
                    put(&path, &format!("{text}\n# a comment\n"))
                },
                [None, Some("desk/Cargo.toml changed")],
            ),
            (
                "a target found by its place",
                |f| put(&f.root.join("desk/src/bin/tool.rs"), "fn main() {}\n"),
                [None, Some("its name, version, place or targets changed")],
            ),
            (
                "a link in place of a file, to another text",
                |f| {
                    let lib = f.root.join("values/src/lib.rs");
                    let other = f.root.join("../elsewhere.rs");
                    put(&other, "pub fn w() {}\n")?;
                    std::fs::remove_file(&lib)?;
                    #[cfg(unix)]
                    std::os::unix::fs::symlink(&other, &lib)?;
                    #[cfg(not(unix))]
                    std::fs::copy(&other, &lib)?;
                    Ok(())
                },
                [
                    Some("values/src/lib.rs changed"),
                    Some("it depends on `values`, which is proved again"),
                ],
            ),
        ];
        for (what, change, expected) in cases {
            let f = fixture()?;
            f.record()?;
            change(&f)?;
            let found = whys(&f.standing(&f.made)?);
            for (why, expected) in found.iter().zip(expected) {
                match (why, expected) {
                    (None, None) => {}
                    (Some(why), Some(expected)) => {
                        assert!(why.contains(expected), "{what}: `{why}`, not `{expected}`")
                    }
                    _ => panic!("{what}: {found:?}, not {expected:?}"),
                }
            }
        }
        Ok(())
    }

    /// Another Verus, toolchain, flags, variable, lockfile or release of the tool stands no
    /// record, the crate's nor any above it.
    #[test]
    fn what_a_proof_is_made_with_changed_proves_every_crate_again() -> Result<()> {
        let f = fixture()?;
        f.record()?;
        let mut cases: Vec<(Made, &str)> = Vec::new();
        let mut made = f.made.clone();
        made.verus = vec!["another verus".into()];
        cases.push((made, "the Verus installed is another"));
        let mut made = f.made.clone();
        made.toolchain = vec!["1.99.2".into()];
        cases.push((made, "the Rust toolchain is another"));
        let mut made = f.made.clone();
        made.flags = vec![];
        cases.push((made, "the flags of the proof are others"));
        let mut made = f.made.clone();
        made.environment = vec![("HOME".into(), Some("/home/b".into()))];
        cases.push((made, "the variable HOME is another"));
        let mut made = f.made.clone();
        made.settings[0].1 = Some("0".into());
        cases.push((made, "Cargo.lock changed"));
        let mut made = f.made.clone();
        made.tool = "trustbelt 9.9.9".into();
        cases.push((made, "the tool is another release"));
        for (made, expected) in cases {
            let found = whys(&f.standing(&made)?);
            assert!(
                found[0].as_deref().is_some_and(|w| w.contains(expected)),
                "{found:?}, not `{expected}`"
            );
            assert!(found[1].is_some(), "{found:?}");
        }
        Ok(())
    }

    /// A record changed by hand, sealed with another machine's key, standing as another crate's,
    /// or copied from a workspace elsewhere stands for nothing; a crate below proved again with
    /// another result leaves the one above it to be proved again.
    #[test]
    fn a_record_not_made_here_for_this_crate_stands_for_nothing() -> Result<()> {
        let sealed = "its record is not sealed by this machine's key";
        // The count changed by hand.
        let f = fixture()?;
        let written = f.record()?;
        let mut forged = written["values"].clone();
        forged.verified = 9999;
        write(&f.records, &forged)?;
        assert!(
            whys(&f.standing(&f.made)?)[0]
                .as_deref()
                .is_some_and(|w| w.contains(sealed))
        );
        // Sealed with another key.
        let f = fixture()?;
        f.record()?;
        let other = Fixture {
            seal: Seal::at(&f.root.join("../another/proved.key"))?,
            ..fixture()?
        };
        let found = whys(
            &Fixture {
                records: f.records.clone(),
                ..other
            }
            .standing(&f.made)?,
        );
        assert!(
            found[0].as_deref().is_some_and(|w| w.contains(sealed)),
            "{found:?}"
        );
        // The record of `desk` as that of `values`.
        let f = fixture()?;
        let written = f.record()?;
        let mut swapped = written["desk"].clone();
        swapped.name = "values".into();
        write(&f.records, &swapped)?;
        assert!(
            whys(&f.standing(&f.made)?)[0]
                .as_deref()
                .is_some_and(|w| w.contains(sealed))
        );
        // Copied from the same workspace elsewhere, with this machine's key.
        let here = fixture()?;
        let there = fixture()?;
        there.record()?;
        std::fs::create_dir_all(&here.records)?;
        for name in ["values", "desk"] {
            std::fs::copy(
                there.records.join(format!("{name}.json")),
                here.records.join(format!("{name}.json")),
            )?;
        }
        let here = Fixture {
            seal: Seal::at(&there.root.join("../home/proved.key"))?,
            ..here
        };
        here.built()?;
        // Every path it holds is another workspace's: the first it meets is the lockfile's.
        let found = whys(&here.standing(&here.made)?);
        assert!(
            found[0]
                .as_deref()
                .is_some_and(|w| w.ends_with("Cargo.lock changed")),
            "{found:?}"
        );
        assert!(found[1].is_some(), "{found:?}");
        // `values` proved again with another count: `desk` is to be proved again.
        let f = fixture()?;
        f.record()?;
        let mut hashes = Hashes::default();
        let values = Crate::of(&f.metadata, f.package("values")?, &mut hashes);
        let again = take(
            &f.seal,
            &f.made,
            &values,
            &BTreeMap::new(),
            &f.built()?,
            8,
            &f.root,
            &mut hashes,
        )
        .map_err(|why| anyhow::anyhow!(why))?;
        write(&f.records, &again)?;
        let found = f.standing(&f.made)?;
        assert_eq!(found[0].1, Ok(8));
        assert!(
            found[1]
                .1
                .as_ref()
                .err()
                .is_some_and(|w| w.contains("was proved again since")),
            "{found:?}"
        );
        Ok(())
    }

    /// A file changed after the compiler read it and before the record is written is never
    /// recorded as the text proved, nor is a manifest changed while Verus ran.
    #[test]
    fn what_changed_while_verus_ran_is_not_recorded() -> Result<()> {
        let f = fixture()?;
        let built = f.built()?;
        put(&f.root.join("values/src/lib.rs"), "pub fn changed() {}\n")?;
        let mut hashes = Hashes::default();
        let values = Crate::of(&f.metadata, f.package("values")?, &mut hashes);
        let why = take(
            &f.seal,
            &f.made,
            &values,
            &BTreeMap::new(),
            &built,
            7,
            &f.root,
            &mut hashes,
        )
        .err()
        .unwrap_or_default();
        assert!(
            why.contains("values/src/lib.rs changed while Verus ran"),
            "{why}"
        );

        let f = fixture()?;
        let built = f.built()?;
        let mut hashes = Hashes::default();
        let values = Crate::of(&f.metadata, f.package("values")?, &mut hashes);
        put(
            &f.root.join("values/Cargo.toml"),
            &manifest("values", "", ""),
        )?;
        let why = take(
            &f.seal,
            &f.made,
            &values,
            &BTreeMap::new(),
            &built,
            7,
            &f.root,
            &mut hashes,
        )
        .err()
        .unwrap_or_default();
        assert!(
            why.contains("values/Cargo.toml changed while Verus ran"),
            "{why}"
        );
        // Nothing was written, and a record removed is gone.
        assert!(!f.records.join("values.json").exists());
        f.record()?;
        remove(&f.records, "values")?;
        remove(&f.records, "values")?;
        assert!(!f.records.join("values.json").exists());
        let left: Vec<_> = std::fs::read_dir(&f.records)?
            .filter_map(|e| e.ok())
            .map(|e| e.file_name())
            .collect();
        assert_eq!(left, [std::ffi::OsString::from("desk.json")]);
        Ok(())
    }

    /// The key of this machine is made once, kept, and refused when it is not a key.
    #[test]
    fn the_key_is_made_once_and_kept() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("home/proved.key");
        let first = Seal::at(&path)?;
        let again = Seal::at(&path)?;
        assert_eq!(first.key, again.key);
        assert_eq!(std::fs::read(&path)?.len(), 32);
        std::fs::write(&path, "short")?;
        let refused = Seal::at(&path)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default();
        assert!(refused.contains("not the 32 of a key"), "{refused}");
        Ok(())
    }
}
