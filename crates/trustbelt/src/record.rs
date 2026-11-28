//! What `setup` installed, file by file, and the check `verify` makes of it before it calls
//! anything of Verus.
//!
//! `setup` writes a record beside the directory of a release, in the tool's own home
//! (`$TRUSTBELT_HOME`, by default `~/.trustbelt`), outside every workspace: the sha256 of the
//! archive the release was unpacked from, which is the pin of the workspace, and the sha256 of
//! every file of the release, taken from the archive once its digest matched the pin and before
//! the release is moved into place. Every file is recorded, not only those executed or linked, so
//! that none can be added or changed unseen. On arm64-macos a release holds `verus`,
//! `cargo-verus`, `rust_verify` and `z3`, which run; `libverus_builtin_macros.dylib` and
//! `libverus_state_machines_macros.dylib`, which the compiler loads; `libverus_builtin.rlib` and
//! `libvstd.rlib`, which are linked; `vstd.vir`, which holds what `vstd` states;
//! `version.json`; and `macos_allow_gatekeeper.sh`, which nothing runs.
//!
//! `verify` refuses an install with a file that differs from the record, is missing, is not in
//! it or is no plain file, and a record of another archive than the one the workspace pins.

use anyhow::{Context, Result, bail};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::Read;
use std::path::{Path, PathBuf};

/// The first line of a record, which names its form.
const HEADER: &str = "trustbelt record 1";

/// The sha256 of an archive and of every file of the release unpacked from it.
#[derive(Debug, PartialEq, Eq)]
pub struct Record {
    pub archive: String,
    /// The sha256 of each file, by its path relative to the release's directory, with `/`.
    pub files: BTreeMap<String, String>,
}

/// Where the record of the release in `dir` lives: beside it, `<dir>.sha256`.
pub fn path_of(dir: &Path) -> PathBuf {
    let mut name = dir.file_name().unwrap_or_default().to_os_string();
    name.push(".sha256");
    dir.with_file_name(name)
}

/// The digest in lower-case hexadecimal, as release pages print it.
pub fn hex(digest: &[u8]) -> String {
    digest.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The sha256 of a file, read in pieces.
pub(crate) fn digest_of(path: &Path) -> Result<String> {
    let mut file =
        std::fs::File::open(path).with_context(|| format!("cannot read {}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buffer = vec![0; 1 << 20];
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        hasher.update(&buffer[..read]);
    }
    Ok(hex(&hasher.finalize()))
}

/// Every entry under `dir`: its path relative to `dir`, and whether it is a plain file. A link is
/// no plain file, whatever it points to.
fn entries(dir: &Path) -> Result<Vec<(String, PathBuf, bool)>> {
    let mut found = Vec::new();
    for entry in walkdir::WalkDir::new(dir).min_depth(1).sort_by_file_name() {
        let entry = entry.with_context(|| format!("cannot read {}", dir.display()))?;
        if entry.file_type().is_dir() {
            continue;
        }
        let relative = entry
            .path()
            .strip_prefix(dir)
            .unwrap_or(entry.path())
            .components()
            .map(|part| part.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        found.push((
            relative,
            entry.path().to_path_buf(),
            entry.file_type().is_file(),
        ));
    }
    Ok(found)
}

impl Record {
    /// The record of the release in `dir`, unpacked from the archive whose sha256 is `archive`.
    pub fn take(dir: &Path, archive: &str) -> Result<Record> {
        let mut files = BTreeMap::new();
        for (relative, path, plain) in entries(dir)? {
            if !plain {
                bail!(
                    "{} is no plain file; a release holds only plain files",
                    path.display()
                );
            }
            files.insert(relative, digest_of(&path)?);
        }
        Ok(Record {
            archive: archive.to_owned(),
            files,
        })
    }

    pub fn text(&self) -> String {
        let mut text = format!("{HEADER}\narchive {}\n", self.archive);
        for (path, digest) in &self.files {
            text.push_str(&format!("{digest}  {path}\n"));
        }
        text
    }

    pub fn parse(text: &str) -> Option<Record> {
        let mut lines = text.lines();
        if lines.next()? != HEADER {
            return None;
        }
        let archive = lines.next()?.strip_prefix("archive ")?.to_owned();
        let mut files = BTreeMap::new();
        for line in lines {
            let (digest, path) = line.split_once("  ")?;
            files.insert(path.to_owned(), digest.to_owned());
        }
        Some(Record { archive, files })
    }
}

/// Refuses the release in `dir` unless every file in it is the one `setup` recorded, from the
/// archive whose sha256 the workspace pins. Says which file differs and what to do.
pub fn check(dir: &Path, pinned: &str) -> Result<()> {
    let again = "run `trustbelt setup` again, which installs the pinned release afresh";
    let path = path_of(dir);
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => bail!(
            "there is no record of what `trustbelt setup` installed in {} ({}: {error}), so \
             nothing says it is the pinned Verus; {again}",
            dir.display(),
            path.display()
        ),
    };
    let Some(record) = Record::parse(&text) else {
        bail!(
            "{} is not a record `trustbelt setup` writes; {again}",
            path.display()
        );
    };
    if record.archive != pinned {
        bail!(
            "{} records an install from the archive with sha256 {}, but the workspace pins {}; \
             {again}",
            path.display(),
            record.archive,
            pinned
        );
    }
    let mut seen = Vec::new();
    for (relative, file, plain) in entries(dir)? {
        let Some(recorded) = record.files.get(&relative) else {
            bail!(
                "{} is not in the release `trustbelt setup` installed; {again}",
                file.display()
            );
        };
        if !plain {
            bail!(
                "{} is no plain file, and `trustbelt setup` installed one there; {again}",
                file.display()
            );
        }
        let digest = digest_of(&file)?;
        if digest != *recorded {
            bail!(
                "{} has sha256 {digest}, but `trustbelt setup` installed one with sha256 \
                 {recorded}; {again}",
                file.display()
            );
        }
        seen.push(relative);
    }
    if let Some(missing) = record.files.keys().find(|path| !seen.contains(path)) {
        bail!(
            "{} is missing from the release `trustbelt setup` installed; {again}",
            dir.join(missing).display()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A release of the files given, in `dir/verus-arm64-macos`, recorded as from `archive`.
    fn released(dir: &Path, files: &[(&str, &str)], archive: &str) -> Result<PathBuf> {
        let release = dir.join("verus-arm64-macos");
        for (name, text) in files {
            let path = release.join(name);
            std::fs::create_dir_all(path.parent().context("no parent")?)?;
            std::fs::write(path, text)?;
        }
        let record = Record::take(&release, archive)?;
        std::fs::write(path_of(&release), record.text())?;
        Ok(release)
    }

    fn refusal(dir: &Path, pinned: &str) -> String {
        check(dir, pinned)
            .err()
            .map(|e| e.to_string())
            .unwrap_or_default()
    }

    #[test]
    fn a_record_is_read_back_as_written() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let release = released(dir.path(), &[("verus", "v"), ("lib/z3", "z")], "3086")?;
        let text = std::fs::read_to_string(path_of(&release))?;
        assert!(
            text.starts_with("trustbelt record 1\narchive 3086\n"),
            "{text}"
        );
        assert!(text.contains("  lib/z3\n"), "{text}");
        assert_eq!(Record::parse(&text), Some(Record::take(&release, "3086")?));
        assert_eq!(Record::parse("archive 3086\n"), None);
        Ok(())
    }

    /// Each way an install can stop being what `setup` put there is refused, naming the file.
    #[test]
    fn an_install_that_is_not_what_setup_recorded_is_refused() -> Result<()> {
        let files = [("verus", "v"), ("cargo-verus", "c"), ("z3", "z")];
        let dir = tempfile::tempdir()?;
        let release = released(dir.path(), &files, "3086")?;
        check(&release, "3086")?;

        assert!(refusal(&release, "f3a0").contains("but the workspace pins f3a0"));

        std::fs::write(release.join("cargo-verus"), "echo '999 verified'")?;
        let why = refusal(&release, "3086");
        assert!(
            why.starts_with(&format!(
                "{} has sha256 ",
                release.join("cargo-verus").display()
            )),
            "{why}"
        );
        assert!(
            why.ends_with("run `trustbelt setup` again, which installs the pinned release afresh")
        );

        let dir = tempfile::tempdir()?;
        let release = released(dir.path(), &files, "3086")?;
        std::fs::write(release.join("libevil.dylib"), "")?;
        assert!(refusal(&release, "3086").contains("libevil.dylib is not in the release"));

        let dir = tempfile::tempdir()?;
        let release = released(dir.path(), &files, "3086")?;
        std::fs::remove_file(release.join("z3"))?;
        assert!(refusal(&release, "3086").contains("z3 is missing from the release"));

        let dir = tempfile::tempdir()?;
        let release = released(dir.path(), &files, "3086")?;
        std::fs::remove_file(path_of(&release))?;
        assert!(refusal(&release, "3086").contains("there is no record of what"));

        #[cfg(unix)]
        {
            let dir = tempfile::tempdir()?;
            let release = released(dir.path(), &files, "3086")?;
            std::fs::rename(release.join("z3"), dir.path().join("z3"))?;
            std::os::unix::fs::symlink(dir.path().join("z3"), release.join("z3"))?;
            assert!(refusal(&release, "3086").contains("z3 is no plain file"));
        }
        Ok(())
    }
}
