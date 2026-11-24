//! Copies of the repository for the tests that make an author's change in one and run the tool
//! there: a copy of its own for a test that builds nothing or must not share, and a warm copy for
//! those that build, which keeps what it built across tests and runs. A warm copy stands under the
//! target directory, by its name; whoever takes it holds it alone, across the test binaries too,
//! and it is brought in line with the repository each time it is taken: every file as the
//! repository holds it, and nothing the repository does not hold, but what is built. So what a
//! test made there is undone for the next, even when the test failed, and cargo builds again only
//! what changed. The copies are read by the tests that need the repository, which are left out of
//! the published package.

#![allow(dead_code)]

use std::fs::File;
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// What a copy leaves out: what is built, the history, and Verus's own state.
const SKIPPED: [&str; 3] = ["target", ".git", ".verus"];

/// The repository this crate is developed in.
pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The files of `root`, relative to it, without what a copy leaves out.
fn files(root: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let walk = walkdir::WalkDir::new(root)
        .into_iter()
        .filter_entry(|e| !SKIPPED.iter().any(|s| e.file_name() == *s));
    for entry in walk {
        let entry = entry?;
        if entry.file_type().is_file() {
            found.push(entry.path().strip_prefix(root)?.to_path_buf());
        }
    }
    Ok(found)
}

/// The repository, copied into `to`, without what is built.
pub fn copy_into(to: &Path) -> Result<()> {
    let from = repository();
    for file in files(&from)? {
        let target = to.join(&file);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::copy(from.join(&file), &target)?;
    }
    Ok(())
}

/// A copy of the repository of its own, in the system's temporary directory.
pub fn scratch() -> Result<tempfile::TempDir> {
    let to = tempfile::tempdir()?;
    copy_into(to.path())?;
    Ok(to)
}

/// `to` brought in line with the repository: each file the repository holds written where it
/// differs or is missing, each other file removed, and what is built left as it is.
fn bring_in_line(to: &Path) -> Result<()> {
    let from = repository();
    let held = files(&from)?;
    std::fs::create_dir_all(to)?;
    for file in &held {
        let source = std::fs::read(from.join(file))?;
        let target = to.join(file);
        if std::fs::read(&target).ok().as_deref() != Some(source.as_slice()) {
            if let Some(parent) = target.parent() {
                std::fs::create_dir_all(parent)?;
            }
            std::fs::write(&target, &source)?;
        }
    }
    for file in files(to)? {
        if !held.contains(&file) {
            std::fs::remove_file(to.join(&file))?;
        }
    }
    // A directory a test made, emptied above, as `trustbelt new` makes its crate's: removed
    // whole, and not walked into. (Walked contents first, a skipped `target` would end the walk
    // of the directory that holds it, and leave such a directory behind.)
    let mut walk = walkdir::WalkDir::new(to)
        .into_iter()
        .filter_entry(|e| !SKIPPED.iter().any(|s| e.file_name() == *s));
    while let Some(entry) = walk.next() {
        let entry = entry?;
        let relative = entry.path().strip_prefix(to)?;
        if entry.file_type().is_dir()
            && !relative.as_os_str().is_empty()
            && !from.join(relative).is_dir()
        {
            std::fs::remove_dir_all(entry.path())?;
            walk.skip_current_dir();
        }
    }
    Ok(())
}

/// A warm copy, held alone until it is dropped: by a lock on a file beside it, which another
/// thread or process that takes the copy waits for.
pub struct Warm {
    dir: PathBuf,
    _lock: File,
}

impl Warm {
    pub fn path(&self) -> &Path {
        &self.dir
    }
}

/// The warm copy of this name, taken alone and brought in line with the repository: it waits for
/// whoever holds it, in this test binary or another.
pub fn warm(name: &str) -> Result<Warm> {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("warm");
    std::fs::create_dir_all(&root)?;
    let lock = File::create(root.join(format!("{name}.lock")))?;
    lock.lock()?;
    // A test that failed while it held the copy left it as it was; it is brought in line.
    let dir = root.join(name);
    bring_in_line(&dir)?;
    Ok(Warm { dir, _lock: lock })
}
