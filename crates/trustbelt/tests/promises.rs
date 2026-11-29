//! The tool's main promises, held by running the built binary on a small workspace of two domain
//! crates, `desk` and `till`, which do not reach the frame: `check` runs every gate in order and stops at the first that fails,
//! no process the tool starts sees the caller's environment, a `.cargo/` directory or a build
//! script of a proved crate is refused before anything runs, and `verify` proves a crate again
//! only when something it was proved from changed, says how many stand on a record, proves the
//! crates named, judges each by what Verus reported for it, and proves in a workspace one run at a
//! time.
//!
//! They need the pinned Verus and Rust from `trustbelt setup`, and are slow the first time: the
//! workspace builds and proves `vstd` once, and every test shares it, one at a time. They read the
//! pins and the lock file of the repository this crate is developed in, so they are left out of
//! the published package.

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, MutexGuard, OnceLock};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The repository this crate is developed in.
fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// A domain crate whose one function is proved to return `value`. It is held to every rule of a
/// domain crate: it takes its lints from the workspace, and writes by hand a formula and its code
/// alone, with no number.
fn proved_crate(name: &str, function: &str, value: bool) -> [(String, String); 2] {
    [
        (
            format!("{name}/Cargo.toml"),
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\
                 publish = false\n\n[dependencies]\nvstd = \"{VSTD}\"\n\n\
                 [package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n"
            ),
        ),
        (
            format!("{name}/src/lib.rs"),
            proved_source(function, value, value),
        ),
    ]
}

/// The pinned `vstd`, as the repository's root manifest pins it.
const VSTD: &str = "=0.0.0-2026-11-01-0251";

/// A function that returns `returns` and is stated to return what its formula, `ensures`, gives:
/// the code of a formula, which a domain crate may write by hand.
fn proved_source(function: &str, ensures: bool, returns: bool) -> String {
    format!(
        "use vstd::prelude::*;\n\nverus! {{\n\npub open spec fn spec_{function}() -> bool {{\n    \
         {ensures}\n}}\n\npub fn {function}() -> (n: bool)\n    ensures\n        \
         n == spec_{function}(),\n{{\n    {returns}\n}}\n\n}} // verus!\n"
    )
}

/// The small workspace, shared by every test and used by one at a time. It stands in the target's
/// own temporary directory under one name, emptied when a run first takes it, since a static is
/// never dropped: a temporary directory of its own would be left behind by every run.
struct Small {
    dir: PathBuf,
    /// Held while the run lasts, so that another run of this test waits for the directory.
    _lock: File,
}

impl Small {
    /// The directory, taken for this run and emptied.
    fn taken() -> Result<Small> {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR"));
        std::fs::create_dir_all(root)?;
        let lock = File::create(root.join("small.lock"))?;
        lock.lock()?;
        let dir = root.join("small");
        if dir.exists() {
            std::fs::remove_dir_all(&dir)?;
        }
        std::fs::create_dir(&dir)?;
        Ok(Small { dir, _lock: lock })
    }

    fn root(&self) -> &Path {
        &self.dir
    }

    /// Writes every file as it starts, and removes what a test added.
    fn reset(&self) -> Result<()> {
        let manifest = std::fs::read_to_string(repository().join("Cargo.toml"))?;
        let pins = manifest
            .find("[workspace.metadata.trustbelt.verus]")
            .map(|start| &manifest[start..])
            .ok_or("the repository pins no Verus")?;
        assert!(
            manifest.contains(&format!("vstd = \"{VSTD}\"")),
            "the repository pins another vstd than {VSTD}"
        );
        let mut files = vec![(
            "Cargo.toml".to_string(),
            format!(
                "[workspace]\nresolver = \"3\"\nmembers = [\"desk\", \"till\"]\n\n\
                 [workspace.lints.rust]\nunsafe_code = \"forbid\"\n\n{pins}"
            ),
        )];
        files.extend(proved_crate("desk", "reopens", true));
        files.extend(proved_crate("till", "drawers", true));
        for (path, text) in files {
            let path = self.root().join(path);
            std::fs::create_dir_all(path.parent().ok_or("no parent")?)?;
            if std::fs::read_to_string(&path).ok().as_deref() != Some(text.as_str()) {
                std::fs::write(&path, text)?;
            }
        }
        // The repository's lock file, so that cargo finds `vstd` and its dependencies without
        // asking the network.
        if !self.root().join("Cargo.lock").exists() {
            std::fs::copy(
                repository().join("Cargo.lock"),
                self.root().join("Cargo.lock"),
            )?;
        }
        for added in [".cargo", "desk/build.rs"] {
            let path = self.root().join(added);
            if path.is_dir() {
                std::fs::remove_dir_all(&path)?;
            } else if path.exists() {
                std::fs::remove_file(&path)?;
            }
        }
        Ok(())
    }

    /// `trustbelt` in the workspace with these arguments and extra variables: its exit code and
    /// what it printed.
    fn run(&self, args: &[&str], vars: &[(&str, &Path)]) -> Result<(Option<i32>, String)> {
        let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
            .current_dir(self.root())
            .args(args)
            .envs(vars.iter().copied())
            .output()?;
        let printed = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        println!("$ trustbelt {}\n{printed}", args.join(" "));
        Ok((output.status.code(), printed))
    }
}

/// The small workspace, reset, for the calling test alone.
fn small() -> Result<MutexGuard<'static, Small>> {
    static SMALL: OnceLock<Mutex<Small>> = OnceLock::new();
    let shared = SMALL.get_or_init(|| Mutex::new(Small::taken().expect("the small workspace")));
    // A test that failed holding it leaves it poisoned; the reset undoes what it changed.
    let small = shared
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    small.reset()?;
    Ok(small)
}

/// The small workspace stands in the target's own temporary directory, which a run empties, and
/// not in the system's, where a static, never dropped, would leave one behind at every run.
#[test]
fn the_small_workspace_is_not_left_behind() -> Result<()> {
    let small = small()?;
    assert_eq!(
        small.root(),
        Path::new(env!("CARGO_TARGET_TMPDIR")).join("small")
    );
    Ok(())
}

/// The lines of the summary `check` prints, without their spacing and without what a gate said
/// after its state.
fn summary(printed: &str) -> Vec<String> {
    printed
        .lines()
        .skip_while(|line| *line != "check: summary")
        .skip(1)
        .take_while(|line| line.starts_with("  "))
        .map(|line| line.split(": ").next().unwrap_or(line))
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

#[test]
fn check_runs_every_gate_in_order_and_ends_with_the_proof() -> Result<()> {
    let small = small()?;
    let (code, printed) = small.run(&["check"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    let gates = ["format", "rules", "clippy", "document", "test", "verify"];
    let mut from = 0;
    for (index, gate) in gates.iter().enumerate() {
        let started = format!("check: [{}/6] {gate}: ", index + 1);
        let at = printed[from..]
            .find(&started)
            .ok_or_else(|| format!("no `{started}` after the gates before it:\n{printed}"))?;
        from += at;
    }
    assert!(
        printed.contains("verify: desk: 1 verified, 0 errors"),
        "{printed}"
    );
    assert!(
        printed.contains("verify: till: 1 verified, 0 errors"),
        "{printed}"
    );
    assert_eq!(
        summary(&printed),
        gates.map(|gate| format!("{gate} passed")),
        "{printed}"
    );
    assert!(printed.contains("check: all 6 gates passed"), "{printed}");
    Ok(())
}

#[test]
fn check_stops_at_the_first_gate_that_fails() -> Result<()> {
    let small = small()?;
    let lib = small.root().join("desk/src/lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    std::fs::write(
        &lib,
        text.replace("use vstd::prelude::*;", "use   vstd::prelude::*;"),
    )?;
    let (code, printed) = small.run(&["check"], &[])?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains("check: FAILED at format: run `trustbelt fmt`"),
        "{printed}"
    );
    assert!(!printed.contains("check: [2/6]"), "{printed}");
    assert_eq!(
        summary(&printed),
        [
            "format FAILED",
            "rules not run",
            "clippy not run",
            "document not run",
            "test not run",
            "verify not run"
        ],
        "{printed}"
    );
    Ok(())
}

/// Every variable that could change what cargo builds or Verus proves, set by the caller: none
/// reaches a process the tool starts. Each one that came through would leave a mark, or make the
/// build fail.
#[cfg(unix)]
#[test]
fn the_callers_environment_reaches_no_process_the_tool_starts() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let small = small()?;
    let outside = tempfile::tempdir()?;
    let marks = outside.path().join("marks");
    std::fs::create_dir(&marks)?;
    // A wrapper that leaves a mark and fails, so that a build it wraps cannot pass.
    let wrapper = outside.path().join("wrapper");
    std::fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\ntouch '{}/$(basename \"$0\")-ran'\nexit 1\n",
            marks.display()
        ),
    )?;
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755))?;
    let elsewhere = outside.path().join("elsewhere");
    let vars: [(&str, &Path); 6] = [
        ("RUSTC_WRAPPER", &wrapper),
        ("RUSTC", &wrapper),
        ("VERUS_Z3_PATH", &wrapper),
        ("CARGO_TARGET_DIR", &elsewhere),
        ("RUSTFLAGS", Path::new("--cfg=leaked -Dunexpected_cfgs")),
        (
            "RUSTUP_TOOLCHAIN",
            Path::new("a-toolchain-that-does-not-exist"),
        ),
    ];
    let (code, printed) = small.run(&["check"], &vars)?;
    let left: Vec<_> = std::fs::read_dir(&marks)?.collect();
    assert!(left.is_empty(), "a wrapper ran: {left:?}\n{printed}");
    assert!(
        !elsewhere.exists(),
        "cargo built in CARGO_TARGET_DIR\n{printed}"
    );
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains("check: all 6 gates passed"), "{printed}");
    Ok(())
}

#[test]
fn a_cargo_directory_or_a_build_script_is_refused_before_anything_runs() -> Result<()> {
    let small = small()?;
    std::fs::create_dir(small.root().join(".cargo"))?;
    std::fs::write(
        small.root().join(".cargo/config.toml"),
        "[build]\nrustflags = [\"--cfg\", \"leaked\"]\n",
    )?;
    let configured = format!(
        "cargo reads {} for every build under",
        small.root().join(".cargo/config.toml").display()
    );
    for command in ["check", "verify"] {
        let (code, printed) = small.run(&[command], &[])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(printed.contains(&configured), "{printed}");
        assert!(!printed.contains("check: [1/6]"), "{printed}");
        assert!(!printed.contains("verify: desk"), "{printed}");
    }

    small.reset()?;
    std::fs::write(small.root().join("desk/build.rs"), "fn main() {}\n")?;
    let script = format!(
        "{} is a build script of a proved crate",
        small.root().join("desk/build.rs").display()
    );
    for command in ["check", "verify"] {
        let (code, printed) = small.run(&[command], &[])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(printed.contains(&script), "{printed}");
        assert!(!printed.contains("check: [1/6]"), "{printed}");
        assert!(!printed.contains("verify: desk"), "{printed}");
    }
    Ok(())
}

/// The record of each crate's proof, under the workspace's `target/`.
fn record_of(small: &Small, name: &str) -> PathBuf {
    small
        .root()
        .join("target/trustbelt/proved")
        .join(format!("{name}.json"))
}

/// The last line of `verify`, and the note of the gate `verify` in `check`'s summary, when some
/// crates stand on a record.
const ON_RECORD: &str = "on the record of an earlier proof, since which nothing they were proved \
                         from changed; `--again` proves every crate again";

/// A crate proved is proved again only when something it was proved from changed: with nothing
/// changed every crate is said proved before, with its count, Verus does not run, and the last
/// line says that none was proved in this run; a change to one file proves its crate again and no
/// other; `--again` proves every crate from a clean state, and the last line is the count alone.
#[test]
fn verify_proves_a_crate_again_only_when_something_it_was_proved_from_changed() -> Result<()> {
    let small = small()?;
    let (code, printed) = small.run(&["verify", "--again"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(
        printed.contains("verify: desk: to prove: `--again`"),
        "{printed}"
    );
    for name in ["desk", "till"] {
        assert!(
            printed.contains(&format!("verify: {name}: 1 verified, 0 errors\n")),
            "{printed}"
        );
        assert!(record_of(&small, name).is_file(), "{printed}");
    }
    assert!(
        printed.contains("verify: 2 of 2 crates proved without error\n"),
        "{printed}"
    );

    let (code, printed) = small.run(&["verify"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    for name in ["desk", "till"] {
        assert!(
            printed.contains(&format!(
                "verify: {name}: 1 verified, 0 errors (proved before, nothing changed)\n"
            )),
            "{printed}"
        );
    }
    assert!(printed.contains("so Verus did not run"), "{printed}");
    assert!(!printed.contains("Verus proves with"), "{printed}");
    assert!(
        printed.contains(&format!(
            "verify: 2 of 2 crates proved without error: 0 proved in this run, 2 {ON_RECORD}\n"
        )),
        "{printed}"
    );

    let lib = small.root().join("desk/src/lib.rs");
    let text = std::fs::read_to_string(&lib)?;
    std::fs::write(&lib, format!("{text}// A word of no proof.\n"))?;
    let (code, printed) = small.run(&["verify"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(
        printed.contains("verify: desk: to prove: desk/src/lib.rs changed"),
        "{printed}"
    );
    assert!(
        printed.contains("verify: desk: 1 verified, 0 errors\n"),
        "{printed}"
    );
    assert!(
        printed.contains("verify: till: 1 verified, 0 errors (proved before, nothing changed)"),
        "{printed}"
    );
    assert!(
        printed.contains(&format!(
            "verify: 2 of 2 crates proved without error: 1 proved in this run, 1 {ON_RECORD}\n"
        )),
        "{printed}"
    );

    let (code, printed) = small.run(&["verify", "--again"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(!printed.contains("proved before"), "{printed}");
    for name in ["desk", "till"] {
        assert!(
            printed.contains(&format!("verify: {name}: 1 verified, 0 errors\n")),
            "{printed}"
        );
    }
    assert!(
        printed.contains("verify: 2 of 2 crates proved without error\n"),
        "{printed}"
    );

    // `check` says it too, in its summary, and with `--again` proves both.
    let (code, printed) = small.run(&["check"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(
        printed.contains(&format!(
            "  verify   passed: 0 proved in this run, 2 {ON_RECORD}\n"
        )),
        "{printed}"
    );
    let (code, printed) = small.run(&["check", "--again"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains("  verify   passed\n"), "{printed}");
    assert!(!printed.contains("proved before"), "{printed}");
    Ok(())
}

/// Two runs at once in one workspace: the second waits for the first, says so, and goes on once
/// it ended, and both pass; a run killed leaves the workspace to the next (`a_run_cut_short_..`).
#[cfg(unix)]
#[test]
fn a_second_run_waits_for_the_first() -> Result<()> {
    use std::io::BufRead;
    let small = small()?;
    let mut first = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(small.root())
        .args(["verify", "--again"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()?;
    let stdout = first.stdout.take().ok_or("no output")?;
    let mut lines = std::io::BufReader::new(stdout).lines();
    let mut printed = String::new();
    for line in lines.by_ref() {
        let line = line?;
        printed.push_str(&line);
        printed.push('\n');
        if line.starts_with("verify: Verus proves with") {
            break;
        }
    }
    assert!(printed.contains("verify: Verus proves with"), "{printed}");
    let (code, second) = small.run(&["verify"], &[])?;
    for line in lines {
        printed.push_str(&line?);
        printed.push('\n');
    }
    assert!(first.wait()?.success(), "{printed}");
    assert_eq!(code, Some(0), "{second}");
    assert!(
        second.starts_with(
            "verify: waiting for another run of `trustbelt verify` or `trustbelt check` in this \
             workspace to end: it holds "
        ),
        "{second}"
    );
    assert!(
        second.contains("verify: the other run ended; this one goes on\n"),
        "{second}"
    );
    // The second read the records the first wrote.
    assert!(second.contains("so Verus did not run"), "{second}");
    Ok(())
}

/// A crate whose proof fails has no record, and is proved at every run until it passes; the
/// crate beside it keeps its own.
#[test]
fn a_crate_that_failed_has_no_record() -> Result<()> {
    let small = small()?;
    let (code, printed) = small.run(&["verify"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    let till = small.root().join("till/src/lib.rs");
    let text = std::fs::read_to_string(&till)?;
    std::fs::write(&till, proved_source("drawers", true, false))?;
    for _ in 0..2 {
        let (code, printed) = small.run(&["verify"], &[])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(printed.contains("verify: till: FAILED: "), "{printed}");
        assert!(!record_of(&small, "till").exists(), "{printed}");
        assert!(
            printed.contains("verify: desk: 1 verified, 0 errors (proved before"),
            "{printed}"
        );
    }
    std::fs::write(&till, text)?;
    let (code, printed) = small.run(&["verify"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(
        printed.contains("verify: till: to prove: no proof of it is recorded"),
        "{printed}"
    );
    assert!(record_of(&small, "till").is_file(), "{printed}");
    Ok(())
}

/// A run cut short while Verus runs records no proof: the crates it was proving are proved at the
/// next run.
#[cfg(unix)]
#[test]
fn a_run_cut_short_records_nothing() -> Result<()> {
    use std::io::BufRead;
    use std::os::unix::process::CommandExt;
    let small = small()?;
    let mut child = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(small.root())
        .args(["verify", "--again"])
        .process_group(0)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()?;
    let stdout = child.stdout.take().ok_or("no output")?;
    let mut printed = String::new();
    for line in std::io::BufReader::new(stdout).lines() {
        let line = line?;
        printed.push_str(&line);
        printed.push('\n');
        if line.starts_with("verify: Verus proves with") {
            // The tool, cargo and Verus: the group the tool leads.
            Command::new("kill")
                .args(["-TERM", "--", &format!("-{}", child.id())])
                .status()?;
            break;
        }
    }
    child.wait()?;
    assert!(printed.contains("verify: Verus proves with"), "{printed}");
    for name in ["desk", "till"] {
        assert!(!record_of(&small, name).exists(), "{name}: {printed}");
    }
    let (code, printed) = small.run(&["verify"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(
        printed.contains("verify: desk: to prove: no proof of it is recorded"),
        "{printed}"
    );
    Ok(())
}

/// A proof that fails fails its crate and the run, with and without `--explain`. Cargo stops at
/// the first crate that fails, so the other is proved or has no result, as the order of the build
/// falls; it is never counted as proved without a result.
#[test]
fn verify_judges_each_crate_by_what_verus_reported_for_it() -> Result<()> {
    let small = small()?;
    std::fs::write(
        small.root().join("till/src/lib.rs"),
        proved_source("drawers", true, false),
    )?;
    for explain in [false, true] {
        let args: &[&str] = if explain {
            &["verify", "--explain"]
        } else {
            &["verify"]
        };
        let (code, printed) = small.run(args, &[])?;
        assert_eq!(code, Some(1), "{printed}");
        assert!(
            printed.contains("verify: desk: 1 verified, 0 errors")
                || printed.contains("verify: desk: FAILED: no result"),
            "{printed}"
        );
        assert!(printed.contains("verify: till: FAILED: "), "{printed}");
        assert!(printed.contains(", 1 errors"), "{printed}");
        assert!(
            printed.contains("verify: FAILED: 1 of 2 crates proved without error")
                || printed.contains("verify: FAILED: 0 of 2 crates proved without error"),
            "{printed}"
        );
    }
    Ok(())
}

/// `-p` names the crates to prove; the others are neither proved nor judged.
#[test]
fn verify_proves_the_crates_named_and_no_other() -> Result<()> {
    let small = small()?;
    std::fs::write(
        small.root().join("till/src/lib.rs"),
        proved_source("drawers", true, false),
    )?;
    let (code, printed) = small.run(&["verify", "-p", "desk"], &[])?;
    assert_eq!(code, Some(0), "{printed}");
    assert!(printed.contains("verify: desk\n"), "{printed}");
    assert!(
        printed.contains("verify: desk: 1 verified, 0 errors"),
        "{printed}"
    );
    assert!(!printed.contains("verify: till"), "{printed}");
    assert!(
        printed.contains("verify: 1 of 1 crates proved without error"),
        "{printed}"
    );
    Ok(())
}

/// The review's attack: a shell script in place of `cargo-verus` that prints what a proof that
/// passed would print. `verify` compares every file of Verus with what `setup` recorded before it
/// runs any, and refuses, naming the file. The install is copied, with its record, into a home of
/// the tool's own.
#[cfg(unix)]
#[test]
fn verify_refuses_a_verus_that_is_not_what_setup_installed() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let small = small()?;
    let manifest = std::fs::read_to_string(repository().join("Cargo.toml"))?;
    let release = manifest
        .lines()
        .find_map(|line| line.strip_prefix("release = \""))
        .and_then(|rest| rest.strip_suffix('"'))
        .ok_or("the repository pins no release")?;
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "arm64-macos",
        ("macos", "x86_64") => "x86-macos",
        ("linux", "x86_64") => "x86-linux",
        ("linux", "aarch64") => "arm64-linux",
        (os, arch) => return Err(format!("no pin for {os}-{arch}").into()),
    };
    let home = std::env::var_os("TRUSTBELT_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::home_dir().map(|home| home.join(".trustbelt")))
        .ok_or("no home")?;
    let installed = home.join("verus").join(release);
    let name = format!("verus-{platform}");
    let copy = tempfile::tempdir()?;
    let copied = copy.path().join("verus").join(release);
    std::fs::create_dir_all(copied.join(&name))?;
    for entry in std::fs::read_dir(installed.join(&name))? {
        let entry = entry?;
        std::fs::copy(entry.path(), copied.join(&name).join(entry.file_name()))?;
    }
    let record = format!("{name}.sha256");
    std::fs::copy(installed.join(&record), copied.join(&record))
        .map_err(|e| format!("no record of the install: run `trustbelt setup` ({e})"))?;
    let vars = [("TRUSTBELT_HOME", copy.path())];

    // The copy, untouched, is accepted.
    let (code, printed) = small.run(&["verify", "-p", "desk"], &vars)?;
    assert_eq!(code, Some(0), "{printed}");

    let fake = copied.join(&name).join("cargo-verus");
    std::fs::write(
        &fake,
        "#!/bin/sh\necho 'verification results:: 999 verified, 0 errors'\n\
         echo '{\"reason\":\"build-finished\",\"success\":true}'\n",
    )?;
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755))?;
    let (code, printed) = small.run(&["verify", "-p", "desk"], &vars)?;
    assert_eq!(code, Some(1), "{printed}");
    assert!(
        printed.contains(&format!("{} has sha256 ", fake.display())),
        "{printed}"
    );
    assert!(printed.contains("run `trustbelt setup` again"), "{printed}");
    assert!(!printed.contains("999"), "{printed}");
    assert!(!printed.contains("verify: desk"), "{printed}");
    Ok(())
}

/// A workspace of one domain crate, `desk-domain`, whose library is `lib`, with `extra` files, and
/// a copy of the frame as a member: everything a proved crate builds on is a proved crate of the
/// workspace or comes from crates.io (the rule `provenance`).
fn domain_workspace(lib: &str, extra: &[(&str, &str)]) -> Result<tempfile::TempDir> {
    let manifest = std::fs::read_to_string(repository().join("Cargo.toml"))?;
    let pins = manifest
        .find("[workspace.metadata.trustbelt.verus]")
        .map(|start| &manifest[start..])
        .ok_or("the repository pins no Verus")?;
    let lints = manifest
        .find("[workspace.lints.rust]")
        .and_then(|start| {
            let end = manifest.find("[workspace.metadata.trustbelt.verus]")?;
            manifest.get(start..end)
        })
        .ok_or("the repository has no lint table before its pins")?;
    let dir = tempfile::tempdir()?;
    let frame = repository().join("crates/trustbelt-domain/src");
    for entry in walk(&frame)? {
        let target = dir
            .path()
            .join("trustbelt-domain/src")
            .join(entry.strip_prefix(&frame)?);
        std::fs::create_dir_all(target.parent().ok_or("no parent")?)?;
        std::fs::copy(&entry, target)?;
    }
    let files = [
        (
            "Cargo.toml".to_string(),
            format!(
                "[workspace]\nresolver = \"3\"\nmembers = [\"desk\", \"trustbelt-domain\"]\n\n\
                 {lints}{pins}"
            ),
        ),
        (
            "trustbelt-domain/Cargo.toml".to_string(),
            format!(
                "[package]\nname = \"trustbelt-domain\"\nversion = \"0.0.1\"\n\
                 edition = \"2024\"\npublish = false\n\n[dependencies]\nvstd = \"{VSTD}\"\n\n\
                 [package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n"
            ),
        ),
        (
            "desk/Cargo.toml".to_string(),
            format!(
                "[package]\nname = \"desk-domain\"\nversion = \"0.0.1\"\nedition = \"2024\"\n\
                 publish = false\n\n[dependencies]\nvstd = \"{VSTD}\"\n\
                 trustbelt-domain = {{ path = \"../trustbelt-domain\" }}\n\n\
                 [package.metadata.verus]\nverify = true\n\n[lints]\nworkspace = true\n"
            ),
        ),
        ("desk/src/lib.rs".to_string(), lib.to_string()),
    ];
    let extra = extra
        .iter()
        .map(|(path, text)| (path.to_string(), text.to_string()));
    for (path, text) in files.into_iter().chain(extra) {
        let path = dir.path().join(path);
        std::fs::create_dir_all(path.parent().ok_or("no parent")?)?;
        std::fs::write(path, text)?;
    }
    std::fs::copy(
        repository().join("Cargo.lock"),
        dir.path().join("Cargo.lock"),
    )?;
    Ok(dir)
}

/// Every file under `dir`, at any depth.
fn walk(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            found.extend(walk(&path)?);
        } else {
            found.push(path);
        }
    }
    Ok(found)
}

/// The rules follow `mod` declarations by themselves; the Clippy gate also reads what the
/// compiler read for each library, and refuses a file it read that the rules did not check,
/// inside the crate's directory or outside it. Here a `#[path]` that a `macro_rules!` builds from
/// its argument, which the rules do not expand, brings each in. A domain crate can no longer hold
/// such a macro (the rule `blocks`), so it is written in the frame, which may.
#[test]
fn the_compiler_reads_no_file_the_rules_did_not_check() -> Result<()> {
    let frame = std::fs::read_to_string(repository().join("crates/trustbelt-domain/src/lib.rs"))?;
    let plain = "/// Plain Rust, which Verus does not prove.\npub fn reopens() -> u8 {\n    9\n}\n";
    // The attribute arrives as the macro's argument, so neither the macro nor its call holds
    // `#[path`; only the compiler's dep-info shows the file.
    let hidden = |path: &str| {
        format!(
            "{frame}\nuse vstd::prelude::*;\n\nverus! {{\n\nmacro_rules! elsewhere {{\n    \
             ($($attribute:tt)*) => {{\n        #[$($attribute)*]\n        pub mod elsewhere;\n    \
             }};\n}}\n\nelsewhere!(path = \"{path}\");\n\n}} // verus!\n"
        )
    };
    let cases = [
        (frame.clone(), None),
        (
            hidden("../plain.rs"),
            Some(("trustbelt-domain/plain.rs", "the rules did not check it")),
        ),
        (
            hidden("../../outside.rs"),
            Some(("outside.rs", "it lies outside the crate's directory")),
        ),
    ];
    for (framed, refused) in cases {
        let dir = domain_workspace(
            &proved_source("reopens", true, true),
            &[
                ("trustbelt-domain/src/lib.rs", &framed),
                ("trustbelt-domain/plain.rs", plain),
                ("outside.rs", plain),
            ],
        )?;
        let run = |args: &[&str]| -> Result<(Option<i32>, String)> {
            let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
                .current_dir(dir.path())
                .args(args)
                .output()?;
            let printed = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            println!("$ trustbelt {}\n{printed}", args.join(" "));
            Ok((output.status.code(), printed))
        };
        run(&["fmt"])?;
        let (code, printed) = run(&["check"])?;
        assert!(
            printed.contains("rules: desk-domain (domain): 0 findings"),
            "{printed}"
        );
        assert!(
            printed.contains("rules: trustbelt-domain (the frame): 0 findings"),
            "{printed}"
        );
        assert!(printed.contains("check: [3/6] clippy"), "{printed}");
        match refused {
            None => {
                assert!(
                    printed.contains(
                        "clippy: the files the compiler read against those the rules checked: \
                         0 findings"
                    ),
                    "{printed}"
                );
                assert!(printed.contains("check: [5/6] test"), "{printed}");
            }
            Some((file, why)) => {
                assert_eq!(code, Some(1), "{printed}");
                let finding = format!("unverified: {file}:1: the compiler read this file");
                assert!(printed.contains(&finding), "{printed}");
                assert!(printed.contains(why), "{printed}");
                assert!(
                    printed.contains(
                        "clippy: the files the compiler read against those the rules checked: \
                         1 findings"
                    ),
                    "{printed}"
                );
                assert!(printed.contains("check: FAILED at clippy"), "{printed}");
            }
        }
    }
    Ok(())
}
