//! Starting cargo, rustup and Verus in an environment the tool decides.
//!
//! Every process starts from a cleared environment. Only the variables in [`PASSED`] come
//! through, and the tool sets `PATH` and `RUSTUP_TOOLCHAIN` itself, so nothing in the caller's
//! environment (`RUSTFLAGS`, `RUSTC_WRAPPER`, `CARGO_BUILD_*`, `VERUS_Z3_PATH`, ...) can change
//! what is built or proved.

use anyhow::{Context, Result, bail};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

/// The variables passed through by name. Everything else is dropped.
pub const PASSED: [&str; 5] = ["HOME", "CARGO_HOME", "RUSTUP_HOME", "TMPDIR", "TERM"];

/// The system directories put on `PATH` after the tool's own, for the linker and the shell tools
/// cargo calls.
const SYSTEM: [&str; 4] = ["/usr/bin", "/bin", "/usr/sbin", "/sbin"];

/// The variables of `vars` that a process started by the tool receives.
pub fn passed_through(
    vars: impl IntoIterator<Item = (OsString, OsString)>,
) -> Vec<(OsString, OsString)> {
    vars.into_iter()
        .filter(|(name, _)| PASSED.iter().any(|passed| OsStr::new(passed) == name))
        .collect()
}

/// The home directory of the user, which holds the caches of cargo, rustup and the tool.
pub fn home() -> Result<PathBuf> {
    std::env::home_dir().context("cannot tell the home directory: set HOME")
}

/// Where rustup puts `cargo` and `rustup`: `$CARGO_HOME/bin`, by default `~/.cargo/bin`.
pub fn cargo_bin() -> Result<PathBuf> {
    let cargo_home = match std::env::var_os("CARGO_HOME") {
        Some(path) => PathBuf::from(path),
        None => home()?.join(".cargo"),
    };
    Ok(cargo_home.join("bin"))
}

/// The processes the tool starts, all with the same environment.
pub struct Tools {
    /// `$CARGO_HOME/bin`, where `cargo` and `rustup` are.
    bin: PathBuf,
    /// The directory of Verus, put first on `PATH`, when it is installed.
    verus: Option<PathBuf>,
    /// The pinned Rust toolchain, given to every process as `RUSTUP_TOOLCHAIN`.
    toolchain: String,
}

impl Tools {
    pub fn new(verus: Option<PathBuf>, toolchain: &str) -> Result<Tools> {
        let bin = cargo_bin()?;
        if !bin.join("cargo").is_file() {
            bail!(
                "cargo is not in {}; install rustup (https://rustup.rs) or set CARGO_HOME",
                bin.display()
            );
        }
        Ok(Tools {
            bin,
            verus,
            toolchain: toolchain.to_owned(),
        })
    }

    /// A command for `program` from `$CARGO_HOME/bin` or from the directory of Verus, with the
    /// tool's environment.
    pub fn command(&self, program: &str, dir: &Path) -> Result<Command> {
        let path = std::env::join_paths(
            self.verus
                .iter()
                .chain(std::iter::once(&self.bin))
                .map(PathBuf::as_path)
                .chain(SYSTEM.iter().map(Path::new)),
        )
        .context("a directory of PATH holds a separator")?;
        let mut command = Command::new(self.program(program)?);
        command
            .env_clear()
            .envs(passed_through(std::env::vars_os()))
            .env("PATH", path)
            .env("RUSTUP_TOOLCHAIN", &self.toolchain)
            .current_dir(dir);
        Ok(command)
    }

    /// Where `program` is: in the directory of Verus, else in `$CARGO_HOME/bin`.
    pub fn program(&self, program: &str) -> Result<PathBuf> {
        self.verus
            .iter()
            .chain(std::iter::once(&self.bin))
            .map(|dir| dir.join(program))
            .find(|candidate| candidate.is_file())
            .with_context(|| format!("`{program}` is in neither Verus nor $CARGO_HOME/bin"))
    }

    /// `cargo` with the given arguments, in `dir`.
    pub fn cargo(&self, dir: &Path, args: &[&str]) -> Result<Command> {
        let mut command = self.command("cargo", dir)?;
        command.args(args);
        Ok(command)
    }
}

/// Runs a command to its end, with the tool's output streams, and says whether it succeeded.
pub fn status(mut command: Command) -> Result<ExitStatus> {
    command
        .status()
        .with_context(|| format!("cannot start {:?}", command.get_program()))
}

/// Runs a command and fails unless it succeeds.
pub fn succeed(command: Command, what: &str) -> Result<()> {
    let status = status(command)?;
    if !status.success() {
        bail!("{what} failed ({status})");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pair(name: &str, value: &str) -> (OsString, OsString) {
        (OsString::from(name), OsString::from(value))
    }

    #[test]
    fn only_the_named_variables_come_through() {
        let given = vec![
            pair("HOME", "/home/a"),
            pair("RUSTFLAGS", "--cfg evil"),
            pair("CARGO_ENCODED_RUSTFLAGS", "--cfg\x1fevil"),
            pair("RUSTC_WRAPPER", "/tmp/wrapper"),
            pair("CARGO_BUILD_RUSTC", "/tmp/rustc"),
            pair("CARGO_TARGET_DIR", "/tmp/elsewhere"),
            pair("__VERUS_DRIVER_ARGS", "--no-verify"),
            pair("VERUS_Z3_PATH", "/tmp/z3"),
            pair("RUSTUP_TOOLCHAIN", "nightly"),
            pair("PATH", "/tmp/evil:/usr/bin"),
            pair("CARGO_HOME", "/home/a/.cargo"),
            pair("RUSTUP_HOME", "/home/a/.rustup"),
            pair("TMPDIR", "/tmp"),
            pair("TERM", "xterm"),
        ];
        let passed = passed_through(given);
        let names: Vec<_> = passed.iter().map(|(name, _)| name.clone()).collect();
        assert_eq!(
            names,
            ["HOME", "CARGO_HOME", "RUSTUP_HOME", "TMPDIR", "TERM"].map(OsString::from)
        );
    }

    #[test]
    fn a_command_gets_the_tools_path_and_toolchain_and_nothing_else() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let bin = dir.path().join("bin");
        std::fs::create_dir(&bin)?;
        std::fs::write(bin.join("cargo"), "")?;
        let tools = Tools {
            bin: bin.clone(),
            verus: Some(dir.path().join("verus")),
            toolchain: "1.99.1".into(),
        };
        let command = tools.cargo(dir.path(), &["build"])?;
        let envs: Vec<_> = command.get_envs().collect();
        let path = envs
            .iter()
            .find(|(name, _)| *name == "PATH")
            .and_then(|(_, value)| *value)
            .map(|value| std::env::split_paths(value).collect::<Vec<_>>());
        let expected: Vec<PathBuf> = [dir.path().join("verus"), bin]
            .into_iter()
            .chain(SYSTEM.iter().map(PathBuf::from))
            .collect();
        assert_eq!(path, Some(expected));
        assert!(envs.iter().any(
            |(name, value)| *name == "RUSTUP_TOOLCHAIN" && *value == Some(OsStr::new("1.99.1"))
        ));
        for (name, _) in envs {
            let allowed = PASSED.contains(&name.to_string_lossy().as_ref())
                || name == "PATH"
                || name == "RUSTUP_TOOLCHAIN";
            assert!(allowed, "{name:?}");
        }
        Ok(())
    }
}
