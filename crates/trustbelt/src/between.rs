//! What stands between cargo and the Verus driver while `verify` proves, so that the result Verus
//! prints for a crate is known to be that crate's.
//!
//! Verus prints the result of each crate it proves as a line of text, `verification results:: N
//! verified, M errors`, on the output of the process cargo runs for the crate, and cargo passes the
//! line on among its own messages as it is, without the crate: with several crates proved at once,
//! nothing in the line says whose it is. So `verify` runs cargo-verus with the tool itself as the
//! cargo it calls (`$CARGO`). Standing as cargo, the tool runs cargo with itself as the wrapper of
//! the compiler (`RUSTC_WRAPPER`), in place of the Verus driver cargo-verus named. Standing as that
//! wrapper, which cargo runs once for each crate it builds, in the crate's environment, the tool
//! runs the driver as cargo would have, with the same arguments and environment, passes on every
//! byte it writes, and writes each result line it prints after the place of the crate cargo gave
//! the process (`CARGO_MANIFEST_DIR`): `trustbelt: the result of the crate in <dir>: verification
//! results:: N verified, M errors`. A line is the result of a crate only in that form, and only of
//! the one crate whose manifest stands in that directory; any other result line is no crate's.
//!
//! What cargo-verus and cargo run is a copy of the tool, made before each run of Verus under
//! `target/trustbelt/between/`, from the very program running: the file the tool was started
//! from may be built again or installed over while it runs, as `check` builds the tool of this
//! repository at its gate `test`.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use anyhow::{Context, Result};

use crate::run::Tools;
use crate::verify::{self, Counts};

/// What the tool stands as, when it is not run by a person: `cargo` or `wrapper`.
const ROLE: &str = "__TRUSTBELT_STANDS_AS";
/// The cargo the tool runs when it stands as cargo.
const CARGO: &str = "__TRUSTBELT_CARGO";
/// The Verus driver the tool runs when it stands as the wrapper of the compiler.
const DRIVER: &str = "__TRUSTBELT_VERUS_DRIVER";

/// What a result line the tool wrote begins with, before the place of its crate.
pub const RESULT_OF: &str = "trustbelt: the result of the crate in ";
const RESULT: &str = ": verification results:: ";

/// `cargo-verus` with the given arguments, in `dir`, calling cargo through a copy of the tool in
/// `target` (`copy_of_this_tool`).
pub fn cargo_verus(tools: &Tools, dir: &Path, target: &Path, args: &[&str]) -> Result<Command> {
    let tool = copy_of_this_tool(&target.join("trustbelt").join("between"))?;
    let mut command = tools.command("cargo-verus", dir)?;
    command
        .args(args)
        .env("CARGO", &tool)
        .env(CARGO, tools.program("cargo")?)
        .env(ROLE, "cargo");
    Ok(command)
}

/// A copy of the program running, in `dir`: read where Linux keeps it while it runs
/// (`/proc/self/exe`), which stands when its file was replaced, else from its file. The caller
/// holds the workspace (`verify::hold`), so no other run writes the copy meanwhile.
fn copy_of_this_tool(dir: &Path) -> Result<PathBuf> {
    let running = Path::new("/proc/self/exe");
    let from = if running.is_file() {
        running.to_path_buf()
    } else {
        std::env::current_exe().context("cannot tell where this tool is")?
    };
    std::fs::create_dir_all(dir).with_context(|| format!("cannot make {}", dir.display()))?;
    let name = format!("trustbelt{}", std::env::consts::EXE_SUFFIX);
    let copy = dir.join(&name);
    let fresh = dir.join(format!("{name}.{}", std::process::id()));
    std::fs::copy(&from, &fresh)
        .with_context(|| format!("cannot copy this tool to {}", fresh.display()))?;
    std::fs::rename(&fresh, &copy).with_context(|| format!("cannot write {}", copy.display()))?;
    Ok(copy)
}

/// The result line `line` as the tool writes it for the crate in `dir`.
pub fn result_of(dir: &Path, counts: Counts) -> String {
    format!(
        "{RESULT_OF}{}{RESULT}{} verified, {} errors",
        dir.display(),
        counts.verified,
        counts.errors
    )
}

/// Reads a result line the tool wrote: the place of its crate, and what Verus reported.
pub fn read_result(line: &str) -> Option<(PathBuf, Counts)> {
    let rest = line.strip_prefix(RESULT_OF)?;
    let (dir, result) = rest.rsplit_once(RESULT)?;
    let counts = verify::result_line(&format!("verification results:: {result}"))?;
    Some((PathBuf::from(dir), counts))
}

/// When the tool stands between cargo and Verus, what it does there, to its end; `None` when a
/// person runs it.
pub fn standing() -> Option<ExitCode> {
    let role = std::env::var_os(ROLE)?;
    let outcome = if role == "cargo" {
        as_cargo()
    } else if role == "wrapper" {
        as_wrapper()
    } else {
        return None;
    };
    Some(match outcome {
        Ok(code) => code,
        Err(error) => {
            eprintln!("trustbelt: {error:#}");
            ExitCode::FAILURE
        }
    })
}

/// Cargo, as cargo-verus calls it: with the tool as the wrapper of the compiler, where
/// cargo-verus named the Verus driver.
fn as_cargo() -> Result<ExitCode> {
    let cargo = std::env::var_os(CARGO).context("no cargo was named to stand for")?;
    let mut command = Command::new(cargo);
    command.args(std::env::args_os().skip(1));
    match std::env::var_os("RUSTC_WRAPPER") {
        Some(driver) if !driver.is_empty() => {
            let tool = std::env::current_exe().context("cannot tell where this tool is")?;
            command
                .env(DRIVER, driver)
                .env("RUSTC_WRAPPER", tool)
                .env(ROLE, "wrapper");
        }
        _ => {
            command.env_remove(ROLE);
        }
    }
    finish(command)
}

/// The Verus driver, as cargo would have run it for one crate, with each result line it prints
/// written after the place of the crate.
fn as_wrapper() -> Result<ExitCode> {
    let driver = std::env::var_os(DRIVER).context("no Verus driver was named to stand for")?;
    let place = std::env::var_os("CARGO_MANIFEST_DIR").map(PathBuf::from);
    let mut command = Command::new(&driver);
    command
        .args(std::env::args_os().skip(1))
        .env("RUSTC_WRAPPER", &driver)
        .env_remove(ROLE)
        .env_remove(DRIVER)
        .env_remove(CARGO)
        .stdout(Stdio::piped());
    let mut child = command
        .spawn()
        .with_context(|| format!("cannot start {}", Path::new(&driver).display()))?;
    if let Some(output) = child.stdout.take() {
        pass_on(
            BufReader::new(output),
            &mut std::io::stdout().lock(),
            place.as_deref(),
        )?;
    }
    let status = child.wait()?;
    Ok(code_of(status))
}

/// Writes what the driver printed, each byte as it was, but a result line, which is written
/// after the place of its crate.
fn pass_on(mut from: impl BufRead, to: &mut impl Write, place: Option<&Path>) -> Result<()> {
    let mut line = Vec::new();
    loop {
        line.clear();
        if from.read_until(b'\n', &mut line)? == 0 {
            return Ok(());
        }
        let counts = std::str::from_utf8(&line)
            .ok()
            .and_then(verify::result_line);
        match (counts, place) {
            (Some(counts), Some(place)) => writeln!(to, "{}", result_of(place, counts))?,
            _ => to.write_all(&line)?,
        }
        to.flush()?;
    }
}

/// Runs a command to its end in place of the tool, and ends as it ended.
fn finish(mut command: Command) -> Result<ExitCode> {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        let error = command.exec();
        Err(error).with_context(|| format!("cannot start {:?}", command.get_program()))
    }
    #[cfg(not(unix))]
    {
        let status = command
            .status()
            .with_context(|| format!("cannot start {:?}", command.get_program()))?;
        Ok(code_of(status))
    }
}

/// The code to end with as a process that ended with `status` did: its own, or, cut short by a
/// signal, 128 and the signal, as a shell says it.
fn code_of(status: std::process::ExitStatus) -> ExitCode {
    if let Some(code) = status.code() {
        return ExitCode::from(u8::try_from(code).unwrap_or(1));
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return ExitCode::from(u8::try_from(128 + signal).unwrap_or(1));
        }
    }
    ExitCode::FAILURE
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A result line is written after the place of its crate, read back so, and every other byte
    /// is passed on as it was; a place that holds `: ` is read whole.
    #[test]
    fn a_result_is_written_after_its_crate_and_nothing_else_changes() -> Result<()> {
        let place = Path::new("/w/a: b/desk");
        let counts = Counts {
            verified: 54,
            errors: 1,
        };
        let line = result_of(place, counts);
        assert_eq!(
            line,
            "trustbelt: the result of the crate in /w/a: b/desk: verification results:: 54 \
             verified, 1 errors"
        );
        assert_eq!(read_result(&line), Some((place.to_path_buf(), counts)));
        assert_eq!(
            read_result("verification results:: 54 verified, 0 errors"),
            None
        );
        Ok(())
    }

    /// Every byte the driver prints is passed on as it was, a last line without its end
    /// included, but a result line, written after the place of its crate; with no place, as it
    /// was.
    #[test]
    fn what_the_driver_prints_is_passed_on() -> Result<()> {
        let printed: &[u8] =
            b"note: a\r\nverification results:: 3 verified, 0 errors\n\xff\x00\nlast";
        let mut to = Vec::new();
        pass_on(printed, &mut to, Some(Path::new("/w/desk")))?;
        assert_eq!(
            to,
            b"note: a\r\ntrustbelt: the result of the crate in /w/desk: verification results:: \
              3 verified, 0 errors\n\xff\x00\nlast"
        );
        let mut to = Vec::new();
        pass_on(printed, &mut to, None)?;
        assert_eq!(to, printed);
        Ok(())
    }
}
