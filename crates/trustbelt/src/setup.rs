//! `trustbelt setup`: the pinned Verus in the cache shared by every checkout, and the pinned Rust.

use anyhow::{Context, Result, bail};
use sha2::{Digest, Sha256};
use std::path::Path;

use crate::record::{self, Record, hex};
use crate::run::{self, Tools};
use crate::workspace::{self, Pins, Root};

pub fn setup() -> Result<()> {
    // The root manifest as written: a workspace has no member yet before `new` writes its first,
    // and `cargo metadata` refuses such a workspace.
    let root = Root::here()?;
    let pins = &root.settings.verus;
    let platform = workspace::this_platform()?;
    let sha256 = pins.sha256(platform)?;
    let target = workspace::verus_dir(&pins.release, platform)?;
    let present = Tools::new(Some(target.clone()), &pins.toolchain)?;
    match installed(&present, &target, &root.dir, &pins.release, sha256) {
        Installed::Pinned => println!(
            "setup: Verus {} is already in {}",
            pins.release,
            target.display()
        ),
        found => {
            if let Installed::Other(why) = found {
                println!(
                    "setup: {} holds no working Verus {} ({why}); installing it again",
                    target.display(),
                    pins.release
                );
            }
            install(pins, platform, sha256, &target)?;
            println!(
                "setup: Verus {} installed in {}",
                pins.release,
                target.display()
            );
        }
    }
    let tools = Tools::new(Some(target), &pins.toolchain)?;
    println!("setup: Rust {}", pins.toolchain);
    let mut rustup = tools.command("rustup", &root.dir)?;
    rustup.args([
        "toolchain",
        "install",
        &pins.toolchain,
        "--no-self-update",
        "--profile",
        "minimal",
        "-c",
        "clippy",
        "-c",
        "rustfmt",
    ]);
    run::succeed(rustup, "rustup toolchain install")?;
    let release = verus_release(&tools, &root.dir)?;
    if release != pins.release {
        bail!(
            "verus --version reports {release}, but the workspace pins {}",
            pins.release
        );
    }
    println!("setup: verus --version reports {release}");
    Ok(())
}

/// What is in the directory of a release of Verus.
enum Installed {
    Nothing,
    Pinned,
    /// Something that does not answer with the pinned release, and what it answered.
    Other(String),
}

/// Whether `target` holds the release `setup` recorded from the archive whose sha256 is `pinned`,
/// file by file, and whose `verus --version` then reports `release`. Nothing in it runs before
/// its files are found to be the ones recorded.
fn installed(tools: &Tools, target: &Path, dir: &Path, release: &str, pinned: &str) -> Installed {
    if !target.exists() {
        return Installed::Nothing;
    }
    if !target.join("verus").is_file() {
        return Installed::Other("no `verus` in it".into());
    }
    if let Err(why) = record::check(target, pinned) {
        return Installed::Other(format!("{why:#}"));
    }
    match verus_release(tools, dir) {
        Ok(found) if found == release => Installed::Pinned,
        Ok(found) => Installed::Other(format!("verus --version reports {found}")),
        Err(error) => Installed::Other(format!("{error:#}")),
    }
}

/// The release `verus --version` reports.
pub fn verus_release(tools: &Tools, dir: &Path) -> Result<String> {
    let mut verus = tools.command("verus", dir)?;
    verus.arg("--version");
    let output = verus.output().context("cannot start verus")?;
    let text = String::from_utf8_lossy(&output.stdout);
    match text
        .lines()
        .find_map(|l| l.trim().strip_prefix("Version: "))
    {
        Some(release) if output.status.success() => Ok(release.trim().to_owned()),
        _ => bail!(
            "verus --version printed no version ({}): {}{}",
            output.status,
            text.trim(),
            String::from_utf8_lossy(&output.stderr).trim()
        ),
    }
}

/// Downloads, checks and unpacks the release in a scratch directory beside `target`, and moves
/// it into place only once it is whole.
fn install(pins: &Pins, platform: &str, sha256: &str, target: &Path) -> Result<()> {
    let parent = target
        .parent()
        .context("the directory of Verus has no parent")?;
    std::fs::create_dir_all(parent)
        .with_context(|| format!("cannot create {}", parent.display()))?;
    let scratch = tempfile::Builder::new()
        .prefix(".download-")
        .tempdir_in(parent)
        .with_context(|| format!("cannot create a scratch directory in {}", parent.display()))?;
    let asset = format!("verus-{}-{platform}.zip", pins.release);
    let url = format!(
        "https://github.com/verus-lang/verus/releases/download/release/{}/{asset}",
        pins.release
    );
    println!("setup: downloading {url}");
    let archive = scratch.path().join(&asset);
    let response = ureq::get(&url)
        .call()
        .with_context(|| format!("cannot download {url}"))?;
    let mut file = std::fs::File::create(&archive)?;
    std::io::copy(&mut response.into_body().into_reader(), &mut file)
        .with_context(|| format!("the download of {url} broke off"))?;
    drop(file);
    unpack(&archive, platform, sha256, scratch.path(), target)
}

/// Checks the archive against the pinned sha256, unpacks it in `scratch`, and moves the release
/// into `target` only once it is whole. Nothing is installed unless the digest matches the pin.
fn unpack(
    archive: &Path,
    platform: &str,
    sha256: &str,
    scratch: &Path,
    target: &Path,
) -> Result<()> {
    let asset = archive
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let bytes = std::fs::read(archive)?;
    let actual = hex(&Sha256::digest(&bytes));
    if actual != sha256 {
        bail!(
            "{asset} has sha256 {actual}, but the workspace pins {sha256}; nothing was installed"
        );
    }
    println!("setup: sha256 {actual} matches the pin");

    let unpacked = scratch.join("unpacked");
    zip::ZipArchive::new(std::fs::File::open(archive)?)
        .and_then(|mut zip| zip.extract(&unpacked))
        .with_context(|| format!("cannot unpack {asset}"))?;
    let whole = unpacked.join(format!("verus-{platform}"));
    for part in ["verus", "cargo-verus", "z3"] {
        if !whole.join(part).is_file() {
            bail!("{asset} holds no verus-{platform}/{part}; nothing was installed");
        }
    }
    // The record is taken from the release as it came out of the archive whose digest is the
    // pin, before anything of it is in place, and is moved in after it.
    let taken = scratch.join("record");
    std::fs::write(&taken, Record::take(&whole, sha256)?.text())
        .with_context(|| format!("cannot write {}", taken.display()))?;
    // What was there before is moved into the scratch directory, which is deleted with it; so is
    // its record, which no longer says anything true.
    let recorded = record::path_of(target);
    if recorded.exists() {
        std::fs::rename(&recorded, scratch.join("replaced.sha256")).with_context(|| {
            format!("cannot move the old {} out of the way", recorded.display())
        })?;
    }
    if target.exists() {
        std::fs::rename(target, scratch.join("replaced"))
            .with_context(|| format!("cannot move the old {} out of the way", target.display()))?;
    }
    std::fs::rename(&whole, target)
        .with_context(|| format!("cannot move Verus into {}", target.display()))?;
    std::fs::rename(&taken, &recorded)
        .with_context(|| format!("cannot write the record {}", recorded.display()))?;
    println!(
        "setup: the sha256 of each file of the release is recorded in {}",
        recorded.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of Verus whose `verus --version` prints `answer`.
    #[cfg(unix)]
    fn fake_verus(answer: &str) -> Result<(tempfile::TempDir, std::path::PathBuf)> {
        use std::os::unix::fs::PermissionsExt;
        let parent = tempfile::tempdir()?;
        let dir = parent.path().join("verus-arm64-macos");
        std::fs::create_dir(&dir)?;
        let verus = dir.join("verus");
        std::fs::write(&verus, format!("#!/bin/sh\necho '{answer}'\n"))?;
        std::fs::set_permissions(&verus, std::fs::Permissions::from_mode(0o755))?;
        std::fs::write(record::path_of(&dir), Record::take(&dir, "3086")?.text())?;
        Ok((parent, dir))
    }

    #[cfg(unix)]
    #[test]
    fn an_install_that_does_not_answer_with_the_pinned_release_is_not_reused() -> Result<()> {
        let pinned = "0.2026.11.02.8bf68ee";
        let check = |dir: &Path| -> Result<Installed> {
            let tools = Tools::new(Some(dir.to_path_buf()), "1.99.1")?;
            Ok(installed(&tools, dir, dir, pinned, "3086"))
        };
        let (_right, right) = fake_verus(&format!("Version: {pinned}"))?;
        assert!(matches!(check(&right)?, Installed::Pinned));
        let (_wrong, wrong) = fake_verus("Version: 0.2025.01.01.0000000")?;
        let Installed::Other(why) = check(&wrong)? else {
            anyhow::bail!("a wrong release is reused");
        };
        assert!(why.contains("0.2025.01.01.0000000"), "{why}");
        let (_silent, silent) = fake_verus("nothing to say")?;
        assert!(matches!(check(&silent)?, Installed::Other(_)));
        // An install whose files are not the ones recorded is not run, and not reused.
        let (_changed, changed) = fake_verus(&format!("Version: {pinned}"))?;
        std::fs::write(changed.join("cargo-verus"), "")?;
        let Installed::Other(why) = check(&changed)? else {
            anyhow::bail!("an install that is not what was recorded is reused");
        };
        assert!(why.contains("cargo-verus is not in the release"), "{why}");
        let empty = tempfile::tempdir()?;
        assert!(matches!(check(empty.path())?, Installed::Other(_)));
        assert!(matches!(
            check(&empty.path().join("missing"))?,
            Installed::Nothing
        ));
        Ok(())
    }

    /// A release archive of the given files, each under `verus-<platform>/`, in `dir`.
    fn archive(dir: &Path, platform: &str, files: &[(&str, &str)]) -> Result<std::path::PathBuf> {
        use std::io::Write;
        let path = dir.join(format!("verus-0.2026.11.02.8bf68ee-{platform}.zip"));
        let mut zip = zip::ZipWriter::new(std::fs::File::create(&path)?);
        let options = zip::write::SimpleFileOptions::default()
            .compression_method(zip::CompressionMethod::Stored);
        for (name, text) in files {
            zip.start_file(format!("verus-{platform}/{name}"), options)?;
            zip.write_all(text.as_bytes())?;
        }
        zip.finish()?;
        Ok(path)
    }

    /// An archive whose digest differs from the pin is not installed, whatever it holds; one whose
    /// digest is the pin is.
    #[test]
    fn an_archive_is_installed_only_when_its_sha256_is_the_pin() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let platform = "arm64-macos";
        let files = [("verus", "v"), ("cargo-verus", "c"), ("z3", "z")];
        let path = archive(dir.path(), platform, &files)?;
        let pin = hex(&Sha256::digest(std::fs::read(&path)?));
        let target = dir.path().join("verus-arm64-macos");
        let mut other = pin.clone().into_bytes();
        other[0] = if other[0] == b'0' { b'1' } else { b'0' };
        let other = String::from_utf8(other)?;
        for wrong in [other.as_str(), "", &pin[..63], &pin.to_uppercase()] {
            let scratch = tempfile::tempdir_in(dir.path())?;
            let refused = unpack(&path, platform, wrong, scratch.path(), &target)
                .err()
                .map(|e| e.to_string())
                .unwrap_or_default();
            assert!(
                refused.contains(&format!("has sha256 {pin}, but the workspace pins {wrong}")),
                "{wrong}: {refused}"
            );
            assert!(refused.ends_with("nothing was installed"), "{refused}");
            assert!(!target.exists(), "{wrong}: installed");
        }
        let scratch = tempfile::tempdir_in(dir.path())?;
        unpack(&path, platform, &pin, scratch.path(), &target)?;
        assert_eq!(std::fs::read_to_string(target.join("cargo-verus"))?, "c");
        Ok(())
    }

    #[test]
    fn the_digest_is_printed_as_release_pages_print_it() {
        assert_eq!(
            hex(&Sha256::digest(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }
}
