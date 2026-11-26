//! Transcripts of the command line, kept in `tests/cmd/`. Regenerate them with
//! `TRYCMD=overwrite cargo test -p trustbelt --test cli` and read the difference.

#[test]
fn transcripts() {
    trycmd::TestCases::new().case("tests/cmd/*.trycmd");
}

/// `trustbelt skill --write` writes the skill's six files into the directory it is given, names
/// each, replaces a file of the skill already there and touches no other; `explain` prints each
/// page it writes as written.
#[test]
fn the_skill_is_written_where_it_is_asked() -> Result<(), Box<dyn std::error::Error>> {
    let root = tempfile::tempdir()?;
    let directory = root.path().join(".claude/skills/trustbelt-domain");
    std::fs::create_dir_all(&directory)?;
    std::fs::write(directory.join("SKILL.md"), "an older release")?;
    std::fs::write(directory.join("notes.md"), "the author's own")?;
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .args(["skill", "--write"])
        .arg(&directory)
        .output()?;
    assert!(output.status.success());
    let said = String::from_utf8(output.stdout)?;
    for file in [
        "SKILL.md",
        "forms.md",
        "shop.rs",
        "proofs.md",
        "failures.md",
        "changes.md",
    ] {
        let path = directory.join(file);
        assert!(
            said.contains(&format!("skill: wrote {}", path.display())),
            "{said}"
        );
        let written = std::fs::read_to_string(&path)?;
        if let Some(page) = file
            .strip_suffix(".md")
            .filter(|page| ["proofs", "failures", "changes"].contains(page))
        {
            let explained = std::process::Command::new(env!("CARGO_BIN_EXE_trustbelt"))
                .args(["explain", page])
                .output()?;
            assert_eq!(String::from_utf8(explained.stdout)?, written);
        }
    }
    assert!(std::fs::read_to_string(directory.join("SKILL.md"))?.starts_with("---\nname: "));
    assert_eq!(
        std::fs::read_to_string(directory.join("notes.md"))?,
        "the author's own"
    );
    Ok(())
}
