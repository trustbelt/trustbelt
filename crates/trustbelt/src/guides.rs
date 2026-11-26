//! The guides an author's agent reads, carried by the tool: the skill `trustbelt-domain`, its
//! files beside it, and what changed from release to release. An author installs the tool from
//! crates.io and has no checkout of the TrustBelt repository, so everything the skill names comes
//! with the tool: `trustbelt skill` prints it or writes its directory, `trustbelt explain
//! proofs|failures|changes|store|application` prints one page of it, and `trustbelt explain
//! <block>` the forms. `store` and `application` are the guides for whoever writes a store or an
//! application around a domain.
//!
//! The files under `crates/trustbelt/skill/` are copies of `skills/trustbelt-domain/`, inside
//! the crate so that `cargo package` takes them; the test `the_skill_holds_its_sources_as_written`
//! of `tests/documents.rs` holds each copy, and what `trustbelt skill --write` writes, to the
//! repository's skill (`SKILL=overwrite` writes them again).

use anyhow::{Context, Result};
use std::path::Path;

/// The skill's own page.
pub const SKILL: &str = include_str!("../skill/SKILL.md");

/// The directory `trustbelt skill --write` writes when it is given none.
pub const DIRECTORY: &str = "skills/trustbelt-domain";

/// The pages `trustbelt explain` prints by name, each a file of the skill: none is the name of a
/// rule or of a block.
pub const PAGES: [&str; 5] = ["proofs", "failures", "changes", "store", "application"];

/// The page of the skill `trustbelt explain <name>` prints.
pub fn page(name: &str) -> Option<&'static str> {
    match name {
        "proofs" => Some(include_str!("../skill/proofs.md")),
        "failures" => Some(include_str!("../skill/failures.md")),
        "changes" => Some(include_str!("../skill/changes.md")),
        "store" => Some(include_str!("../skill/store.md")),
        "application" => Some(include_str!("../skill/application.md")),
        _ => None,
    }
}

/// What `trustbelt explain` prints of each block, one after another: the skill's `forms.md`.
pub fn forms() -> String {
    let mut out = String::from(
        "<!-- What `trustbelt explain <block>` prints of each block; never edited by hand: \
         `trustbelt skill --write` writes it again. -->\n\n",
    );
    for (at, block) in trustbelt_dsl::reference::BLOCKS.iter().enumerate() {
        if at > 0 {
            out.push('\n');
        }
        out.push_str(&trustbelt_dsl::reference::explained(block).unwrap_or_default());
    }
    out
}

/// Every file of the skill's directory, by name, as this release carries it.
pub fn files() -> Vec<(&'static str, String)> {
    let page = |name| page(name).unwrap_or_default().to_string();
    vec![
        ("SKILL.md", SKILL.to_string()),
        ("forms.md", forms()),
        ("shop.rs", include_str!("../skill/shop.rs").to_string()),
        ("proofs.md", page("proofs")),
        ("failures.md", page("failures")),
        ("changes.md", page("changes")),
        ("store.md", page("store")),
        ("application.md", page("application")),
    ]
}

/// Writes the skill's directory, each file replaced where it stands, and names each file written.
pub fn write(directory: &Path) -> Result<bool> {
    std::fs::create_dir_all(directory)
        .with_context(|| format!("cannot create the directory {}", directory.display()))?;
    for (name, text) in files() {
        let path = directory.join(name);
        std::fs::write(&path, text).with_context(|| format!("cannot write {}", path.display()))?;
        println!("skill: wrote {}", path.display());
    }
    println!(
        "skill: the skill `trustbelt-domain` of trustbelt {}, in {}: an agent that writes a domain \
         reads its SKILL.md first; write it again after installing another release",
        env!("CARGO_PKG_VERSION"),
        directory.display()
    );
    Ok(true)
}
