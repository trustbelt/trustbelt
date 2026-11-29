//! The imports `trustbelt fmt` writes in a domain crate: in each file, a `use` of every name that
//! another file of the crate declares, by hand or by a block, and that this file's blocks or its
//! code by hand use, `use trustbelt_macros::{..};` with the blocks the file calls, and `use
//! vstd::prelude::*;` where code by hand stands in `verus!`.
//!
//! What a file uses is read in what its blocks become, expanded by the frame's own
//! `trustbelt-dsl` as the rules read them, and in what is written by hand inside `verus!`; what a
//! file declares, in the items of the same. A bounded context written in parts is read gathered,
//! in the file of the block that declares it, where the compiler expands it: a name a part's text
//! uses is imported there, and a part's file imports nothing for its text.
//!
//! A name the plain build does not use stands only where it erases the code
//! (`erased::executable` does not give it), and is imported under `#[cfg(verus_only)]`; that is
//! the condition the rule `hidden` holds, read by the same function, so that the two agree
//! without building.
//!
//! The tool writes one `use` for each module of the crate and condition, its names in braces,
//! from `crate`, and rustfmt sorts them, as it sorts every `use` of the file. It leaves as written
//! every other import: of a crate outside, of another domain crate of the workspace, a rename, a
//! `*`, and a path of `crate` it cannot follow to one file that declares the name. Where a file
//! of the crate does not parse or a block does not expand, it cannot tell what is used, and
//! leaves the whole crate as written; the rules say what is wrong.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::Result;
use cargo_metadata::Package;
use verus_syn::spanned::Spanned;
use verus_syn::{File, Item};

use crate::blocks::Head;

/// One file of a domain crate: its path, the module it is (none for the root) and its text.
pub struct Source<'a> {
    pub path: &'a Path,
    pub module: &'a [String],
    pub text: &'a str,
}

/// What the tool writes in one file: the text with its imports, what differs from the imports
/// as written, one sentence for each difference, and the line where it writes them.
#[derive(Debug)]
pub struct Plan {
    pub text: String,
    pub differs: Vec<String>,
    pub line: usize,
}

/// One `use` the tool writes: the module of the crate, and whether it stands under
/// `#[cfg(verus_only)]`.
type Key = (Vec<String>, bool);

/// The glob of `vstd`'s prelude, which the tool writes where code by hand stands in `verus!`.
const PRELUDE: [&str; 2] = ["vstd", "prelude"];

/// The crate of the blocks, whose `use` the tool writes with the blocks a file calls.
const MACROS: &str = "trustbelt_macros";

/// A file read for its imports.
struct Read {
    file: File,
    /// The names its blocks and its code by hand declare at the top of its module.
    declared: BTreeSet<String>,
    /// The names its blocks' expansions and its code by hand use, and of those the ones that
    /// stand in what the plain build keeps.
    everywhere: BTreeSet<String>,
    executable: BTreeSet<String>,
    /// Whether code by hand stands in a `verus!` at the top of the file.
    by_hand: bool,
    /// The blocks the file calls at its top by their names alone, `aggregate! { .. }`.
    blocks: BTreeSet<String>,
}

/// The names the items declare, the inside of a `verus!` among them, and the names of a module
/// written inline among them that `pub use <module>::*;` gives back, as a block gives back what
/// it writes in a module of its own.
fn declared_in(items: &[Item], out: &mut BTreeSet<String>) {
    for item in items {
        if let Some(module) = given_back(item, items) {
            declared_in(module, out);
        }
        let name = match item {
            Item::Fn(function) => Some(function.sig.ident.to_string()),
            Item::Struct(item) => Some(item.ident.to_string()),
            Item::Enum(item) => Some(item.ident.to_string()),
            Item::Union(item) => Some(item.ident.to_string()),
            Item::Type(item) => Some(item.ident.to_string()),
            Item::Const(item) => Some(item.ident.to_string()),
            Item::Static(item) => Some(item.ident.to_string()),
            Item::Trait(item) => Some(item.ident.to_string()),
            Item::Mod(item) => Some(item.ident.to_string()),
            Item::BroadcastGroup(item) => Some(item.ident.to_string()),
            Item::Macro(item) if crate::rules::is_verus(&item.mac.path) => {
                if let Some(inside) = inside_verus(item) {
                    declared_in(&inside.items, out);
                }
                None
            }
            Item::Macro(item) => item.ident.as_ref().map(ToString::to_string),
            _ => None,
        };
        if let Some(name) = name {
            out.insert(name.strip_prefix("r#").map_or(name.clone(), str::to_string));
        }
    }
}

/// The items of the module written inline among `items` whose every name `item` gives back:
/// `pub use <module>::*;`.
fn given_back<'a>(item: &Item, items: &'a [Item]) -> Option<&'a [Item]> {
    let Item::Use(used) = item else { return None };
    if !matches!(used.vis, verus_syn::Visibility::Public(_)) || used.leading_colon.is_some() {
        return None;
    }
    let verus_syn::UseTree::Path(path) = &used.tree else {
        return None;
    };
    if !matches!(&*path.tree, verus_syn::UseTree::Glob(_)) {
        return None;
    }
    items.iter().find_map(|other| match other {
        Item::Mod(module) if module.ident == path.ident => {
            module.content.as_ref().map(|(_, inside)| inside.as_slice())
        }
        _ => None,
    })
}

fn inside_verus(item: &verus_syn::ItemMacro) -> Option<File> {
    verus_syn::parse2::<File>(verus_syn::rejoin_tokens(item.mac.tokens.clone())).ok()
}

impl Read {
    /// What a piece of the file, a block's expansion or code by hand, declares and uses.
    fn take(&mut self, piece: &File) {
        declared_in(&piece.items, &mut self.declared);
        let bare = |(name, _): (String, usize)| {
            name.strip_prefix("r#").map_or(name.clone(), str::to_string)
        };
        self.everywhere
            .extend(crate::erased::everywhere(piece).into_iter().map(bare));
        self.executable
            .extend(crate::erased::executable(piece).into_iter().map(bare));
    }
}

/// The name of a block a macro at the top of a file calls, when it is one.
fn block_name(item: &verus_syn::ItemMacro) -> Option<String> {
    let name = item.mac.path.segments.last()?.ident.to_string();
    crate::blocks::is_block_name(&name).then_some(name)
}

/// What a block becomes, parsed, with a refusal it writes beside it (`blocks::written`); `None`
/// when it does not expand or parse.
/// The macro a context joined writes of its name, which carries its text to the crates that tie
/// or join it, is left out: its tokens are text it hands on, not names this crate uses.
fn expanded(name: &str, tokens: proc_macro2::TokenStream) -> Option<File> {
    let expanded = crate::blocks::written(name, tokens).ok()?;
    let mut file = verus_syn::parse2::<File>(expanded).ok()?;
    file.items
        .retain(|item| !matches!(item, Item::Macro(call) if call.mac.path.is_ident("macro_rules")));
    Some(file)
}

/// Reads a file: `None` when it does not parse, or a block of it does not expand. `gathered` is
/// what a context written in parts and declared in this file becomes, gathered.
fn read(text: &str, gathered: Option<&File>) -> Option<Read> {
    let file = verus_syn::parse_file(text).ok()?;
    let mut read = Read {
        file: File {
            shebang: None,
            attrs: Vec::new(),
            items: Vec::new(),
        },
        declared: BTreeSet::new(),
        everywhere: BTreeSet::new(),
        executable: BTreeSet::new(),
        by_hand: false,
        blocks: BTreeSet::new(),
    };
    for item in &file.items {
        let Item::Macro(call) = item else {
            continue;
        };
        if crate::rules::is_verus(&call.mac.path) {
            read.by_hand = true;
            let inside = inside_verus(call)?;
            read.take(&inside);
            continue;
        }
        let Some(name) = block_name(call) else {
            continue;
        };
        if call.mac.path.segments.len() == 1 && call.mac.path.leading_colon.is_none() {
            read.blocks.insert(name.clone());
        }
        if name == "bounded_context" {
            match crate::blocks::head_of(&call.mac.tokens) {
                Head::Declaring { parts, .. } if !parts.is_empty() => {
                    read.take(gathered?);
                    continue;
                }
                // A part's text is read where its context is declared; it declares its macro.
                Head::Part { .. } => {
                    let part = expanded(&name, call.mac.tokens.clone())?;
                    declared_in(&part.items, &mut read.declared);
                    continue;
                }
                Head::Declaring { .. }
                | Head::Gathered
                | Head::Unread
                | Head::Tie { .. }
                | Head::Joins { .. } => {}
            }
        }
        let piece = expanded(&name, call.mac.tokens.clone())?;
        read.take(&piece);
    }
    read.file = file;
    Some(read)
}

/// One leaf of a `use` of the crate: the module it names, the name, and whether it can be
/// followed (no rename, no `*`).
struct Leaf {
    path: Vec<String>,
    name: Option<String>,
    renamed: bool,
}

fn leaves(tree: &verus_syn::UseTree) -> Vec<Leaf> {
    let mut found = Vec::new();
    crate::rules::imports_of(tree, &mut Vec::new(), false, &mut found);
    found
        .into_iter()
        .map(|import| Leaf {
            path: import.path,
            name: import.name,
            renamed: import.renamed,
        })
        .collect()
}

/// What the tool writes in each file of a crate, in the order given; `None` for the whole crate
/// when a file does not parse or a block does not expand, so that what it uses cannot be told.
pub fn plan(sources: &[Source]) -> Option<Vec<Plan>> {
    let texts: Vec<(&Path, &str)> = sources.iter().map(|s| (s.path, s.text)).collect();
    let mut gathered: BTreeMap<PathBuf, File> = BTreeMap::new();
    let gatherings = crate::parts::gatherings(&texts);
    // A part no context gathers is read nowhere, and what its text uses cannot be told; the rule
    // `parts` says what is missing.
    for found in crate::parts::found(&texts) {
        if matches!(found.head, Head::Part { .. })
            && !gatherings.iter().any(|gathering| {
                gathering
                    .pieces
                    .iter()
                    .any(|piece| piece.path == texts[found.file].0 && piece.first == found.first)
            })
        {
            return None;
        }
    }
    for gathering in gatherings {
        let declaring = gathering.declaring().path.clone();
        if gathered.contains_key(&declaring) {
            continue;
        }
        gathered.insert(declaring, expanded("bounded_context", gathering.tokens())?);
    }
    let reads = sources
        .iter()
        .map(|source| read(source.text, gathered.get(source.path)))
        .collect::<Option<Vec<Read>>>()?;
    // Each name with the files that declare it.
    let mut owners: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (index, read) in reads.iter().enumerate() {
        for name in &read.declared {
            owners.entry(name.as_str()).or_default().push(index);
        }
    }
    let owner = |name: &str| match owners.get(name).map(Vec::as_slice) {
        Some([one]) => Some(*one),
        _ => None,
    };
    // The file a path of the crate names, by its module.
    let module_file = |path: &[String]| match path {
        [first, rest @ ..] if first == "crate" => sources.iter().position(|s| s.module == rest),
        _ => None,
    };
    let mut plans = Vec::new();
    for (index, (source, read)) in sources.iter().zip(&reads).enumerate() {
        // The imports as written: those the tool writes, and the names the others bring.
        let mut managed: Vec<(Key, BTreeSet<String>, verus_syn::ItemUse)> = Vec::new();
        let mut provided: BTreeSet<String> = BTreeSet::new();
        let mut provided_modules: BTreeSet<usize> = BTreeSet::new();
        let mut prelude = false;
        // A `use` of the names of more than one module, which the tool writes as several.
        let mut split = false;
        // The `use` of the blocks as written, and the blocks it imports.
        let mut macro_uses: Vec<verus_syn::ItemUse> = Vec::new();
        let mut macros_written: BTreeSet<String> = BTreeSet::new();
        for item in &read.file.items {
            let Item::Use(used) = item else {
                continue;
            };
            let ghost = used
                .attrs
                .iter()
                .any(|attr| crate::rules::is_cfg_of(attr, "verus_only"));
            let only_cfg = used
                .attrs
                .iter()
                .all(|attr| crate::rules::is_cfg_of(attr, "verus_only"));
            let leaves = leaves(&used.tree);
            let of_the_blocks = used.leading_colon.is_none()
                && used.attrs.is_empty()
                && !leaves.is_empty()
                && leaves.iter().all(|leaf| {
                    leaf.path == [MACROS]
                        && !leaf.renamed
                        && leaf
                            .name
                            .as_ref()
                            .is_some_and(|name| crate::blocks::is_block_name(name))
                });
            if of_the_blocks {
                macros_written.extend(leaves.iter().filter_map(|leaf| leaf.name.clone()));
                macro_uses.push(used.clone());
                continue;
            }
            if used.leading_colon.is_none()
                && leaves
                    .iter()
                    .any(|leaf| leaf.path == PRELUDE && leaf.name.is_none())
            {
                prelude = true;
            }
            let followed: Option<Vec<(Vec<String>, String)>> = leaves
                .iter()
                .map(|leaf| {
                    let name = leaf.name.as_ref().filter(|_| !leaf.renamed)?;
                    let at = module_file(&leaf.path)?;
                    (owner(name) == Some(at) && at != index)
                        .then(|| (leaf.path[1..].to_vec(), name.clone()))
                })
                .collect();
            match followed {
                Some(names) if only_cfg && used.leading_colon.is_none() && !names.is_empty() => {
                    let mut by_module: BTreeMap<Vec<String>, BTreeSet<String>> = BTreeMap::new();
                    for (module, name) in names {
                        by_module.entry(module).or_default().insert(name);
                    }
                    if by_module.len() > 1 {
                        split = true;
                    }
                    for (module, names) in by_module {
                        managed.push(((module, ghost), names, used.clone()));
                    }
                }
                _ => {
                    for leaf in &leaves {
                        match &leaf.name {
                            Some(name) => {
                                provided.insert(name.clone());
                            }
                            None => {
                                if let Some(at) = module_file(&leaf.path) {
                                    provided_modules.insert(at);
                                }
                            }
                        }
                    }
                }
            }
        }
        // The imports the tool writes.
        let mut wanted: BTreeMap<Key, BTreeSet<String>> = BTreeMap::new();
        for name in &read.everywhere {
            if read.declared.contains(name) || provided.contains(name) {
                continue;
            }
            let Some(at) = owner(name) else {
                continue;
            };
            if at == index || provided_modules.contains(&at) {
                continue;
            }
            let ghost = !read.executable.contains(name);
            wanted
                .entry((sources[at].module.to_vec(), ghost))
                .or_default()
                .insert(name.clone());
        }
        let mut differs = differences(&managed, &wanted, split, read.by_hand && !prelude);
        if macros_written != read.blocks || macro_uses.len() > 1 {
            differs.push(blocks_differ(&macros_written, &read.blocks));
        }
        let text = if differs.is_empty() {
            source.text.to_string()
        } else {
            rewritten(
                source.text,
                &read.file,
                &managed,
                &wanted,
                (&macro_uses, &read.blocks),
                read.by_hand && !prelude,
            )
        };
        let line = managed
            .iter()
            .map(|(_, _, item)| item.span().start().line)
            .chain(read.file.items.iter().filter_map(|item| match item {
                Item::Use(used) => Some(used.span().start().line),
                _ => None,
            }))
            .chain(read.file.items.first().map(|item| item.span().start().line))
            .next()
            .unwrap_or(1);
        plans.push(Plan {
            text,
            differs,
            line,
        });
    }
    Some(plans)
}

/// A `use` the tool writes, as a line of the file.
fn line_of((module, ghost): &Key, names: &BTreeSet<String>) -> String {
    let path = std::iter::once("crate".to_string())
        .chain(module.iter().cloned())
        .collect::<Vec<_>>()
        .join("::");
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let tree = match names.as_slice() {
        [one] => format!("{path}::{one}"),
        many => format!("{path}::{{{}}}", many.join(", ")),
    };
    let condition = if *ghost { "#[cfg(verus_only)]\n" } else { "" };
    format!("{condition}use {tree};\n")
}

/// The `use` of the blocks a file calls, as a line of the file: `use trustbelt_macros::{aggregate,
/// command};`, nothing where it calls none.
fn blocks_line(blocks: &BTreeSet<String>) -> String {
    let names: Vec<&str> = blocks.iter().map(String::as_str).collect();
    match names.as_slice() {
        [] => String::new(),
        [one] => format!("use {MACROS}::{one};\n"),
        many => format!("use {MACROS}::{{{}}};\n", many.join(", ")),
    }
}

/// What differs between the blocks a file imports and those it calls, in a sentence.
fn blocks_differ(written: &BTreeSet<String>, called: &BTreeSet<String>) -> String {
    let listed = |names: &mut dyn Iterator<Item = &String>| {
        names
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let missing = listed(&mut called.difference(written));
    let unused = listed(&mut written.difference(called));
    let line = blocks_line(called);
    let wanted = if line.is_empty() {
        "no `use` of them".to_string()
    } else {
        format!("`{}`", line.trim_end())
    };
    match (missing.is_empty(), unused.is_empty()) {
        (false, true) => format!(
            "the blocks {missing} are called here and not imported; the tool writes {wanted}"
        ),
        (true, false) => format!(
            "the blocks {unused} are imported and not called here; the tool writes {wanted}"
        ),
        (false, false) => format!(
            "the blocks {missing} are called here and not imported, and {unused} imported and not \
             called; the tool writes {wanted}"
        ),
        (true, true) => {
            format!("the blocks are imported in more than one `use`; the tool writes {wanted}")
        }
    }
}

/// A name as an import writes it: `crate::loan::aggregate::Loan`.
fn shown(module: &[String], name: &str) -> String {
    std::iter::once("crate")
        .chain(module.iter().map(String::as_str))
        .chain(std::iter::once(name))
        .collect::<Vec<_>>()
        .join("::")
}

/// What differs between the imports as written that the tool writes and those it would write,
/// one sentence each; none when they are the same, one `use` for each module and condition.
fn differences(
    managed: &[(Key, BTreeSet<String>, verus_syn::ItemUse)],
    wanted: &BTreeMap<Key, BTreeSet<String>>,
    split: bool,
    prelude_missing: bool,
) -> Vec<String> {
    let mut out = Vec::new();
    let flat = |entries: &mut dyn Iterator<Item = (&Key, &BTreeSet<String>)>| {
        let mut all: BTreeSet<(Vec<String>, String, bool)> = BTreeSet::new();
        for ((module, ghost), names) in entries {
            for name in names {
                all.insert((module.clone(), name.clone(), *ghost));
            }
        }
        all
    };
    let written = flat(&mut managed.iter().map(|(key, names, _)| (key, names)));
    let would = flat(&mut wanted.iter());
    for (module, name, ghost) in &would {
        if written.contains(&(module.clone(), name.clone(), !ghost)) {
            let (should, is) = if *ghost {
                ("only under `#[cfg(verus_only)]`", "without it")
            } else {
                ("without `#[cfg(verus_only)]`", "under it")
            };
            let reason = if *ghost {
                "the plain build does not use it"
            } else {
                "the plain build uses it"
            };
            out.push(format!(
                "`{}` is imported {is}, and is imported {should}, since {reason}",
                shown(module, name)
            ));
        } else if !written.contains(&(module.clone(), name.clone(), *ghost)) {
            out.push(format!(
                "`{}` is used here and not imported",
                shown(module, name)
            ));
        }
    }
    for (module, name, ghost) in &written {
        let either = would.contains(&(module.clone(), name.clone(), *ghost))
            || would.contains(&(module.clone(), name.clone(), !ghost));
        if !either {
            out.push(format!(
                "`{}` is imported and not used here",
                shown(module, name)
            ));
        }
    }
    if out.is_empty() {
        let mut keys: Vec<&Key> = managed.iter().map(|(key, _, _)| key).collect();
        let before = keys.len();
        keys.sort();
        keys.dedup();
        if keys.len() != before || split {
            out.push(
                "the names of one module are imported in more than one `use`; the tool writes \
                 one `use` for each module and condition"
                    .into(),
            );
        }
    }
    if prelude_missing {
        out.push(
            "code by hand stands in `verus!` and `use vstd::prelude::*;` is not written".into(),
        );
    }
    out
}

/// The text with the imports the tool writes in place of those it wrote: at the place of the
/// first, or before the first `use`, or before the first item.
fn rewritten(
    text: &str,
    file: &File,
    managed: &[(Key, BTreeSet<String>, verus_syn::ItemUse)],
    wanted: &BTreeMap<Key, BTreeSet<String>>,
    (macro_uses, blocks): (&[verus_syn::ItemUse], &BTreeSet<String>),
    prelude_missing: bool,
) -> String {
    let starts = crate::format::line_starts(text);
    let range = |item: &verus_syn::ItemUse| -> Option<(usize, usize)> {
        let span = item.span();
        let start = crate::format::offset(text, &starts, span.start())?;
        let mut end = crate::format::offset(text, &starts, span.end())?;
        if text[end..].starts_with('\n') {
            end += 1;
        }
        Some((start, end))
    };
    let mut removed: Vec<(usize, usize)> = managed
        .iter()
        .map(|(_, _, item)| item)
        .chain(macro_uses)
        .filter_map(range)
        .collect();
    removed.sort();
    removed.dedup();
    let first_use = file.items.iter().find_map(|item| match item {
        Item::Use(used) => range(used).map(|(start, _)| start),
        _ => None,
    });
    let first_item = file
        .items
        .first()
        .and_then(|item| crate::format::offset(text, &starts, item.span().start()));
    let (at, apart) = match (removed.first(), first_use, first_item) {
        (Some((start, _)), _, _) => (*start, ""),
        (None, Some(start), _) => (start, ""),
        (None, None, Some(start)) => (start, "\n"),
        (None, None, None) => (text.len(), ""),
    };
    let mut lines = blocks_line(blocks);
    if prelude_missing {
        lines.push_str("use vstd::prelude::*;\n");
    }
    for (key, names) in wanted {
        lines.push_str(&line_of(key, names));
    }
    if !lines.is_empty() {
        lines.push_str(apart);
    }
    let mut out = String::new();
    let mut from = 0;
    if removed.is_empty() {
        out.push_str(&text[..at]);
        out.push_str(&lines);
        from = at;
    }
    for (index, (start, end)) in removed.iter().copied().enumerate() {
        if start < from {
            continue;
        }
        out.push_str(&text[from..start]);
        if index == 0 {
            out.push_str(&lines);
        }
        from = end;
    }
    out.push_str(&text[from..]);
    out
}

/// Writes the imports of a domain crate, or with `check` names each file whose imports are not
/// what the tool writes. Says whether they were.
pub fn imports(package: &Package, root: &Path, check: bool) -> Result<bool> {
    let files = crate::modules::files(package)?;
    let mut texts = Vec::new();
    for path in &files.files {
        let module = files
            .modules
            .iter()
            .find(|(file, _)| file == path)
            .map(|(_, module)| module.clone())
            .unwrap_or_default();
        texts.push((path.clone(), module, std::fs::read_to_string(path)?));
    }
    let sources: Vec<Source> = texts
        .iter()
        .map(|(path, module, text)| Source { path, module, text })
        .collect();
    // A crate the tool cannot read is left as written: the rules say what is wrong in it.
    let Some(plans) = plan(&sources) else {
        return Ok(true);
    };
    let mut written = true;
    for (source, plan) in sources.iter().zip(plans) {
        if plan.differs.is_empty() {
            continue;
        }
        let shown = source.path.strip_prefix(root).unwrap_or(source.path);
        if check {
            println!(
                "fmt: {}:{}: the imports of the names this crate declares and of the blocks the \
                 file calls are not what the tool writes: {}; run `trustbelt fmt`, which writes \
                 them",
                shown.display(),
                plan.line,
                plan.differs.join("; ")
            );
            written = false;
        } else {
            std::fs::write(source.path, &plan.text)?;
            println!("fmt: {}: imports written", shown.display());
        }
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The files of the lender, each with its module, as `modules::files` reaches them: its
    /// layout is a file for each module, and `mod.rs` for a module with files of its own.
    fn lender() -> Vec<(PathBuf, Vec<String>, String)> {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../example/lender/domain/src");
        let mut out = Vec::new();
        let mut walk = vec![source.clone()];
        while let Some(dir) = walk.pop() {
            for entry in std::fs::read_dir(&dir).expect("the lender's sources") {
                let path = entry.expect("an entry").path();
                if path.is_dir() {
                    walk.push(path);
                    continue;
                }
                let relative = path.strip_prefix(&source).expect("under the sources");
                let mut module: Vec<String> = relative
                    .with_extension("")
                    .iter()
                    .map(|part| part.to_string_lossy().into_owned())
                    .collect();
                if module
                    .last()
                    .is_some_and(|last| last == "lib" || last == "mod")
                {
                    module.pop();
                }
                let text = std::fs::read_to_string(&path).expect("a source");
                out.push((relative.to_path_buf(), module, text));
            }
        }
        out.sort();
        out
    }

    /// The plan of each file, by its path, with one file's text changed.
    fn planned(changed: &str, edit: impl Fn(&str) -> String) -> BTreeMap<PathBuf, Plan> {
        written(changed, |text| {
            let edited = edit(text);
            assert_ne!(edited, text, "the edit applies to {changed}");
            edited
        })
    }

    /// The plan of each file, by its path, with one file's text replaced.
    fn written(changed: &str, edit: impl Fn(&str) -> String) -> BTreeMap<PathBuf, Plan> {
        let mut files = lender();
        for (path, _, text) in &mut files {
            if path == Path::new(changed) {
                *text = edit(text);
            }
        }
        let sources: Vec<Source> = files
            .iter()
            .map(|(path, module, text)| Source { path, module, text })
            .collect();
        let plans = plan(&sources).expect("the lender is read");
        files
            .iter()
            .map(|(path, _, _)| path.clone())
            .zip(plans)
            .collect()
    }

    /// The plan of one file again, its text the one the tool wrote.
    fn again(changed: &str, written: &str) -> Plan {
        let text = written.to_string();
        self::written(changed, |_| text.clone())
            .remove(Path::new(changed))
            .expect("the file")
    }

    /// The lender's imports are what the tool writes, in every file.
    #[test]
    fn the_lender_imports_what_the_tool_writes() {
        for (path, plan) in planned("lib.rs", |text| format!("{text}\n")) {
            assert_eq!(plan.differs, Vec::<String>::new(), "{}", path.display());
        }
    }

    /// A name another file declares, used and not imported, is imported by the tool: the
    /// context's part reads the loan, so the file that declares the context imports it.
    #[test]
    fn a_missing_import_is_written() {
        let removed = "use crate::loan::aggregate::{Loan, LoanEvent};\n";
        let plans = planned("context.rs", |text| text.replacen(removed, "", 1));
        let plan = &plans[Path::new("context.rs")];
        assert_eq!(
            plan.differs,
            vec![
                "`crate::loan::aggregate::Loan` is used here and not imported".to_string(),
                "`crate::loan::aggregate::LoanEvent` is used here and not imported".to_string(),
            ]
        );
        assert!(plan.text.contains(removed), "{}", plan.text);
        assert_eq!(
            again("context.rs", &plan.text).differs,
            Vec::<String>::new()
        );
    }

    /// A name only what the plain build erases uses is imported under `#[cfg(verus_only)]`, and
    /// one it keeps without it.
    #[test]
    fn an_import_for_a_proof_stands_under_verus_only() {
        let ghost = "#[cfg(verus_only)]\nuse crate::loan::aggregate::OutstandingLoan;\n";
        let plans = planned("context.rs", |text| {
            text.replacen(ghost, "use crate::loan::aggregate::OutstandingLoan;\n", 1)
        });
        let plan = &plans[Path::new("context.rs")];
        assert_eq!(
            plan.differs,
            vec![
                "`crate::loan::aggregate::OutstandingLoan` is imported without it, and is \
                 imported only under `#[cfg(verus_only)]`, since the plain build does not use it"
                    .to_string()
            ]
        );
        assert!(plan.text.contains(ghost), "{}", plan.text);
        let plain = "use crate::loan::repay::{Repay, RepayEvent};\n";
        let plans = planned("context.rs", |text| {
            text.replacen(plain, &format!("#[cfg(verus_only)]\n{plain}"), 1)
        });
        let plan = &plans[Path::new("context.rs")];
        assert_eq!(plan.differs.len(), 2, "{:?}", plan.differs);
        assert!(plan.differs[0].contains("is imported under it, and is imported without"));
        assert_eq!(
            again("context.rs", &plan.text).differs,
            Vec::<String>::new()
        );
    }

    /// The `use` of the blocks names those the file calls, and no other: a block called and not
    /// imported is written, one imported and not called goes, and several `use`s of them become
    /// one.
    #[test]
    fn the_blocks_a_file_calls_are_imported_in_one_use() {
        let path = "loan/open.rs";
        let written = "use trustbelt_macros::command;\n";
        let plans = planned(path, |text| text.replacen(written, "", 1));
        let plan = &plans[Path::new(path)];
        assert_eq!(
            plan.differs,
            vec![
                "the blocks `command` are called here and not imported; the tool writes `use \
                 trustbelt_macros::command;`"
                    .to_string()
            ]
        );
        assert!(plan.text.contains(written), "{}", plan.text);
        assert_eq!(again(path, &plan.text).differs, Vec::<String>::new());
        let plans = planned(path, |text| {
            text.replacen(
                written,
                "use trustbelt_macros::{aggregate, command};\nuse trustbelt_macros::scenario;\n",
                1,
            )
        });
        let plan = &plans[Path::new(path)];
        assert_eq!(
            plan.differs,
            vec![
                "the blocks `aggregate`, `scenario` are imported and not called here; the tool \
                 writes `use trustbelt_macros::command;`"
                    .to_string()
            ]
        );
        assert!(
            plan.text.contains(written) && plan.text.matches("use trustbelt_macros").count() == 1,
            "{}",
            plan.text
        );
        assert_eq!(again(path, &plan.text).differs, Vec::<String>::new());
    }

    /// An import of a name the file does not use is removed; an import the tool does not
    /// manage, of another crate or under another name, stays as written.
    #[test]
    fn an_import_not_used_goes_and_one_of_elsewhere_stays() {
        let path = "loan/open.rs";
        let elsewhere = "use core::cmp::Ordering as Order;\nuse shop_domain::OrderId;\n";
        let plans = planned(path, |text| {
            text.replacen(
                "use trustbelt_macros::command;\n",
                &format!(
                    "use crate::value_objects::Total;\n{elsewhere}use trustbelt_macros::command;\n"
                ),
                1,
            )
        });
        let plan = &plans[Path::new(path)];
        assert_eq!(
            plan.differs,
            vec!["`crate::value_objects::Total` is imported and not used here".to_string()]
        );
        assert!(!plan.text.contains("Total"), "{}", plan.text);
        assert!(plan.text.contains(elsewhere), "{}", plan.text);
        assert_eq!(again(path, &plan.text).differs, Vec::<String>::new());
    }

    /// Where code by hand stands in `verus!`, the tool writes `use vstd::prelude::*;`.
    #[test]
    fn code_by_hand_gets_the_prelude() {
        let path = "invariants.rs";
        let plans = planned(path, |text| text.replacen("use vstd::prelude::*;\n", "", 1));
        let plan = &plans[Path::new(path)];
        assert_eq!(
            plan.differs,
            vec![
                "code by hand stands in `verus!` and `use vstd::prelude::*;` is not written"
                    .to_string()
            ]
        );
        assert!(
            plan.text.contains("use vstd::prelude::*;\n"),
            "{}",
            plan.text
        );
        assert_eq!(again(path, &plan.text).differs, Vec::<String>::new());
    }

    /// The names of two modules in one `use`, as `use { crate::a::X, crate::b::Y };` writes
    /// them, are written as one `use` for each.
    #[test]
    fn one_use_for_each_module() {
        let path = "loan/open.rs";
        let plans = planned(path, |text| {
            text.replacen(
                "use crate::loan::aggregate::{Loan, LoanEvent, OutstandingLoan};\nuse crate::value_objects::{Paise, PersonId};\n",
                "use {\n    crate::loan::aggregate::{Loan, LoanEvent, OutstandingLoan},\n    crate::value_objects::{Paise, PersonId},\n};\n",
                1,
            )
        });
        let plan = &plans[Path::new(path)];
        assert_eq!(plan.differs.len(), 1, "{:?}", plan.differs);
        assert!(plan.differs[0].contains("one `use` for each module"));
        assert_eq!(again(path, &plan.text).differs, Vec::<String>::new());
    }

    /// A part no context gathers leaves the crate as written: what its text uses is read nowhere.
    #[test]
    fn a_part_no_context_gathers_leaves_the_crate_as_written() {
        let files = lender();
        let edited: Vec<(PathBuf, Vec<String>, String)> = files
            .into_iter()
            .map(|(path, module, text)| {
                let text = if path == Path::new("context.rs") {
                    text.replacen("        crate::person::people,\n", "", 1)
                } else {
                    text
                };
                (path, module, text)
            })
            .collect();
        let sources: Vec<Source> = edited
            .iter()
            .map(|(path, module, text)| Source { path, module, text })
            .collect();
        assert!(plan(&sources).is_none());
    }

    /// A crate one file of which does not parse is left as written.
    #[test]
    fn a_crate_that_does_not_parse_is_left_as_written() {
        let files = lender();
        let mut sources: Vec<Source> = files
            .iter()
            .map(|(path, module, text)| Source { path, module, text })
            .collect();
        sources[0].text = "fn (";
        assert!(plan(&sources).is_none());
    }
}
