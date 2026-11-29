//! The rule `tied`, read over the heads of the blocks of every domain crate of a workspace
//! together: how the contexts of a domain of several are tied and joined. Each row of a `joins`
//! names the tie of its context, no tie of a context joined is left out, a context whose fact a
//! tie states is tied, each context a tie ties to stands after its own, every context joined
//! writes `open`, a context stands in one `joins` at most, and every entry a context opens is
//! issued by a tie.

use std::path::{Path, PathBuf};

use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::rules::Finding;

/// What the rule reads of one block: the crate and the file it stands in, its line, and what its
/// head says.
struct Read {
    krate: String,
    path: PathBuf,
    line: usize,
    what: What,
    /// The names the file imports from other crates, each with the crate: where a `joins` takes
    /// each tie it names from.
    imports: Vec<(String, String)>,
}

/// A `bounded_context!` of a domain crate, as the rule reads it: the crate, the file, its line,
/// its tokens, and what the file imports from other crates.
pub struct Block {
    pub krate: String,
    pub path: PathBuf,
    pub line: usize,
    pub tokens: TokenStream,
    pub imports: Vec<(String, String)>,
    /// Whether it is a `scenario!`, which the rule reads only for where it stands.
    pub scenario: bool,
}

/// The names a file imports from another crate, each with that crate: `use bookings_tie::BookingsTie;`
/// gives `("bookings_tie", "BookingsTie")`.
pub fn imports(text: &str) -> Vec<(String, String)> {
    let Ok(file) = verus_syn::parse_file(text) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in &file.items {
        let verus_syn::Item::Use(used) = item else {
            continue;
        };
        let mut found = Vec::new();
        crate::rules::imports_of(&used.tree, &mut Vec::new(), false, &mut found);
        for import in found {
            if let (Some(first), Some(name)) = (import.path.first(), import.name)
                && first != "crate"
                && first != "self"
                && first != "super"
            {
                out.push((first.clone(), name));
            }
        }
    }
    out
}

/// The blocks of a file of a crate, as the rule reads them.
pub fn blocks_in(krate: &str, path: &Path, text: &str) -> Vec<Block> {
    let imported = imports(text);
    let mut out: Vec<Block> = blocks_of(path, text)
        .into_iter()
        .map(|(path, line, tokens)| Block {
            krate: krate.replace('-', "_"),
            path,
            line,
            tokens,
            imports: imported.clone(),
            scenario: false,
        })
        .collect();
    if let Ok(file) = verus_syn::parse_file(text) {
        for item in &file.items {
            if let verus_syn::Item::Macro(call) = item
                && call
                    .mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|s| s.ident == "scenario")
            {
                out.push(Block {
                    krate: krate.replace('-', "_"),
                    path: path.to_path_buf(),
                    line: verus_syn::spanned::Spanned::span(item).start().line,
                    tokens: TokenStream::new(),
                    imports: Vec::new(),
                    scenario: true,
                });
            }
        }
    }
    out
}

enum What {
    /// A context: its name, whether it writes `open`, the entries it opens, and its commands
    /// whose fact a tie states.
    Context {
        name: String,
        opens: bool,
        entries: Vec<String>,
        tied: Vec<String>,
    },
    /// A tie: its left, the contexts after it, and the entries its rows issue.
    Tie {
        left: String,
        to: Vec<(String, usize)>,
        issues: Vec<String>,
    },
    /// A `joins`: its name, and each row's context with its tie and its line.
    Joins {
        name: String,
        rows: Vec<(String, Option<String>, usize)>,
    },
    /// A `scenario!`: an example of one context.
    Scenario,
}

/// The top-level words of a block: what follows `open`, `entries` and the rows of `commands`.
fn words(tokens: &TokenStream) -> Vec<TokenTree> {
    tokens.clone().into_iter().collect()
}

/// The group that follows the word `key` at the top of the tokens, if any.
fn group_after(trees: &[TokenTree], key: &str) -> Option<TokenStream> {
    trees.windows(2).find_map(|pair| match pair {
        [TokenTree::Ident(word), TokenTree::Group(group)]
            if word == key && group.delimiter() == Delimiter::Brace =>
        {
            Some(group.stream())
        }
        _ => None,
    })
}

/// What one `bounded_context!` says, from its head and the words the rule needs.
fn read(block: &Block) -> Option<Read> {
    let (path, line, tokens) = (&block.path, block.line, &block.tokens);
    if block.scenario {
        return Some(Read {
            krate: block.krate.clone(),
            path: path.to_path_buf(),
            line,
            what: What::Scenario,
            imports: Vec::new(),
        });
    }
    let what = match crate::blocks::head_of(tokens) {
        crate::blocks::Head::Declaring { name, .. } => {
            let trees = words(tokens);
            let opens = trees
                .iter()
                .any(|t| matches!(t, TokenTree::Ident(w) if w == "open"));
            let entries = group_after(&trees, "open")
                .and_then(|open| group_after(&words(&open), "entries"))
                .map(|entries| {
                    let rows = words(&entries);
                    let mut names = Vec::new();
                    let mut start = true;
                    for tree in &rows {
                        match tree {
                            TokenTree::Ident(name) if start => {
                                names.push(name.to_string());
                                start = false;
                            }
                            TokenTree::Punct(p) if p.as_char() == ';' => start = true,
                            TokenTree::Punct(p) if p.as_char() == '#' => {}
                            TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket => {}
                            _ => start = false,
                        }
                    }
                    names
                })
                .unwrap_or_default();
            let tied = group_after(&trees, "commands")
                .map(|commands| {
                    let rows = words(&commands);
                    let mut found = Vec::new();
                    let mut current: Option<String> = None;
                    for (at, tree) in rows.iter().enumerate() {
                        match tree {
                            TokenTree::Ident(word) if word == "external" || word == "internal" => {
                                current = match rows.get(at + 1) {
                                    Some(TokenTree::Ident(name)) => Some(name.to_string()),
                                    _ => None,
                                };
                            }
                            TokenTree::Ident(word) if word == "tied" => {
                                if let Some(name) = &current {
                                    found.push(name.clone());
                                }
                            }
                            _ => {}
                        }
                    }
                    found
                })
                .unwrap_or_default();
            What::Context {
                name: name.0,
                opens,
                entries,
                tied,
            }
        }
        crate::blocks::Head::Tie { left, to } => {
            let trees = words(tokens);
            let issues = group_after(&trees, "policies")
                .map(|policies| {
                    let mut names = Vec::new();
                    collect_now(&policies, &mut names);
                    names
                })
                .unwrap_or_default();
            What::Tie {
                left: left.0,
                to,
                issues,
            }
        }
        crate::blocks::Head::Joins { name, rows } => What::Joins {
            name: name.0,
            rows: rows
                .into_iter()
                .map(|(context, tie)| (context.0, tie.map(|t| t.0), context.1))
                .collect(),
        },
        crate::blocks::Head::Part { .. }
        | crate::blocks::Head::Gathered
        | crate::blocks::Head::Unread => return None,
    };
    Some(Read {
        krate: block.krate.clone(),
        path: path.to_path_buf(),
        line,
        what,
        imports: block.imports.clone(),
    })
}

/// The commands a tie's rows issue `now`.
fn collect_now(tokens: &TokenStream, out: &mut Vec<String>) {
    let trees = words(tokens);
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(word) if word == "now" => {
                if let Some(TokenTree::Ident(name)) = trees.get(at + 1) {
                    out.push(name.to_string());
                }
            }
            TokenTree::Group(group) => collect_now(&group.stream(), out),
            _ => {}
        }
    }
}

/// The findings of `tied` over the blocks of the files given, each `(path, line, tokens)` of a
/// `bounded_context!`.
pub fn tied(blocks: &[Block]) -> Vec<Finding> {
    let read: Vec<Read> = blocks.iter().filter_map(read).collect();
    let mut findings = Vec::new();
    let mut found = |path: &Path, line: usize, message: String| {
        findings.push(Finding {
            rule: "tied",
            path: path.to_path_buf(),
            line,
            message,
        });
    };
    let context = |name: &str| {
        read.iter().find_map(|r| match &r.what {
            What::Context {
                name: n,
                opens,
                tied,
                ..
            } if n == name => Some((*opens, tied)),
            _ => None,
        })
    };
    let tie_of = |left: &str| {
        read.iter().find_map(|r| match &r.what {
            What::Tie { left: l, to, .. } if l == left => Some((r, to)),
            _ => None,
        })
    };
    // A context has one tie in a workspace, which names every context it is tied to.
    for (at, tie) in read.iter().enumerate() {
        let What::Tie { left, .. } = &tie.what else {
            continue;
        };
        let first = read[..at]
            .iter()
            .find(|r| matches!(&r.what, What::Tie { left: l, .. } if l == left));
        if let Some(first) = first {
            found(
                &tie.path,
                tie.line,
                format!(
                    "`{left}` has a tie already, in the crate `{}` at {}:{}: a context has one tie \
                     in a workspace, which names after `to` every context it is tied to. Add the \
                     contexts this one names to that tie, and delete this one",
                    first.krate.replace('_', "-"),
                    first.path.display(),
                    first.line
                ),
            );
        }
    }
    let mut joined: Vec<(String, &Path, usize)> = Vec::new();
    for joins in &read {
        let What::Joins { name, rows } = &joins.what else {
            continue;
        };
        for (at, (row, tie, line)) in rows.iter().enumerate() {
            let last = at + 1 == rows.len();
            if joined.iter().any(|(c, _, _)| c == row) {
                found(
                    &joins.path,
                    *line,
                    format!(
                        "`{row}` stands in another `joins` too: a context is joined once, into one \
                         bounded context; list it in one `joins`, or merge the two"
                    ),
                );
            }
            joined.push((row.clone(), &joins.path, *line));
            match context(row) {
                Some((false, _)) => found(
                    &joins.path,
                    *line,
                    format!(
                        "`{row}` writes no `open`, and every context of a `joins` says what it \
                         opens to the contexts tied to it: write `open` last in its block, or \
                         `open: nothing,`"
                    ),
                ),
                Some((true, tied)) if tie.is_none() && !tied.is_empty() => {
                    let write = if last {
                        format!(
                            "the last context has nothing after it to be tied to; move `{row}` \
                             before the contexts its tie names, and write `{row} tied by {row}Tie` \
                             there"
                        )
                    } else {
                        format!("write `tied by {row}Tie`")
                    };
                    found(
                        &joins.path,
                        *line,
                        format!(
                            "`{row}` is not tied in `{name}`, and its command `{}` says a tie \
                             states its fact (`facts: tied`): {write}",
                            tied[0]
                        ),
                    )
                }
                Some(_) | None => {}
            }
            match (tie, tie_of(row)) {
                (None, Some((found_tie, _))) => {
                    let write = if last {
                        format!(
                            "`{row}` stands last, with nothing after it to be tied to: move it \
                             before the contexts its tie names, and write `{row} tied by {row}Tie`"
                        )
                    } else {
                        format!("write `{row} tied by {row}Tie`")
                    };
                    found(
                        &joins.path,
                        *line,
                        format!(
                            "`{row}` is not tied in `{name}`, and the tie of `{row}` stands at \
                             {}:{}: a tie of a context joined is never left out, or what it states \
                             would hold nowhere; {write}",
                            found_tie.path.display(),
                            found_tie.line
                        ),
                    )
                }
                (Some(tie), _) if *tie != format!("{row}Tie") => found(
                    &joins.path,
                    *line,
                    format!(
                        "`{tie}` is not the tie of `{row}`: the tie of `{row}` is `{row}Tie`, \
                         written `tie of {row} to ..;`"
                    ),
                ),
                (Some(tie), Some((found_tie, to))) => {
                    // The row is held to the tie of its context by the crate it takes it from.
                    let taken = joins
                        .imports
                        .iter()
                        .find(|(_, imported)| imported == tie)
                        .map(|(krate, _)| krate.clone());
                    if let Some(taken) = taken.filter(|k| *k != found_tie.krate) {
                        found(
                            &joins.path,
                            *line,
                            format!(
                                "`{name}` takes `{tie}` from the crate `{}`, and the tie of `{row}` \
                                 is the one of the crate `{}` at {}:{}: import it from there, `use \
                                 {}::{tie};`",
                                taken.replace('_', "-"),
                                found_tie.krate.replace('_', "-"),
                                found_tie.path.display(),
                                found_tie.line,
                                found_tie.krate
                            ),
                        );
                    }
                    for (after, _) in to {
                        let stands_after = rows[at + 1..].iter().any(|(c, _, _)| c == after);
                        if !stands_after {
                            found(
                                &joins.path,
                                *line,
                                format!(
                                    "`{row}` is tied to `{after}`, which does not stand after it \
                                     in `{name}`: a tie runs to contexts listed after its own; \
                                     move `{after}` after `{row}`, or, where the two are tied \
                                     both ways, merge them"
                                ),
                            );
                        }
                    }
                }
                (Some(_), None) | (None, None) => {}
            }
        }
    }
    // A scenario is of one context: a crate that joins several holds none.
    for scenario in read.iter().filter(|r| matches!(r.what, What::Scenario)) {
        let joined = read.iter().find_map(|r| match &r.what {
            What::Joins { name, .. } if r.krate == scenario.krate => Some(name),
            _ => None,
        });
        if let Some(name) = joined {
            found(
                &scenario.path,
                scenario.line,
                format!(
                    "a `scenario!` is an example of one bounded context, and this crate joins \
                     several into `{name}`: of the whole, write a theorem by hand, a `proof fn` \
                     in this crate about `{name}`, and name it in `theorems` of the `joins` \
                     (`trustbelt docs blocks tie theorems`); an example of one context stands in \
                     that context's crate"
                ),
            );
        }
    }
    // Every entry a context opens is issued by a tie.
    for opened in &read {
        let What::Context { name, entries, .. } = &opened.what else {
            continue;
        };
        for entry in entries {
            let issued = read.iter().any(|r| {
                matches!(&r.what, What::Tie { to, issues, .. }
                    if to.iter().any(|(c, _)| c == name) && issues.contains(entry))
            });
            let any_tie = read.iter().any(|r| matches!(&r.what, What::Tie { .. }));
            if !issued && any_tie {
                found(
                    &opened.path,
                    opened.line,
                    format!(
                        "`{name}` opens the entry `{entry}`, and no tie issues it: an internal \
                         command no policy of its context issues happens only where a tie issues \
                         it `now`; issue it from the tie of a context tied to `{name}`, or delete \
                         it from `entries`"
                    ),
                );
            }
        }
    }
    findings
}

/// The heads of the `bounded_context!` blocks of a text, each with its line.
pub fn blocks_of(path: &Path, text: &str) -> Vec<(PathBuf, usize, TokenStream)> {
    let Ok(file) = verus_syn::parse_file(text) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in &file.items {
        let verus_syn::Item::Macro(call) = item else {
            continue;
        };
        let named = call
            .mac
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "bounded_context");
        if named {
            out.push((
                path.to_path_buf(),
                verus_syn::spanned::Spanned::span(item).start().line,
                call.mac.tokens.clone(),
            ));
        }
    }
    out
}
