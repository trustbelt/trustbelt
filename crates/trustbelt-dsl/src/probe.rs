//! The probe of the parser's messages: each block of the three examples, broken one token at a
//! time, is read again, and a refusal must say what the block wanted there.
//!
//! Two passes over every block of `example/{shop,grammar,lender}/domain/src`: the first takes
//! away each token in turn (each leaf, each group whole, each doc comment whole, since an author
//! writes `///` and not its tokens); the second writes each word of the block's grammar
//! misspelled (`hhandles`). Each broken block is expanded. It may still expand: the token was
//! optional, or the text still means something, which the other rules and the compiler judge.
//! Or it is refused, and the message must not be bare: `syn`'s words alone ("expected `,`",
//! "unexpected token"), which say neither which block nor where in it. The test fails on any
//! bare message and prints each with the block, the token and the tokens around it: the list is
//! the work-list.
//!
//! The line between the block's grammar and the author's Rust:
//!
//! - **The block's grammar** is what the block's parser reads token by token: the names of its
//!   fields, its words (`handles`, `invariant`, `refuses`, `none`, `sends`, `now`, `because`, ..),
//!   the names it declares or refers to (a state, a command, an event, a field, a table, a
//!   request), the punctuation between them (`,` `:` `::` `=>` `|` `;`) and the groups that hold
//!   its lists. Each place where it wants one is read through `fields::Place`, whose refusal
//!   names the block and the part of it, says what it wants there in its words, what is written
//!   instead, and shows the line written as the block takes it.
//! - **The author's Rust** is what the block hands to `syn` whole: an expression (an invariant, a
//!   measure, a condition, a value, a fact, a key), a type (of a field, a parameter, a key) and a
//!   pattern (an arm of a `match`, the fields a row of `policies` binds, a path in `parts`). An
//!   error inside it stays in `syn`'s words, which speak of Rust, after the block and the part it
//!   stands in, with the same example: "`aggregate!`, in the invariant of `Open`: expected an
//!   expression". `Place::rust` reads it so.

use proc_macro2::{Group, TokenStream, TokenTree};
use std::path::{Path, PathBuf};

type Expand = fn(TokenStream) -> syn::Result<TokenStream>;

fn expander(block: &str) -> Expand {
    match block {
        "value_objects" => crate::expand_value_objects,
        "aggregate" => crate::expand_aggregate,
        "command" => crate::expand_command,
        "bounded_context" => crate::expand_bounded_context,
        "scenario" => crate::expand_scenario,
        other => panic!("`{other}` is not a block"),
    }
}

const BLOCKS: [&str; 5] = [
    "value_objects",
    "aggregate",
    "command",
    "bounded_context",
    "scenario",
];

/// Each `.rs` file under `dir`, in the order of their paths.
fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
        .map(|entry| entry.expect("an entry of the directory").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// One block of an example: its macro, the file and line it is written at, and its text.
struct Written {
    block: &'static str,
    at: String,
    name: String,
    body: TokenStream,
}

/// The blocks written in a file, at the top of it.
fn blocks_of(path: &Path, root: &Path) -> Vec<Written> {
    let text = std::fs::read_to_string(path).expect("the example's source");
    let stream: TokenStream = text.parse().expect("the example is Rust tokens");
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let mut out = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        let TokenTree::Ident(ident) = tree else {
            continue;
        };
        let Some(block) = BLOCKS.iter().find(|b| ident == *b) else {
            continue;
        };
        let (Some(TokenTree::Punct(bang)), Some(TokenTree::Group(body))) =
            (trees.get(at + 1), trees.get(at + 2))
        else {
            continue;
        };
        if bang.as_char() != '!' {
            continue;
        }
        let file = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        out.push(Written {
            block,
            at: file,
            name: name_of(&body.stream()),
            body: body.stream(),
        });
    }
    out
}

/// The first name a block's text declares, after its doc comments, for the report.
fn name_of(body: &TokenStream) -> String {
    let mut trees = body.clone().into_iter().peekable();
    while let Some(tree) = trees.next() {
        match tree {
            TokenTree::Punct(p) if p.as_char() == '#' => {
                trees.next();
            }
            TokenTree::Ident(ident) if ident != "part" && ident != "pub" => {
                return ident.to_string();
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
            TokenTree::Group(_) => {}
        }
    }
    String::new()
}

/// Whether the trees at `at` are a doc comment, `#[doc = ".."]`, which the probe takes away
/// whole: an author writes `///`, not its tokens.
fn doc_at(trees: &[TokenTree], at: usize) -> bool {
    matches!(
        (trees.get(at), trees.get(at + 1)),
        (Some(TokenTree::Punct(hash)), Some(TokenTree::Group(group)))
            if hash.as_char() == '#'
                && group.delimiter() == proc_macro2::Delimiter::Bracket
                && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(doc)) if doc == "doc")
    )
}

/// How many tokens a stream holds that the probe takes away one at a time: every leaf, every
/// group as a whole, and each doc comment as one.
fn count(stream: &TokenStream) -> usize {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut at = 0;
    let mut out = 0;
    while at < trees.len() {
        if doc_at(&trees, at) {
            out += 1;
            at += 2;
            continue;
        }
        out += match &trees[at] {
            TokenTree::Group(group) => 1 + count(&group.stream()),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => 1,
        };
        at += 1;
    }
    out
}

/// Each token as `count` counts it, written: a group by its opening delimiter.
fn flat(stream: &TokenStream, out: &mut Vec<String>) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut at = 0;
    while at < trees.len() {
        if doc_at(&trees, at) {
            out.push("///..".to_string());
            at += 2;
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    proc_macro2::Delimiter::Brace => ("{", "}"),
                    proc_macro2::Delimiter::Parenthesis => ("(", ")"),
                    proc_macro2::Delimiter::Bracket => ("[", "]"),
                    proc_macro2::Delimiter::None => ("", ""),
                };
                out.push(open.to_string());
                let mut inner = Vec::new();
                flat(&group.stream(), &mut inner);
                if let Some(last) = inner.last_mut() {
                    last.push_str(close);
                } else {
                    out.last_mut()
                        .expect("the group's own entry")
                        .push_str(close);
                }
                out.extend(inner);
            }
            tree => out.push(tree.to_string()),
        }
        at += 1;
    }
}

/// The tokens around the one at `at`, which is marked, for the report.
fn around(stream: &TokenStream, at: usize) -> String {
    let mut tokens = Vec::new();
    flat(stream, &mut tokens);
    let from = at.saturating_sub(5);
    let to = (at + 6).min(tokens.len());
    (from..to)
        .map(|i| {
            if i == at {
                format!(">>{}<<", tokens[i])
            } else {
                tokens[i].clone()
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// What the probe does at the token it reaches.
#[derive(Clone, Copy)]
enum Change<'a> {
    /// Takes it away.
    Delete,
    /// Writes this identifier in place of it.
    Respell(&'a str),
}

/// The stream with the token at `target` (counted as `count` counts) changed, and the token as
/// written, for the report.
fn changed(stream: &TokenStream, target: usize, change: Change<'_>) -> (TokenStream, String) {
    let mut at = 0;
    let mut what = String::new();
    let out = walk(stream, target, change, &mut at, &mut what);
    (out, what)
}

fn walk(
    stream: &TokenStream,
    target: usize,
    change: Change<'_>,
    at: &mut usize,
    what: &mut String,
) -> TokenStream {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut out = TokenStream::new();
    let mut index = 0;
    while index < trees.len() {
        let here = *at;
        *at += 1;
        if doc_at(&trees, index) {
            if here == target {
                *what = "a doc comment".to_string();
            } else {
                out.extend(trees[index..index + 2].iter().cloned());
            }
            index += 2;
            continue;
        }
        let tree = trees[index].clone();
        index += 1;
        if here == target {
            *what = match &tree {
                TokenTree::Group(group) => match group.delimiter() {
                    proc_macro2::Delimiter::Brace => "{ .. }".to_string(),
                    proc_macro2::Delimiter::Parenthesis => "( .. )".to_string(),
                    proc_macro2::Delimiter::Bracket => "[ .. ]".to_string(),
                    proc_macro2::Delimiter::None => "the group".to_string(),
                },
                TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                    tree.to_string()
                }
            };
            match change {
                Change::Delete => {}
                Change::Respell(word) => match &tree {
                    TokenTree::Ident(ident) => {
                        out.extend([TokenTree::Ident(proc_macro2::Ident::new(
                            word,
                            ident.span(),
                        ))]);
                    }
                    TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                        out.extend([tree.clone()]);
                    }
                },
            }
            if let TokenTree::Group(group) = &tree {
                *at += count(&group.stream());
            }
            continue;
        }
        match tree {
            TokenTree::Group(group) => {
                let inner = walk(&group.stream(), target, change, at, what);
                let mut made = Group::new(group.delimiter(), inner);
                made.set_span(group.span());
                out.extend([TokenTree::Group(made)]);
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                out.extend([tree]);
            }
        }
    }
    out
}

/// Each identifier of a stream, counted as `count` counts, outside doc comments.
fn identifiers(stream: &TokenStream, at: &mut usize, out: &mut Vec<(usize, String)>) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut index = 0;
    while index < trees.len() {
        let here = *at;
        *at += 1;
        if doc_at(&trees, index) {
            index += 2;
            continue;
        }
        match &trees[index] {
            TokenTree::Group(group) => identifiers(&group.stream(), at, out),
            TokenTree::Ident(ident) => out.push((here, ident.to_string())),
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        index += 1;
    }
}

/// Whether a message is bare: `syn`'s words alone (`expected ..`, `unexpected ..`), which say
/// neither which block nor where in it; or words that quote nothing, neither a name or a word of
/// the block nor what to write, between backticks (a refusal that says only "no").
fn bare(message: &str) -> bool {
    let message = message.trim();
    message.starts_with("expected") || message.starts_with("unexpected") || !message.contains('`')
}

/// What the probe found in one example.
#[derive(Default)]
struct Found {
    refused: usize,
    bare: Vec<String>,
    panicked: Vec<String>,
}

fn probe(example: &str, respell: bool) -> Found {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join("example").join(example).join("domain/src");
    let mut files = Vec::new();
    sources(&dir, &mut files);
    let mut found = Found::default();
    for file in &files {
        for written in blocks_of(file, &root) {
            let expand = expander(written.block);
            if let Err(error) = expand(written.body.clone()) {
                panic!(
                    "{}: `{}!` is refused as written: {error}",
                    written.at, written.block
                );
            }
            let changes: Vec<(usize, Option<String>)> = if respell {
                let mut ids = Vec::new();
                identifiers(&written.body, &mut 0, &mut ids);
                ids.into_iter()
                    .filter(|(_, word)| grammar(written.block).contains(&word.as_str()))
                    .map(|(at, word)| (at, Some(misspelled(&word))))
                    .collect()
            } else {
                (0..count(&written.body)).map(|at| (at, None)).collect()
            };
            for (at, respelled) in &changes {
                let at = *at;
                let change = match respelled {
                    Some(word) => Change::Respell(word),
                    None => Change::Delete,
                };
                let (broken, what) = changed(&written.body, at, change);
                let place = format!(
                    "{} `{}!` {}, {} `{what}` in `{}`",
                    written.at,
                    written.block,
                    written.name,
                    match change {
                        Change::Delete => "without",
                        Change::Respell(_) => "misspelling",
                    },
                    around(&written.body, at)
                );
                let result = std::panic::catch_unwind(|| expand(broken));
                match result {
                    Err(_) => found.panicked.push(place),
                    Ok(Ok(_)) => {}
                    Ok(Err(error)) => {
                        found.refused += 1;
                        let message = error.to_string();
                        if bare(&message) {
                            found.bare.push(format!("{place}: {message}"));
                        }
                    }
                }
            }
        }
    }
    found
}

/// A word of a block's grammar as an author might mistype it: its first letter twice
/// (`hhandles`, `iif`), which is no word of any block.
fn misspelled(word: &str) -> String {
    let first: String = word.chars().take(1).collect();
    format!("{first}{word}")
}

/// The words of each block's grammar, which the second pass misspells: the names of its fields
/// and the words it reads between them, those of Rust it takes as its own (`if`, `while`)
/// included.
fn grammar(block: &str) -> &'static [&'static str] {
    match block {
        "value_objects" => &["Text", "List", "at", "most", "const", "fn", "self"],
        "aggregate" => &[
            "of",
            "one",
            "state",
            "invariant",
            "refuses",
            "handles",
            "initial",
            "terminal",
            "none",
            "steps",
            "left",
            "may",
            "become",
            "itself",
        ],
        "command" => &[
            "changes", "events", "errors", "none", "decide", "examples", "reject", "from",
            "nothing", "if", "else", "match",
        ],
        "bounded_context" => &[
            "part",
            "of",
            "parts",
            "none",
            "crate",
            "actors",
            "commands",
            "external",
            "internal",
            "on",
            "creates",
            "listed",
            "in",
            "sent",
            "by",
            "anyone",
            "facts",
            "proved",
            "shown",
            "requests",
            "answered",
            "waiting",
            "asked",
            "policies",
            "now",
            "attempt",
            "outside",
            "later",
            "because",
            "nothing",
            "invariants",
            "trigger",
            "refuses",
            "rest",
            "empty",
            "as",
            "before",
        ],
        "scenario" => &[
            "given",
            "initial",
            "after",
            "supposing",
            "when",
            "sends",
            "then",
            "events",
            "sent",
            "later",
            "because",
            "reply",
            "Done",
            "Waiting",
            "rejected",
            "NotFound",
            "AlreadyExists",
            "ChainRejected",
            "unauthorized",
            "untrue",
            "rest",
            "empty",
            "as",
            "before",
        ],
        other => panic!("`{other}` is not a block"),
    }
}

#[test]
fn no_bare_message() {
    let mut report = String::new();
    let mut failed = false;
    for respell in [false, true] {
        for example in ["shop", "grammar", "lender"] {
            let found = probe(example, respell);
            report.push_str(&format!(
                "{example} ({}): {} refused, {} bare, {} panicked\n",
                if respell { "misspelled" } else { "deleted" },
                found.refused,
                found.bare.len(),
                found.panicked.len()
            ));
            for line in found.bare.iter().chain(&found.panicked) {
                failed = true;
                report.push_str(&format!("    {line}\n"));
            }
        }
    }
    assert!(!failed, "{report}");
}
