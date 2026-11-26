//! The document is complete: each statement of a block, changed, changes it.
//!
//! The gate `document` holds the document current, and the macros' tests hold each field of a
//! block in what the block becomes; this test holds each field in the document. For every example
//! crate it changes the author's text one token at a time, in every block and in every helper
//! formula a block calls (a name gets a letter more, a number one more, a text and a doc comment
//! a word more), writes the document again, and asks that it differ, or that it cannot be
//! written: a change the document cannot show is refused, never passed over. A token whose
//! change leaves the document as it was is one the document does not show. Each such place is
//! either a defect of the generator, to fix, or left out on purpose, and then listed in
//! [`LEFT_OUT`] with its reason; a place not listed fails the test, and so does a listed place
//! the walk no longer meets.
//!
//! It reads the crate's files as the tool does (`trustbelt document`): its modules in order, the
//! blocks at the top of each file, and each `spec fn` inside `verus!`, cut from the file as the
//! author wrote it. Before it changes anything it asks that the document it writes be the one
//! written beside the crate, so that it walks the document the gate holds.

use proc_macro2::{Delimiter, LineColumn, TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::model::{Block, ByHand, Helper, SharedValues};
use super::write::Page;

/// The places the document leaves out on purpose, each `(block, place, why)`: the place is the
/// field of the block, and the word of its grammar the token stands after, as [`places`] names
/// it. The list is read in review; a token left out of the document at a place not here fails the
/// test, and so does a place here that no token stands at any more.
const LEFT_OUT: &[(&str, &str, &str)] = &[
    (
        "bounded_context",
        "invariants: trigger",
        "a trigger tells Verus where to use a `forall`; it says nothing of the rule",
    ),
    (
        "bounded_context",
        "part",
        "a part's doc comment speaks to who opens its file; the document is split by aggregate, \
         not by part",
    ),
    (
        "aggregate",
        "handles: proved",
        "a lemma by hand gives Verus an argument for what the block asserts there; the statement \
         it helps, a way of `may become`, is the block's, which the document prints",
    ),
    (
        "aggregate",
        "steps left: proved",
        "a lemma by hand gives Verus an argument for what the block asserts there; the statement \
         it helps, the steps left, is the block's, which the document prints",
    ),
    (
        "command",
        "events: proved",
        "a lemma by hand gives Verus an argument for what the block asserts there; the statement \
         it helps, the invariant of the state the arrow leads to, is the block's, which the \
         document prints",
    ),
    (
        "value_objects",
        "head: proved",
        "a lemma by hand gives Verus an argument that the operation's code stays inside its \
         integer; the operation, which the document prints, is the statement",
    ),
    (
        "bounded_context",
        "parts",
        "where the parts stand is the layout of the files, not the business",
    ),
    (
        "bounded_context",
        "policies: key",
        "the name the rows of an aggregate give its key: the rows are printed with it, and a name \
         they do not bind is the compiler's to refuse",
    ),
];

/// The blocks, by the names of their macros.
const BLOCKS: [&str; 5] = [
    "value_objects",
    "aggregate",
    "command",
    "bounded_context",
    "scenario",
];

/// An example crate: its package, its directory, and the crate of shared values it depends on.
struct Example {
    package: &'static str,
    dir: &'static str,
    shared: Option<(&'static str, &'static str, &'static str)>,
}

const EXAMPLES: [Example; 6] = [
    Example {
        package: "shop-domain",
        dir: "example/shop/domain",
        shared: None,
    },
    Example {
        package: "lender-domain",
        dir: "example/lender/domain",
        shared: None,
    },
    Example {
        package: "grammar-domain",
        dir: "example/grammar/domain",
        shared: None,
    },
    Example {
        package: "ordering-domain",
        dir: "example/pair/ordering",
        shared: Some(("pair-values", "example/pair/values", "../values/DOMAIN.md")),
    },
    Example {
        package: "billing-domain",
        dir: "example/pair/billing",
        shared: Some(("pair-values", "example/pair/values", "../values/DOMAIN.md")),
    },
    Example {
        package: "pair-values",
        dir: "example/pair/values",
        shared: None,
    },
];

fn root() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
}

/// The files of a crate, each `(path from the root, text)`, in the order of its modules: the
/// root `src/lib.rs`, then each module it declares, depth first, as the tool reads them.
fn files(dir: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    module(
        &format!("{dir}/src/lib.rs"),
        &format!("{dir}/src"),
        &mut out,
    );
    out
}

fn module(path: &str, children: &str, out: &mut Vec<(String, String)>) {
    let text = std::fs::read_to_string(root().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    let declared: Vec<String> = text
        .lines()
        .filter_map(|line| {
            let line = line.trim();
            let rest = line
                .strip_prefix("pub mod ")
                .or(line.strip_prefix("mod "))?;
            rest.strip_suffix(';').map(str::to_string)
        })
        .collect();
    out.push((path.to_string(), text));
    for name in declared {
        let file = format!("{children}/{name}.rs");
        if root().join(&file).is_file() {
            module(&file, &format!("{children}/{name}"), out);
        } else {
            module(
                &format!("{children}/{name}/mod.rs"),
                &format!("{children}/{name}"),
                out,
            );
        }
    }
}

/// Whether the trees at `at` are a doc comment, `#[doc = ".."]`.
fn doc_at(trees: &[TokenTree], at: usize) -> bool {
    matches!(
        (trees.get(at), trees.get(at + 1)),
        (Some(TokenTree::Punct(hash)), Some(TokenTree::Group(group)))
            if hash.as_char() == '#'
                && group.delimiter() == Delimiter::Bracket
                && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(doc)) if doc == "doc")
    )
}

/// The text of a doc comment's attribute.
fn doc_line(group: &TokenTree) -> String {
    let TokenTree::Group(group) = group else {
        return String::new();
    };
    group
        .stream()
        .into_iter()
        .find_map(|tree| match tree {
            TokenTree::Literal(literal) => syn::parse_str::<syn::LitStr>(&literal.to_string())
                .ok()
                .map(|text| text.value()),
            TokenTree::Group(_) | TokenTree::Ident(_) | TokenTree::Punct(_) => None,
        })
        .unwrap_or_default()
}

/// A block or a helper formula as the walk finds it in a file: what it is, and its tokens.
struct Found {
    /// The macro of a block, or `spec fn` for a helper formula.
    kind: String,
    /// The block or the helper, its tokens: the body of a block, or the whole of a helper from
    /// its first word to its closing brace.
    tokens: TokenStream,
    block: Option<Block>,
    helper: Option<Helper>,
}

/// The author's text from `start` to `end`, its lines as written; each line after the first
/// loses the indentation the first line stands at, as the tool cuts a helper.
fn cut(lines: &[&str], start: LineColumn, end: LineColumn) -> String {
    let mut out = Vec::new();
    for number in start.line..=end.line {
        let Some(line) = lines.get(number.saturating_sub(1)) else {
            break;
        };
        let from = if number == start.line {
            start.column
        } else {
            0
        };
        let taken = line.chars().skip(from);
        let mut piece: String = if number == end.line {
            taken.take(end.column.saturating_sub(from)).collect()
        } else {
            taken.collect()
        };
        if number != start.line {
            let indent: String = piece.chars().take(start.column).collect();
            if indent.chars().all(char::is_whitespace) {
                piece = piece.chars().skip(start.column).collect();
            }
        }
        out.push(piece.trim_end().to_string());
    }
    out.join("\n")
}

/// The blocks at the top of a file and the helper formulas inside its `verus!`, in the order
/// written; `None` when the file is no Rust.
fn found_in(shown: &str, text: &str) -> Option<Vec<Found>> {
    let stream: TokenStream = text.parse().ok()?;
    let trees: Vec<TokenTree> = stream.into_iter().collect();
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        let TokenTree::Ident(ident) = tree else {
            continue;
        };
        let (Some(TokenTree::Punct(bang)), Some(TokenTree::Group(body))) =
            (trees.get(at + 1), trees.get(at + 2))
        else {
            continue;
        };
        if bang.as_char() != '!'
            || (at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.'))
        {
            continue;
        }
        let name = ident.to_string();
        if BLOCKS.contains(&name.as_str()) {
            out.push(Found {
                kind: name.clone(),
                tokens: body.stream(),
                block: Some(Block {
                    macro_name: name,
                    tokens: body.stream(),
                    at: format!("{shown}:{}", ident.span().start().line),
                }),
                helper: None,
            });
        } else if name == "verus" {
            out.extend(helpers_in(shown, &lines, &body.stream()));
        }
    }
    Some(out)
}

/// Each `spec fn` of the tokens inside `verus!`: from its first word (`pub`, `open`, `spec`) to
/// the closing brace of its body, with the doc comment above it.
fn helpers_in(shown: &str, lines: &[&str], stream: &TokenStream) -> Vec<Found> {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let word = |at: usize, w: &str| matches!(trees.get(at), Some(TokenTree::Ident(i)) if i == w);
    let mut out = Vec::new();
    for at in 0..trees.len() {
        if !(word(at, "spec") && word(at + 1, "fn")) {
            continue;
        }
        let Some(TokenTree::Ident(name)) = trees.get(at + 2) else {
            continue;
        };
        let mut start = at;
        while start > 0
            && (word(start - 1, "open")
                || word(start - 1, "closed")
                || word(start - 1, "pub")
                || matches!(&trees[start - 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis && word(start - 2, "pub")))
        {
            start -= 1;
        }
        let mut docs = Vec::new();
        let mut before = start;
        while before >= 2 && doc_at(&trees, before - 2) {
            docs.push(doc_line(&trees[before - 1]));
            before -= 2;
        }
        docs.reverse();
        let docs: Vec<String> = docs
            .iter()
            .map(|line| line.strip_prefix(' ').unwrap_or(line).trim().to_string())
            .filter(|line| !line.is_empty())
            .collect();
        let Some(end) = (at + 3..trees.len()).find(
            |i| matches!(&trees[*i], TokenTree::Group(g) if g.delimiter() == Delimiter::Brace),
        ) else {
            continue;
        };
        let written = cut(lines, trees[start].span().start(), trees[end].span().end());
        let tokens: TokenStream = trees[start..=end].iter().cloned().collect();
        out.push(Found {
            kind: "spec fn".to_string(),
            helper: Some(Helper {
                name: name.to_string(),
                doc: (!docs.is_empty()).then(|| docs.join(" ")),
                calls: written
                    .parse::<TokenStream>()
                    .map(|tokens| super::calls(&tokens))
                    .unwrap_or_default(),
                written,
                at: format!("{shown}:{}", name.span().start().line),
                from: None,
            }),
            tokens,
            block: None,
        });
    }
    out
}

/// The blocks and helpers of each file, `None` for a file that is no Rust.
fn parsed(texts: &[(String, String)]) -> Vec<Option<Vec<Found>>> {
    texts
        .iter()
        .map(|(shown, text)| found_in(shown, text))
        .collect()
}

/// The document of an example from the blocks and helpers of its files (and of its crate of
/// shared values), or why it cannot be written.
fn generate(
    example: &Example,
    files: &[Option<Vec<Found>>],
    shared: &[Option<Vec<Found>>],
) -> Result<Vec<Page>, String> {
    let mut blocks = Vec::new();
    let mut by_hand = ByHand::default();
    for found in files {
        for found in found.as_ref().ok_or("a file is no Rust")? {
            if let Some(block) = &found.block {
                blocks.push(Block {
                    macro_name: block.macro_name.clone(),
                    tokens: block.tokens.clone(),
                    at: block.at.clone(),
                });
            }
            by_hand.helpers.extend(found.helper.clone());
        }
    }
    if let Some(pages) =
        super::values_document(example.package, &blocks, &by_hand).map_err(|e| e.to_string())?
    {
        return Ok(pages);
    }
    if let Some((package, _, document)) = example.shared {
        for found in shared {
            for found in found.as_ref().ok_or("a file is no Rust")? {
                by_hand
                    .helpers
                    .extend(found.helper.clone().map(|helper| Helper {
                        from: Some(package.to_string()),
                        ..helper
                    }));
            }
        }
        by_hand.shared.push(SharedValues {
            package: package.to_string(),
            document: document.to_string(),
        });
    }
    super::document(example.package, &blocks, &by_hand)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| "no document".to_string())
}

/// How the walk changes one token.
#[derive(Clone, Copy, Debug)]
#[repr(u8)]
enum Change {
    /// A name: a letter more at its end.
    Name,
    /// A whole number: one more.
    Number,
    /// A text: a letter more at its start.
    Text,
    /// A doc comment: a word more at its end.
    Doc,
}

/// One token the walk changes: in which file, where, how, and the place it stands at.
struct Site {
    file: usize,
    /// Which of the blocks and helpers of its file, in the order written.
    nth: usize,
    start: LineColumn,
    end: LineColumn,
    change: Change,
    /// The block's macro or `spec fn`, and the place in it ([`places`]).
    kind: String,
    place: String,
    /// The block's name and the token, for the report.
    shown: String,
}

/// The fields of each block at the top of its text, and the words of its grammar inside them,
/// that name a place: the field a token stands in, and the last of these words before it.
fn grammar(kind: &str) -> &'static [&'static str] {
    match kind {
        "value_objects" => &["const", "fn", "at", "most"],
        "aggregate" => &[
            "invariant",
            "refuses",
            "handles",
            "initial",
            "terminal",
            "steps",
            "left",
            "may",
            "become",
        ],
        "command" => &[
            "creates", "changes", "events", "errors", "decide", "examples", "let",
        ],
        "bounded_context" => &[
            "part",
            "parts",
            "actors",
            "commands",
            "external",
            "internal",
            "on",
            "creates",
            "sent",
            "by",
            "facts",
            "proved",
            "shown",
            "requests",
            "waiting",
            "asked",
            "policies",
            "now",
            "attempt",
            "outside",
            "later",
            "because",
            "invariants",
            "trigger",
            "refuses",
        ],
        "scenario" => &[
            "let",
            "given",
            "after",
            "supposing",
            "when",
            "sends",
            "then",
            "events",
            "outside",
            "later",
            "because",
            "reply",
            "rejected",
            "proved",
            "by",
        ],
        _ => &[],
    }
}

/// The places of a block's tokens, in the order [`sites`] walks them: the field at the top of
/// the block a token stands in (a run of its words: `steps left`), and the last word of the
/// grammar before the token inside that field (`facts`, `proved by`), joined by `: `.
fn places(kind: &str, stream: &TokenStream) -> Vec<String> {
    let mut out = Vec::new();
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    // A part of a context says so before anything else, after its doc comment.
    let part = trees
        .iter()
        .any(|tree| matches!(tree, TokenTree::Ident(word) if word == "part"));
    let mut field = String::from(if part { "part" } else { "head" });
    let mut word = String::new();
    let mut at = 0;
    let mut last_top_word = false;
    while at < trees.len() {
        if doc_at(&trees, at) {
            out.push(place(&field, &word));
            at += 2;
            last_top_word = false;
            continue;
        }
        // `proved by <lemma>` outside `bounded_context!`: its three tokens, and then the words
        // before it again.
        if proved_at(kind, &trees, at) {
            for _ in at..(at + 3).min(trees.len()) {
                out.push(place(&field, "proved"));
            }
            at += 3;
            last_top_word = false;
            continue;
        }
        match &trees[at] {
            TokenTree::Ident(ident) if top_field(kind, &ident.to_string()) => {
                if last_top_word {
                    field.push(' ');
                    field.push_str(&ident.to_string());
                } else {
                    field = ident.to_string();
                }
                word.clear();
                last_top_word = true;
                out.push(place(&field, &word));
            }
            TokenTree::Group(group) => {
                inner(kind, &field, &mut word, &group.stream(), 1, &mut out);
                last_top_word = false;
            }
            tree => {
                if let TokenTree::Ident(ident) = tree
                    && grammar(kind).contains(&ident.to_string().as_str())
                {
                    word = ident.to_string();
                }
                out.push(place(&field, &word));
                last_top_word = false;
            }
        }
        at += 1;
    }
    out
}

/// Whether a word at the top of a block is the name of one of its fields.
fn top_field(kind: &str, word: &str) -> bool {
    match kind {
        "aggregate" => [
            "handles", "initial", "terminal", "steps", "left", "may", "become",
        ]
        .contains(&word),
        "command" => [
            "creates", "changes", "events", "errors", "decide", "examples",
        ]
        .contains(&word),
        "bounded_context" => [
            "part",
            "parts",
            "actors",
            "commands",
            "requests",
            "waiting",
            "policies",
            "invariants",
        ]
        .contains(&word),
        "scenario" => false,
        _ => false,
    }
}

/// Whether `proved by <lemma>` of a block other than `bounded_context!` begins at `at`: a lemma
/// by hand after an arrow, a command of `handles`, a row of `steps left` or an operation.
fn proved_at(kind: &str, trees: &[TokenTree], at: usize) -> bool {
    kind != "bounded_context"
        && matches!(&trees[at], TokenTree::Ident(word) if word == "proved")
        && matches!(trees.get(at + 1), Some(TokenTree::Ident(word)) if word == "by")
}

fn place(field: &str, word: &str) -> String {
    if word.is_empty() {
        field.to_string()
    } else {
        format!("{field}: {word}")
    }
}

fn inner(
    kind: &str,
    field: &str,
    word: &mut String,
    stream: &TokenStream,
    depth: usize,
    out: &mut Vec<String>,
) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut at = 0;
    while at < trees.len() {
        if doc_at(&trees, at) {
            out.push(place(field, word));
            at += 2;
            continue;
        }
        if proved_at(kind, &trees, at) {
            for _ in at..(at + 3).min(trees.len()) {
                out.push(place(field, "proved"));
            }
            at += 3;
            continue;
        }
        // The aggregate a group of rows of `policies` or `waiting` is of, and the name of its key:
        // `Order(id) { .. }`.
        if depth == 1
            && (field == "policies" || field == "waiting")
            && matches!(&trees[at], TokenTree::Ident(_))
            && matches!(trees.get(at + 1), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
            && matches!(trees.get(at + 2), Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Brace)
        {
            *word = "aggregate".to_string();
            out.push(place(field, word));
            if let Some(TokenTree::Group(key)) = trees.get(at + 1) {
                *word = "key".to_string();
                inner(kind, field, word, &key.stream(), depth + 1, out);
            }
            word.clear();
            at += 2;
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => inner(kind, field, word, &group.stream(), depth + 1, out),
            TokenTree::Punct(punct) if punct.as_char() == ';' => {
                // A row ends: the next says its own words.
                word.clear();
                out.push(place(field, word));
            }
            tree => {
                if let TokenTree::Ident(ident) = tree
                    && grammar(kind).contains(&ident.to_string().as_str())
                {
                    *word = ident.to_string();
                }
                out.push(place(field, word));
            }
        }
        at += 1;
    }
}

/// Each token of a stream the walk changes, with its place, in the order [`places`] gives them:
/// each name, whole number and text, and each doc comment whole.
fn walk(
    stream: &TokenStream,
    places: &mut std::vec::IntoIter<String>,
    out: &mut Vec<(LineColumn, LineColumn, Change, String, String)>,
) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut at = 0;
    while at < trees.len() {
        if doc_at(&trees, at) {
            let place = places.next().unwrap_or_default();
            let span = trees[at + 1].span();
            out.push((
                span.start(),
                span.end(),
                Change::Doc,
                place,
                "a doc comment".to_string(),
            ));
            at += 2;
            continue;
        }
        match &trees[at] {
            TokenTree::Group(group) => walk(&group.stream(), places, out),
            TokenTree::Ident(ident) => {
                let place = places.next().unwrap_or_default();
                let span = ident.span();
                out.push((
                    span.start(),
                    span.end(),
                    Change::Name,
                    place,
                    ident.to_string(),
                ));
            }
            TokenTree::Literal(literal) => {
                let place = places.next().unwrap_or_default();
                let text = literal.to_string();
                let change = if text.starts_with(|c: char| c.is_ascii_digit()) {
                    Some(Change::Number)
                } else if text.contains('"') {
                    Some(Change::Text)
                } else {
                    None
                };
                if let Some(change) = change {
                    let span = literal.span();
                    out.push((span.start(), span.end(), change, place, text));
                }
            }
            TokenTree::Punct(_) => {
                places.next();
            }
        }
        at += 1;
    }
}

/// Every token of an example the walk changes: in each block, and in each helper formula its
/// blocks call, directly or through another.
fn sites(texts: &[(String, String)]) -> Vec<Site> {
    let mut all: Vec<(usize, usize, Found)> = Vec::new();
    for (file, (shown, text)) in texts.iter().enumerate() {
        for (nth, found) in found_in(shown, text)
            .expect("the example is Rust")
            .into_iter()
            .enumerate()
        {
            all.push((file, nth, found));
        }
    }
    // A crate of shared values prints every helper it writes; a domain crate those its blocks
    // call.
    let values_only = all
        .iter()
        .all(|(_, _, found)| matches!(found.kind.as_str(), "value_objects" | "spec fn"));
    let called: Vec<String> = all
        .iter()
        .filter(|(_, _, found)| found.block.is_some())
        .flat_map(|(_, _, found)| super::calls(&found.tokens))
        .collect();
    let by_hand = ByHand {
        helpers: all
            .iter()
            .filter_map(|(_, _, f)| f.helper.clone())
            .collect(),
        ..ByHand::default()
    };
    let named = super::named_helpers(called.iter().map(String::as_str), &by_hand);
    let mut out = Vec::new();
    // A token written again in the same place of the same block is changed once: `id` in each
    // row of `policies`. Data, which the scenarios and the examples of the commands write again
    // and again in the same places (`OrderId(7)`), is changed once in each place in the crate:
    // the document prints a place of every scenario, or of every example, alike.
    let mut seen = BTreeSet::new();
    for (file, nth, found) in &all {
        let (name, places) = match &found.helper {
            Some(helper) => {
                if !values_only && !named.contains(&helper.name) {
                    continue;
                }
                (helper.name.clone(), Vec::new())
            }
            None => (name_of(&found.tokens), places(&found.kind, &found.tokens)),
        };
        let mut walked = Vec::new();
        walk(&found.tokens, &mut places.into_iter(), &mut walked);
        for (start, end, change, place, token) in walked {
            let place = if place.is_empty() {
                "written".to_string()
            } else {
                place
            };
            let data = found.kind == "scenario" || place.starts_with("examples");
            let block = if data { None } else { Some((*file, *nth)) };
            if !seen.insert((
                block,
                found.kind.clone(),
                place.clone(),
                token.clone(),
                change as u8,
            )) {
                continue;
            }
            out.push(Site {
                file: *file,
                nth: *nth,
                start,
                end,
                change,
                kind: found.kind.clone(),
                place,
                shown: format!("{} `{}` {name}: `{token}`", texts[*file].0, found.kind),
            });
        }
    }
    out
}

/// The first name a block declares, after its doc comments, for the report.
fn name_of(body: &TokenStream) -> String {
    let trees: Vec<TokenTree> = body.clone().into_iter().collect();
    let mut at = 0;
    while at < trees.len() {
        if doc_at(&trees, at) {
            at += 2;
            continue;
        }
        if let TokenTree::Ident(ident) = &trees[at]
            && ident != "part"
        {
            return ident.to_string();
        }
        at += 1;
    }
    String::new()
}

/// The byte at which a line and column (of characters) stand in a text.
fn byte_at(text: &str, at: LineColumn) -> usize {
    let mut offset = 0;
    for (number, line) in text.split_inclusive('\n').enumerate() {
        if number + 1 == at.line {
            return offset
                + line
                    .char_indices()
                    .nth(at.column)
                    .map_or(line.len(), |(i, _)| i);
        }
        offset += line.len();
    }
    text.len()
}

/// The text of a file with the token of a site changed.
fn changed(text: &str, site: &Site) -> String {
    let start = byte_at(text, site.start);
    let end = byte_at(text, site.end);
    let token = &text[start..end];
    let replaced = match site.change {
        Change::Name => format!("{token}Q"),
        Change::Number => {
            let digits: String = token.chars().take_while(char::is_ascii_digit).collect();
            let rest = &token[digits.len()..];
            match digits.parse::<u64>() {
                Ok(n) if n < u64::MAX => format!("{}{rest}", n + 1),
                Ok(_) | Err(_) => format!("1{token}"),
            }
        }
        Change::Text => match token.find('"') {
            Some(quote) => format!("{}Q{}", &token[..=quote], &token[quote + 1..]),
            None => token.to_string(),
        },
        Change::Doc => format!("{token} Q"),
    };
    format!("{}{replaced}{}", &text[..start], &text[end..])
}

/// What the walk found in one example: how many tokens it changed, how many of these the
/// document showed and how many it refused, and each it did not show, by place.
#[derive(Default)]
struct Walked {
    changed: usize,
    shown: usize,
    refused: usize,
    missed: BTreeMap<(String, String), Vec<String>>,
}

/// Whether the block a site stands in, changed, is refused by the block itself: then it never
/// builds, and the gates stop before the document.
fn refused_by_block(shown: &str, text: &str, site: &Site) -> bool {
    let Some(found) = found_in(shown, text).and_then(|all| all.into_iter().nth(site.nth)) else {
        return true;
    };
    let expand: fn(TokenStream) -> syn::Result<TokenStream> = match found.kind.as_str() {
        "value_objects" => crate::expand_value_objects,
        "aggregate" => crate::expand_aggregate,
        "command" => crate::expand_command,
        "bounded_context" => crate::expand_bounded_context,
        "scenario" => crate::expand_scenario,
        _ => return false,
    };
    std::panic::catch_unwind(|| expand(found.tokens.clone())).map_or(true, |result| result.is_err())
}

fn walk_example(example: &Example) -> Walked {
    let texts = files(example.dir);
    let shared = example
        .shared
        .map(|(_, dir, _)| files(dir))
        .unwrap_or_default();
    let before = generate(example, &parsed(&texts), &parsed(&shared)).unwrap_or_else(|error| {
        panic!(
            "{}: the document cannot be written: {error}",
            example.package
        )
    });
    for page in &before {
        let path = root().join(example.dir).join(&page.path);
        let written = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            written == page.text,
            "{}: the walk does not write the document written beside the crate; write it with \
             `trustbelt document -p {} --write`, or read the crate as the tool does",
            path.display(),
            example.package
        );
    }
    let sites = sites(&texts);
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let chunks: Vec<Vec<&Site>> = (0..threads)
        .map(|t| sites.iter().skip(t).step_by(threads).collect())
        .collect();
    let results: Vec<Walked> = std::thread::scope(|scope| {
        let handles: Vec<_> = chunks
            .into_iter()
            .map(|chunk| {
                let texts = &texts;
                let shared = &shared;
                let before = &before;
                scope.spawn(move || {
                    // Each file is read once, and the changed file again for each change: the
                    // spans of what is read stay valid while the thread walks.
                    let mut files = parsed(texts);
                    let shared = parsed(shared);
                    let mut walked = Walked::default();
                    for site in chunk {
                        let (shown, text) = &texts[site.file];
                        let mutated = changed(text, site);
                        let kept =
                            std::mem::replace(&mut files[site.file], found_in(shown, &mutated));
                        walked.changed += 1;
                        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            generate(example, &files, &shared)
                        }));
                        files[site.file] = kept;
                        match result {
                            Ok(Ok(pages))
                                if pages == *before && !refused_by_block(shown, &mutated, site) =>
                            {
                                walked
                                    .missed
                                    .entry((site.kind.clone(), site.place.clone()))
                                    .or_default()
                                    .push(site.shown.clone());
                            }
                            Ok(Ok(_)) => walked.shown += 1,
                            Ok(Err(_)) | Err(_) => walked.refused += 1,
                        }
                    }
                    walked
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("a walker"))
            .collect()
    });
    let mut all = Walked::default();
    for walked in results {
        all.changed += walked.changed;
        all.shown += walked.shown;
        all.refused += walked.refused;
        for (key, list) in walked.missed {
            all.missed.entry(key).or_default().extend(list);
        }
    }
    all
}

#[test]
fn every_statement_shows_in_the_document() {
    let mut report = String::new();
    let mut met: BTreeSet<(String, String)> = BTreeSet::new();
    let mut failed = false;
    for example in &EXAMPLES {
        let walked = walk_example(example);
        report.push_str(&format!(
            "{}: {} changed, {} shown, {} refused, {} not shown\n",
            example.package,
            walked.changed,
            walked.shown,
            walked.refused,
            walked.missed.values().map(Vec::len).sum::<usize>()
        ));
        if walked.shown == 0 {
            failed = true;
            report.push_str("    no change showed in the document: the walk changes nothing\n");
        }
        for ((kind, place), list) in &walked.missed {
            met.insert((kind.clone(), place.clone()));
            let listed = LEFT_OUT.iter().any(|(k, p, _)| k == kind && p == place);
            if !listed {
                failed = true;
                report.push_str(&format!(
                    "    `{kind}!`, {place}: {} not shown\n",
                    list.len()
                ));
                for line in list.iter().take(20) {
                    report.push_str(&format!("        {line}\n"));
                }
            }
        }
    }
    for (kind, place, _) in LEFT_OUT {
        if !met.contains(&(kind.to_string(), place.to_string())) {
            failed = true;
            report.push_str(&format!(
                "    `{kind}!`, {place} is listed as left out, and the walk meets no token there\n"
            ));
        }
    }
    assert!(!failed, "{report}");
    eprintln!("{report}");
}
