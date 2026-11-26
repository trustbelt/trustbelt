//! The documents generated from the blocks of the three example domains: each is what the tool
//! prints, the same bytes every time, and its files are those in the repository, an index and a
//! file for each aggregate, and no other; every link between them leads to a file of the document
//! and a heading there, as GitHub makes anchors; every diagram in them is one of the Mermaid forms
//! the generator may emit, checked by a checker of exactly that set written here, apart from the
//! generator; the arrows of each state diagram are the arrows `events` declares, drawn in two
//! diagrams exactly when the generator's rule says so; and the arrows out of each box of a process
//! are its row of `policies`. Left out of the published package: it
//! names the example domains of this repository.

use std::path::{Path, PathBuf};
use std::process::Command;

use trustbelt_dsl::document::file_of;
use trustbelt_dsl::document::model::{Block, Decision, Model, Then};
use trustbelt_dsl::document::process::{Kind, Node, processes};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

const DOMAINS: [(&str, &str); 5] = [
    ("shop-domain", "example/shop/domain"),
    ("grammar-domain", "example/grammar/domain"),
    ("lender-domain", "example/lender/domain"),
    ("ordering-domain", "example/pair/ordering"),
    ("billing-domain", "example/pair/billing"),
];

/// The longest line of a label, as the generator states it.
const LINE: usize = 25;

/// The most arrows between states an aggregate's diagram draws in one, as the generator states
/// it: above it, and when some arrow goes into an end, the diagram is drawn in two, how the
/// aggregate moves (the start, and each arrow into a state that is not an end), then how it ends
/// (each arrow into an end, and the ends), left to right.
const SPLIT: usize = 10;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// `trustbelt document -p <crate>`: each file it printed, under the line that names it (`==>
/// DOMAIN/order.md <==`), as `(path, text)`.
fn pages(package: &str) -> Result<Vec<(String, String)>> {
    let printed = printed(package)?;
    let mut out: Vec<(String, String)> = Vec::new();
    for line in printed.split_inclusive('\n') {
        if let Some(path) = line
            .strip_prefix("==> ")
            .and_then(|rest| rest.trim_end().strip_suffix(" <=="))
        {
            // The blank line that parts one file from the next is no line of either.
            if let Some((_, text)) = out.last_mut() {
                text.pop();
            }
            out.push((path.to_string(), String::new()));
        } else {
            let (_, text) = out
                .last_mut()
                .ok_or("the print does not start with a file")?;
            text.push_str(line);
        }
    }
    Ok(out)
}

/// The anchors GitHub gives the headings of a file: each heading's text written small, every
/// character but a letter, a digit, `-`, `_` and a space left out, each space a `-`, and a
/// heading met again given `-1`, `-2`, .. after it. Written here apart from the generator.
fn anchors(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut fenced = false;
    for line in text.lines() {
        if line.starts_with("```") {
            fenced = !fenced;
        }
        if fenced || !line.starts_with('#') {
            continue;
        }
        let heading = line.trim_start_matches('#').trim();
        let slug: String = heading
            .to_lowercase()
            .chars()
            .filter(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | ' '))
            .map(|c| if c == ' ' { '-' } else { c })
            .collect();
        let seen = out
            .iter()
            .filter(|a| {
                **a == slug
                    || a.strip_prefix(&format!("{slug}-"))
                        .is_some_and(|n| n.parse::<usize>().is_ok())
            })
            .count();
        out.push(if seen == 0 {
            slug
        } else {
            format!("{slug}-{seen}")
        });
    }
    out
}

/// Every link of a file, `[text](target)`, as its target.
fn links(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find("](") {
        let after = &rest[at + 2..];
        let Some(end) = after.find(')') else { break };
        out.push(after[..end].to_string());
        rest = &after[end..];
    }
    out
}

/// What is wrong with the links of a document: each must lead to one of its files, relative to
/// the file it stands in, and to a heading there, or to the document of another crate (a crate
/// of shared values the context depends on) that stands in the repository, `dir` being the
/// crate's directory.
fn link_problems(pages: &[(String, String)], dir: &str) -> Vec<String> {
    let crate_dir = dir;
    let mut problems = Vec::new();
    for (path, text) in pages {
        let dir = Path::new(path).parent().unwrap_or(Path::new(""));
        for target in links(text) {
            let (file, anchor) = target.split_once('#').unwrap_or((&target, ""));
            let mut resolved = PathBuf::new();
            let joined = if file.is_empty() {
                PathBuf::from(path)
            } else {
                dir.join(file)
            };
            for part in joined.components() {
                match part {
                    std::path::Component::ParentDir => {
                        resolved.pop();
                    }
                    other => resolved.push(other),
                }
            }
            let resolved = resolved.to_string_lossy().to_string();
            let elsewhere = repository().join(crate_dir).join(dir).join(file);
            match pages.iter().find(|(p, _)| *p == resolved) {
                None if file.starts_with("../") && file.ends_with("/DOMAIN.md") => {
                    match std::fs::read_to_string(&elsewhere) {
                        Ok(linked)
                            if anchor.is_empty()
                                || anchors(&linked).iter().any(|a| a == anchor) => {}
                        Ok(_) => problems.push(format!(
                            "{path}: `{target}` leads to no heading of {}",
                            elsewhere.display()
                        )),
                        Err(_) => problems.push(format!(
                            "{path}: `{target}` leads to no document of another crate"
                        )),
                    }
                }
                None => problems.push(format!(
                    "{path}: `{target}` leads to no file of the document"
                )),
                Some((_, linked)) => {
                    if !anchor.is_empty() && !anchors(linked).iter().any(|a| a == anchor) {
                        problems.push(format!(
                            "{path}: `{target}` leads to no heading of {resolved}"
                        ));
                    }
                }
            }
        }
    }
    problems
}

/// `trustbelt document -p <crate>`: what it printed.
fn printed(package: &str) -> Result<String> {
    let output = Command::new(env!("CARGO_BIN_EXE_trustbelt"))
        .current_dir(repository())
        .args(["document", "-p", package])
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "document -p {package} failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    Ok(String::from_utf8(output.stdout)?)
}

/// The Mermaid blocks of a document, in order.
fn diagrams(document: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut current: Option<Vec<&str>> = None;
    for line in document.lines() {
        match current.as_mut() {
            None if line == "```mermaid" => current = Some(Vec::new()),
            None => {}
            Some(lines) if line == "```" => {
                out.push(lines.join("\n"));
                current = None;
            }
            Some(lines) => lines.push(line),
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------
// The checker: the Mermaid forms the generator may emit, and nothing else.
// ---------------------------------------------------------------------------------------------

fn is_id(text: &str) -> bool {
    !text.is_empty()
        && text.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && text.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
}

/// The problems of one label: each line within the limit, and no character that Mermaid reads
/// as syntax. `quoted` labels stand in double quotes; the others stand after the `:` of a state
/// diagram's arrow, where a colon, a bracket or a quote breaks the line.
fn label_problems(label: &str, quoted: bool) -> Vec<String> {
    let mut problems = Vec::new();
    for line in label.split("<br/>") {
        if line.chars().count() > LINE {
            problems.push(format!("the label line \"{line}\" is longer than {LINE}"));
        }
        for c in line.chars() {
            let bad = match c {
                '#' | ';' | '"' | '<' | '>' | '|' | '\n' => true,
                '[' | ']' | '(' | ')' | '{' | '}' | ':' => !quoted,
                _ => false,
            };
            if bad {
                problems.push(format!("the label line \"{line}\" holds `{c}`"));
            }
        }
    }
    problems
}

/// A quoted label: `"text"`, and the text.
fn quoted(text: &str) -> Option<&str> {
    text.strip_prefix('"')?.strip_suffix('"')
}

/// What one line of a flowchart declares: a node with its shape and label, or an arrow.
enum Flow<'a> {
    Node(&'a str, &'static str, &'a str),
    Arrow(&'a str, &'a str, Option<&'a str>),
}

fn flow_line(line: &str) -> Option<Flow<'_>> {
    let body = line.strip_prefix("    ")?;
    for arrow in [" -->", " ==>", " -.->"] {
        if let Some(at) = body.find(arrow) {
            let from = &body[..at];
            let rest = body[at + arrow.len()..].strip_prefix(|c| c == ' ' || c == '|')?;
            if body[at + arrow.len()..].starts_with('|') {
                let end = rest.find("| ")?;
                let label = quoted(&rest[..end])?;
                let to = &rest[end + 2..];
                return (is_id(from) && is_id(to)).then_some(Flow::Arrow(from, to, Some(label)));
            }
            if arrow != " -->" {
                return None;
            }
            return (is_id(from) && is_id(rest)).then_some(Flow::Arrow(from, rest, None));
        }
    }
    let at = body.find(['(', '[', '{'])?;
    let (id, shape) = body.split_at(at);
    let forms: [(&str, &str, &'static str); 4] = [
        ("([", "])", "rounded"),
        ("{{", "}}", "hexagon"),
        ("[/", "/]", "slanted"),
        ("[", "]", "box"),
    ];
    for (open, close, name) in forms {
        if let Some(inner) = shape.strip_prefix(open).and_then(|s| s.strip_suffix(close)) {
            let label = quoted(inner)?;
            return is_id(id).then_some(Flow::Node(id, name, label));
        }
    }
    None
}

/// What one line of a state diagram declares: a state of the aggregate, or an arrow.
enum StateLine<'a> {
    State(&'a str, &'a str),
    Arrow(&'a str, &'a str, Option<&'a str>),
}

fn state_line(line: &str) -> Option<StateLine<'_>> {
    let body = line.strip_prefix("    ")?;
    if let Some(rest) = body.strip_prefix("state ") {
        let (label, id) = rest.split_once(" as ")?;
        return is_id(id).then_some(StateLine::State(id, quoted(label)?));
    }
    let (arrow, label) = match body.split_once(" : ") {
        Some((arrow, label)) => (arrow, Some(label)),
        None => (body, None),
    };
    let (from, to) = arrow.split_once(" --> ")?;
    let known = |end: &str| end == "[*]" || is_id(end);
    (known(from) && known(to) && !(from == "[*]" && to == "[*]"))
        .then_some(StateLine::Arrow(from, to, label))
}

/// Every problem of one Mermaid block: a form the generator never emits, a label it would never
/// write, an identifier used for two things, an arrow to a node never declared.
fn check(block: &str) -> Vec<String> {
    let mut problems = Vec::new();
    let mut lines = block.lines();
    let first = lines.next().unwrap_or_default();
    let mut declared: Vec<(String, String)> = Vec::new();
    let mut arrows: Vec<(String, String)> = Vec::new();
    match first {
        "flowchart TB" | "flowchart LR" => {
            for line in lines {
                match flow_line(line) {
                    Some(Flow::Node(id, shape, label)) => {
                        if declared.iter().any(|(d, _)| d == id) {
                            problems.push(format!("`{id}` is declared twice"));
                        }
                        declared.push((id.to_string(), shape.to_string()));
                        problems.extend(label_problems(label, true));
                    }
                    Some(Flow::Arrow(from, to, label)) => {
                        arrows.push((from.to_string(), to.to_string()));
                        if let Some(label) = label {
                            problems.extend(label_problems(label, true));
                        }
                    }
                    None => problems.push(format!("a line of no allowed form: `{line}`")),
                }
            }
        }
        "stateDiagram-v2" => {
            if !matches!(lines.next(), Some("    direction TB" | "    direction LR")) {
                problems.push(
                    "a state diagram does not go on with `direction TB` or `direction LR`"
                        .to_string(),
                );
            }
            for line in lines {
                match state_line(line) {
                    Some(StateLine::State(id, label)) => {
                        if declared.iter().any(|(d, _)| d == id) {
                            problems.push(format!("`{id}` is declared twice"));
                        }
                        declared.push((id.to_string(), "state".to_string()));
                        problems.extend(label_problems(label, true));
                    }
                    Some(StateLine::Arrow(from, to, label)) => {
                        for end in [from, to] {
                            if end != "[*]" {
                                arrows.push((end.to_string(), end.to_string()));
                            }
                        }
                        match (from, to, label) {
                            ("[*]", _, None) => {
                                problems.push(format!("the start has no label: `{line}`"))
                            }
                            (_, "[*]", Some(_)) => {
                                problems.push(format!("the end has a label: `{line}`"))
                            }
                            (_, _, Some(label)) => problems.extend(label_problems(label, false)),
                            (_, _, None) => {}
                        }
                    }
                    None => problems.push(format!("a line of no allowed form: `{line}`")),
                }
            }
        }
        other => problems.push(format!("a diagram of no allowed kind: `{other}`")),
    }
    for (from, to) in &arrows {
        for end in [from, to] {
            if !declared.iter().any(|(d, _)| d == end) {
                problems.push(format!("an arrow names `{end}`, which is not declared"));
            }
        }
    }
    problems
}

#[test]
fn the_checker_refuses_what_the_generator_must_never_emit() {
    let bad = [
        "sequenceDiagram\n    a->>b: hi",
        "flowchart TB\n    a[Open: now]",
        "flowchart TB\n    a[\"x\"]\n    a[\"y\"]",
        "flowchart TB\n    a[\"x\"]\n    a --> b",
        "flowchart TB\n    a[\"a line that is longer than twenty-five\"]",
        "flowchart TB\n    a[\"x #35; y\"]",
        "stateDiagram-v2\n    direction TB\n    state \"A\" as a\n    a --> a : Record: payment",
        "stateDiagram-v2\n    direction TB\n    state \"A\" as a\n    a --> a : Record (payment)",
        "stateDiagram-v2\n    direction BT\n    state \"A\" as a",
        "flowchart TB\n    subgraph x",
        "flowchart TB\n    a[\"x\"] --> b[\"y\"]",
    ];
    for block in bad {
        assert!(!check(block).is_empty(), "accepted: {block}");
    }
    let good = "flowchart LR\n    a_X([\"X sends<br/>Y\"])\n    o_1_Y[\"Y<br/>Z becomes W\"]\n    \
                a_X --> o_1_Y\n    o_1_Y -.->|\"asks outside\"| a_X";
    assert_eq!(check(good), Vec::<String>::new());
}

// ---------------------------------------------------------------------------------------------
// The model, read by the frame's parser, for the counts.
// ---------------------------------------------------------------------------------------------

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::io::Result<_>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn model_of(package: &str, dir: &str) -> Result<Model> {
    let mut files = Vec::new();
    rust_files(&repository().join(dir).join("src"), &mut files)?;
    let mut blocks = Vec::new();
    for path in files {
        let text = std::fs::read_to_string(&path)?;
        let file = verus_syn::parse_file(&text)?;
        for item in file.items {
            if let verus_syn::Item::Macro(call) = item {
                let Some(last) = call.mac.path.segments.last() else {
                    continue;
                };
                let name = last.ident.to_string();
                if [
                    "value_objects",
                    "aggregate",
                    "command",
                    "bounded_context",
                    "scenario",
                ]
                .contains(&name.as_str())
                {
                    blocks.push(Block {
                        macro_name: name,
                        tokens: call.mac.tokens,
                        at: path.display().to_string(),
                    });
                }
            }
        }
    }
    // The model of the blocks alone: the diagrams and their arrows read no helper formula.
    trustbelt_dsl::document::model(
        package,
        &blocks,
        &trustbelt_dsl::document::ByHand::default(),
    )?
    .ok_or_else(|| format!("{package} has no bounded context").into())
}

/// A name as words, as the document writes it.
fn words(name: &str) -> String {
    let mut out = String::new();
    for (at, c) in name.chars().enumerate() {
        if c.is_uppercase() && at > 0 {
            out.push(' ');
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

fn holds_nothing(decision: &Decision) -> bool {
    match decision {
        Decision::If {
            then, otherwise, ..
        } => holds_nothing(then) || holds_nothing(otherwise),
        Decision::Match { arms, .. } => arms.iter().any(|(_, d)| holds_nothing(d)),
        Decision::Nothing => true,
        Decision::Event { .. } | Decision::Reject { .. } => false,
    }
}

/// Whether the decision of `command` can be nothing where it is decided: in every state, or for
/// a command that creates, in its aggregate's initial state alone, since the frame rejects it
/// wherever an aggregate already stands under its key.
fn can_be_nothing(model: &Model, command: &trustbelt_dsl::document::model::Command) -> bool {
    let initial = model
        .routed(&command.name)
        .filter(|routed| routed.creates)
        .and_then(|_| model.aggregate(&command.aggregate))
        .map(|aggregate| aggregate.initial.state.clone());
    command.decide.iter().any(|arm| {
        holds_nothing(&arm.decision)
            && initial
                .as_ref()
                .is_none_or(|initial| arm.states.iter().any(|p| p.state == *initial))
    })
}

/// The arrows out of the box of an event, by their labels, as its row of `policies` says them:
/// one `asks outside` for each `outside`; one `later: X` for each `later X`; for `now X` and
/// `attempt X`, one arrow to each event of X's command, one to the box where nothing happens if X's
/// decision can be nothing where it is decided, and one to the hexagon of X's rejections if it has
/// errors; what an `each` issues as the same, its label read "for each".
fn expected_arrows(model: &Model, command: &str, event: &str) -> Vec<String> {
    let command = model.command(command).expect("a command of the model");
    let row = model.row(command, event).expect("a row of policies");
    let mut out = Vec::new();
    for then in &row.thens {
        let each = matches!(then, Then::Each { .. });
        let labelled = |label: String| {
            if !each {
                label
            } else if let Some(routed) = label.strip_prefix("at once: ") {
                format!("for each: {routed}")
            } else {
                format!("for each, {label}")
            }
        };
        match then.inner() {
            Then::Outside { .. } => out.push(labelled("asks outside".to_string())),
            Then::Later { routed, .. } => out.push(labelled(format!("later: {}", words(routed)))),
            Then::Now { routed, .. } | Then::Attempt { routed, .. } => {
                let label = match then.inner() {
                    Then::Now { .. } => format!("at once: {}", words(routed)),
                    Then::Attempt { .. }
                    | Then::Outside { .. }
                    | Then::Later { .. }
                    | Then::Each { .. } => format!("attempted: {}", words(routed)),
                };
                let issued = model
                    .command(routed)
                    .expect("the block of an issued command");
                let nothing = can_be_nothing(model, issued);
                // A command carried out at once is never rejected there: the frame proves of
                // every chain that nothing after its first step rejects it, so only an attempt
                // draws its errors.
                let rejected = matches!(then.inner(), Then::Attempt { .. })
                    && issued.errors.as_ref().is_some_and(|o| !o.is_empty());
                let count = issued.events.len() + usize::from(nothing) + usize::from(rejected);
                out.extend(std::iter::repeat_n(labelled(label), count));
            }
            Then::Each { .. } => {}
        }
    }
    out
}

/// The labels of the arrows out of a node of a flowchart, in order (`None` for an arrow without
/// one).
fn arrows_from(block: &str, id: &str) -> Vec<Option<String>> {
    block
        .lines()
        .filter_map(flow_line)
        .filter_map(|flow| match flow {
            Flow::Arrow(from, _, label) if from == id => Some(label.map(str::to_string)),
            Flow::Arrow(..) | Flow::Node(..) => None,
        })
        .collect()
}

/// Checks every event box of a tree against its row of `policies`; returns how many it checked.
fn check_tree(model: &Model, block: &str, nodes: &[Node], path: &str) -> usize {
    let mut checked = 0;
    for (index, node) in nodes.iter().enumerate() {
        let here = if path.is_empty() {
            format!("{}", index + 1)
        } else {
            format!("{path}_{}", index + 1)
        };
        if let Kind::Event { command, event, .. } = &node.kind {
            let id = format!("o_{here}_{event}");
            let found: Vec<String> = arrows_from(block, &id).into_iter().flatten().collect();
            assert_eq!(
                found,
                expected_arrows(model, command, event),
                "the arrows out of `{id}` are not the row of `policies` of {command}::{event}"
            );
            checked += 1;
        }
        checked += check_tree(model, block, &node.children, &here);
    }
    checked
}

#[test]
fn every_diagram_is_a_form_the_generator_may_emit_and_matches_the_blocks() -> Result<()> {
    let mut report = Vec::new();
    for (package, dir) in DOMAINS {
        let document = pages(package)?;
        assert_eq!(
            document,
            pages(package)?,
            "{package}: the same blocks gave other bytes"
        );
        // The files of the document are those in the repository, and `DOMAIN/` holds no other.
        let model = model_of(package, dir)?;
        let mut expected = vec!["DOMAIN.md".to_string()];
        expected.extend(
            model
                .aggregates
                .iter()
                .map(|a| format!("DOMAIN/{}", file_of(&a.name))),
        );
        let paths: Vec<String> = document.iter().map(|(path, _)| path.clone()).collect();
        assert_eq!(
            paths, expected,
            "{package}: an index, then a file for each aggregate"
        );
        for (path, text) in &document {
            let committed = std::fs::read_to_string(repository().join(dir).join(path))?;
            assert_eq!(*text, committed, "{package}: {path} is not current");
        }
        let mut on_disk: Vec<String> = std::fs::read_dir(repository().join(dir).join("DOMAIN"))?
            .map(|entry| entry.map(|e| format!("DOMAIN/{}", e.file_name().to_string_lossy())))
            .collect::<std::result::Result<_, _>>()?;
        on_disk.sort();
        let mut of_aggregates = expected[1..].to_vec();
        of_aggregates.sort();
        assert_eq!(
            on_disk, of_aggregates,
            "{package}: DOMAIN/ holds a file of no aggregate"
        );
        let problems = link_problems(&document, dir);
        assert!(problems.is_empty(), "{package}: {problems:#?}");

        let index = diagrams(&document[0].1);
        assert_eq!(
            index.len(),
            1,
            "{package}: the index draws the whole bounded context alone"
        );
        let mut all = index.clone();
        let processes = processes(&model)?;
        // Each aggregate: its file draws its state diagram, then the tree of each external
        // command sent to it, in the order of `processes`; the lines of events in the labels of
        // the state diagram are the arrows `events` declares.
        let mut event_lines = 0;
        let mut declared = 0;
        let mut boxes = 0;
        let mut trees = 0;
        for (aggregate, (path, text)) in model.aggregates.iter().zip(&document[1..]) {
            let blocks = diagrams(text);
            all.extend(blocks.iter().cloned());
            let mine: Vec<_> = processes
                .iter()
                .filter(|p| {
                    model.command(&p.routed).map(|c| c.aggregate.as_str())
                        == Some(aggregate.name.as_str())
                })
                .collect();
            // Its state diagram, in one or in two: two exactly when it draws more than `SPLIT`
            // arrows between states and some go into an end.
            let pictured: Vec<&String> = blocks
                .iter()
                .take_while(|b| b.starts_with("stateDiagram-v2"))
                .collect();
            assert_eq!(
                blocks.len(),
                pictured.len() + mine.len(),
                "{package}: {path} draws its aggregate, and one tree for each external command \
                 sent to it"
            );
            trees += mine.len();
            let commands: Vec<_> = model
                .commands
                .iter()
                .filter(|c| c.aggregate == aggregate.name)
                .collect();
            let ends: Vec<String> = aggregate
                .terminal
                .iter()
                .flatten()
                .map(|p| format!("p_{}", p.state))
                .collect();
            let drawn: Vec<Vec<(String, String)>> = pictured
                .iter()
                .map(|block| {
                    block
                        .lines()
                        .filter_map(state_line)
                        .filter_map(|line| match line {
                            StateLine::Arrow(from, to, Some(_)) if from != "[*]" => {
                                Some((from.to_string(), to.to_string()))
                            }
                            StateLine::Arrow(..) | StateLine::State(..) => None,
                        })
                        .collect()
                })
                .collect();
            let between: usize = drawn.iter().map(Vec::len).sum();
            let into_end = |(_, to): &(String, String)| ends.contains(to);
            let split = between > SPLIT && drawn.iter().flatten().any(into_end);
            let started = |block: &str| block.lines().any(|l| l.starts_with("    [*] --> "));
            let ended = |block: &str| {
                ends.iter()
                    .all(|end| block.lines().any(|l| l == format!("    {end} --> [*]")))
            };
            if split {
                assert_eq!(
                    pictured.len(),
                    2,
                    "{package}: {path} draws {between} arrows between states in one diagram"
                );
                assert!(
                    pictured[0].starts_with("stateDiagram-v2\n    direction TB")
                        && started(pictured[0])
                        && !drawn[0].iter().any(into_end),
                    "{package}: {path}: the first of two draws the start and no arrow into an end"
                );
                assert!(
                    pictured[1].starts_with("stateDiagram-v2\n    direction LR")
                        && !started(pictured[1])
                        && ended(pictured[1])
                        && drawn[1].iter().all(into_end),
                    "{package}: {path}: the second of two draws, left to right, the arrows into \
                     an end and the ends, and nothing else"
                );
            } else {
                assert_eq!(
                    pictured.len(),
                    1,
                    "{package}: {path} draws {between} arrows between states in two diagrams"
                );
                assert!(
                    pictured[0].starts_with("stateDiagram-v2\n    direction TB")
                        && started(pictured[0])
                        && ended(pictured[0]),
                    "{package}: {path}: one diagram, top to bottom, with the start and the ends"
                );
            }
            report.push(format!(
                "  {}: {between} arrows between states, in {} diagram{}",
                aggregate.name,
                pictured.len(),
                if split { "s" } else { "" }
            ));
            let mut lines = 0;
            for state in pictured
                .iter()
                .flat_map(|block| block.lines())
                .filter_map(state_line)
            {
                let StateLine::Arrow(from, to, Some(label)) = state else {
                    continue;
                };
                if from == "[*]" {
                    continue;
                }
                // The label, its wrapped lines joined again: the command, then each event of
                // it whose arrow goes from `from` to `to`.
                let (from, to) = (from.trim_start_matches("p_"), to.trim_start_matches("p_"));
                let joined = label.replace("<br/>", " ");
                let found = commands.iter().find_map(|command| {
                    let events: Vec<String> = command
                        .events
                        .iter()
                        .flat_map(|o| {
                            o.arrows
                                .iter()
                                .filter(|a| a.from.state == from && a.to.state == to)
                                .map(|_| words(&o.name))
                        })
                        .collect();
                    let expected = format!("{} {}", words(&command.name), events.join(" "));
                    (!events.is_empty() && expected == joined).then_some(events.len())
                });
                match found {
                    Some(count) => lines += count,
                    None => panic!("{package}: no command draws `{label}` from {from} to {to}"),
                }
            }
            let arrows: usize = commands
                .iter()
                .flat_map(|c| c.events.iter())
                .map(|o| o.arrows.len())
                .sum();
            assert_eq!(lines, arrows, "{package}: {}", aggregate.name);
            event_lines += lines;
            declared += arrows;
            // Each process: its root sends to one box for each event, the box of nothing and
            // the hexagon of rejections; each event box's arrows are its row of `policies`.
            for (process, block) in mine.into_iter().zip(&blocks[pictured.len()..]) {
                let command = model
                    .command(&process.routed)
                    .expect("the block of an external command");
                let nothing = can_be_nothing(&model, command);
                let rejected = command.errors.as_ref().is_some_and(|o| !o.is_empty());
                let root = arrows_from(block, &format!("a_{}", process.routed));
                assert_eq!(
                    root.len(),
                    command.events.len() + usize::from(nothing) + usize::from(rejected),
                    "{package}: the root of {}",
                    process.routed
                );
                assert!(root.iter().all(Option::is_none));
                boxes += check_tree(&model, block, &process.children, "");
                report.push(format!(
                    "  {}: {} ends, {} arrows on its longest path, widest row {} boxes, drawn {}",
                    process.routed,
                    process.ends(),
                    process.longest(),
                    process.rows().into_iter().max().unwrap_or(0),
                    process.direction()
                ));
            }
        }
        assert_eq!(
            trees,
            processes.len(),
            "{package}: a tree for each external command"
        );
        for block in &all {
            let problems = check(block);
            assert!(problems.is_empty(), "{package}: {problems:#?}\n{block}");
        }
        report.push(format!(
            "{package}: {} files, {} diagrams; {event_lines} event lines in state diagrams for \
             {declared} arrows declared; {boxes} event boxes checked against `policies`",
            document.len(),
            all.len()
        ));
    }
    println!("{}", report.join("\n"));
    Ok(())
}
