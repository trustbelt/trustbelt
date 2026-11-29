//! The document, written from the model: Markdown with Mermaid diagrams, in a fixed order. Every
//! word is a name turned into words, a doc comment as written, the author's text in code type, or
//! a fixed sentence of this file.

use super::mermaid::{Form, Line, Quoting, Shape, fenced, id, label};
use super::model::{
    Aggregate, Command, Decision, Ending, Helper, Model, Pattern, Read, Refusal, Routed, SentBy,
    Start, StateValue, Then, ValueKind, Values, Wait, state_written,
};
use super::process::{Edge, Kind, Node, Process, Rejected, processes};
use super::text::{listed, small_words, words};

/// The index of the document, in the crate's directory.
pub const INDEX: &str = "DOMAIN.md";

/// The directory beside the index that holds the file of each aggregate.
pub const DIRECTORY: &str = "DOMAIN";

/// The heading of the index's section of the helper formulas, which an aggregate's file links to.
const HELPERS: &str = "The helper formulas";

/// The heading of the index's section of the invariants.
const INVARIANTS: &str = "The invariants of the bounded context";

/// One file of the document: where it stands from the crate's directory (`DOMAIN.md`, or
/// `DOMAIN/order.md`), and its text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Page {
    pub path: String,
    pub text: String,
}

/// The name of an aggregate's file in `DOMAIN/`: its name in small words joined by `_`, as Rust
/// names the module of it: `Order` is `order.md`, `LoanApplication` is `loan_application.md`.
pub fn file_of(aggregate: &str) -> String {
    format!("{}.md", small_words(aggregate).replace(' ', "_"))
}

/// The anchor GitHub gives a heading: its text written small, every character but a letter, a
/// digit, `-`, `_` and a space left out, and each space a `-`.
pub fn slug(heading: &str) -> String {
    heading
        .trim()
        .to_lowercase()
        .chars()
        .filter(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | ' '))
        .map(|c| if c == ' ' { '-' } else { c })
        .collect()
}

/// The most arrows between states an aggregate's diagram draws in one; above it, and when some
/// arrow goes into an end, it is drawn in two, and the document says so above them.
pub const SPLIT: usize = 10;

/// The states of an aggregate a state diagram declares, in the order written: those `kept`.
fn states_of(
    model: &Model,
    aggregate: &Aggregate,
    kept: impl Fn(&str) -> bool,
) -> Result<Vec<Form>, Refusal> {
    let mut out = Vec::new();
    for state in aggregate.states.iter().filter(|s| kept(&s.name)) {
        out.push(Form::State {
            id: id("p", &state.name),
            label: safe(model, &[words(&state.name)], Quoting::Quoted)?,
        });
    }
    Ok(out)
}

/// The arrow of a state diagram from one state to another, its label made safe.
fn transition((from, to, label): &(String, String, String)) -> Form {
    Form::Transition {
        from: id("p", from),
        to: id("p", to),
        label: label.clone(),
    }
}

/// A text for a cell of a table: a `|` would end the cell.
fn cell(text: &str) -> String {
    text.replace('|', "\\|")
}

/// The author's text, in code type, for a cell of a table.
fn code(text: &str) -> String {
    format!("`{}`", cell(text))
}

/// Who may send a command, in words: "anyone", or each actor, with the value it must carry
/// ("Buyer who is `command.buyer` or Payment provider").
fn senders(sent_by: &SentBy) -> String {
    match sent_by {
        SentBy::Anyone => {
            "anyone, every actor, those declared later included (`sent by anyone`)".to_string()
        }
        SentBy::Listed(listed_senders) => {
            let said: Vec<String> = listed_senders
                .iter()
                .map(|sender| match &sender.carries {
                    Some(value) => format!("{} who is {}", words(&sender.actor), code(value)),
                    None => words(&sender.actor),
                })
                .collect();
            listed(&said, "or")
        }
    }
}

fn refusal(model: &Model, message: String) -> Refusal {
    Refusal {
        block: format!(
            "`bounded_context!` {} at {}",
            model.context.name, model.context.at
        ),
        message,
    }
}

/// A label, made safe; a refusal names the bounded context, whose diagram it is.
fn safe(model: &Model, lines: &[String], quoting: Quoting) -> Result<String, Refusal> {
    label(lines, quoting).map_err(|message| refusal(model, message))
}

fn state_words(pattern: &Pattern) -> String {
    match &pattern.binding {
        Some(binding) if binding != "_" => format!("{} (`{binding}`)", words(&pattern.state)),
        Some(_) | None => words(&pattern.state),
    }
}

/// The states of a row of several, as written and in words: "Paid or Closed", with the name the
/// row binds in each written once, "Awaiting kyc or Scoring (`before`)".
fn states_words(states: &[Pattern]) -> String {
    let names: Vec<String> = states.iter().map(|p| words(&p.state)).collect();
    match states.first().and_then(|p| p.binding.as_deref()) {
        Some(binding) if binding != "_" && states.len() > 1 => {
            format!("{} (`{binding}`)", listed(&names, "or"))
        }
        Some(_) | None if states.len() > 1 => listed(&names, "or"),
        Some(_) | None => states.iter().map(state_words).collect(),
    }
}

/// The state an arrow leads to, with what it holds as written: "Open, with `attempts: ..`".
fn goes_to(to: &StateValue) -> String {
    match &to.fields {
        Some(fields) if !fields.is_empty() => {
            let written: Vec<String> = fields
                .iter()
                .map(|(field, value)| {
                    if field == value {
                        field.clone()
                    } else {
                        format!("{field}: {value}")
                    }
                })
                .collect();
            format!("{}, with {}", words(&to.state), code(&written.join(", ")))
        }
        Some(_) | None => words(&to.state),
    }
}

/// The policy of an event, as its row of `policies` says it.
fn thens(row_binds: &Option<String>, thens: &[Then]) -> String {
    if thens.is_empty() {
        return "nothing".to_string();
    }
    fn said(then: &Then) -> String {
        match then {
            Then::Now { written, .. } => format!("at once: {}", code(written)),
            Then::Attempt { written, .. } => format!("attempted: {}", code(written)),
            Then::Outside { written, .. } => format!("outside: {}", code(written)),
            Then::Later {
                written, because, ..
            } => format!("later: {}, because {}", code(written), small_words(because)),
            Then::Each { list, binds, item } => {
                format!(
                    "for each of {}, {}, {}",
                    code(list),
                    code(binds),
                    said(item)
                )
            }
        }
    }
    let said: Vec<String> = thens.iter().map(said).collect();
    // A row that binds nothing of its event (`{ .. }`) reads nothing worth saying.
    match row_binds {
        Some(binds) if binds.split_whitespace().collect::<String>() != "{..}" => {
            format!("reading {}: {}", code(binds), said.join("; "))
        }
        Some(_) | None => said.join("; "),
    }
}

/// How an edge of a process is drawn: its line, and its label; one for each element of a list
/// reads "for each" before what it issues.
fn edge_drawn(edge: &Edge) -> (Line, Option<String>) {
    match edge {
        Edge::Decided => (Line::Solid, None),
        Edge::Now(routed) => (Line::Thick, Some(format!("at once: {}", words(routed)))),
        Edge::Attempt(routed) => (Line::Thick, Some(format!("attempted: {}", words(routed)))),
        Edge::Outside => (Line::Dotted, Some("asks outside".to_string())),
        Edge::Later(routed) => (Line::Dotted, Some(format!("later: {}", words(routed)))),
        Edge::Each(inner, _) => match inner.as_ref() {
            Edge::Now(routed) => (Line::Thick, Some(format!("for each: {}", words(routed)))),
            other => {
                let (line, label) = edge_drawn(other);
                (line, label.map(|label| format!("for each, {label}")))
            }
        },
    }
}

/// The rows of a decision: the path to each leaf, written as the tree is ordered, and the leaf.
fn decision_rows<'a>(
    decision: &'a Decision,
    path: &[String],
    as_else: bool,
    out: &mut Vec<(String, &'a Decision)>,
) {
    let joined = |path: &[String]| {
        if path.is_empty() {
            "always".to_string()
        } else {
            path.join(", ")
        }
    };
    match decision {
        Decision::If {
            condition,
            then,
            otherwise,
        } => {
            let head = if as_else {
                format!("else if {}", code(condition))
            } else {
                format!("if {}", code(condition))
            };
            let mut then_path = path.to_vec();
            then_path.push(head);
            decision_rows(then, &then_path, false, out);
            match otherwise.as_ref() {
                Decision::If { .. } => decision_rows(otherwise, path, true, out),
                Decision::Match { .. }
                | Decision::Event { .. }
                | Decision::Nothing
                | Decision::Reject { .. } => {
                    let mut else_path = path.to_vec();
                    else_path.push("otherwise".to_string());
                    decision_rows(otherwise, &else_path, false, out);
                }
            }
        }
        Decision::Match { on, arms } => {
            for (pattern, tree) in arms {
                let mut arm_path = path.to_vec();
                arm_path.push(format!("when {} is {}", code(on), code(pattern)));
                decision_rows(tree, &arm_path, false, out);
            }
        }
        Decision::Event { .. } | Decision::Nothing | Decision::Reject { .. } => {
            out.push((joined(path), decision));
        }
    }
}

struct Writer<'a> {
    model: &'a Model,
    /// The aggregate whose file is written, or `None` for the index.
    page: Option<&'a str>,
    out: String,
}

impl<'a> Writer<'a> {
    fn new(model: &'a Model, page: Option<&'a str>) -> Self {
        Writer {
            model,
            page,
            out: String::new(),
        }
    }

    /// A link from the file written to a heading of the file of an aggregate, or of the index
    /// (`None`).
    fn link(&self, text: &str, file: Option<&str>, heading: &str) -> String {
        let path = match (self.page, file) {
            (None, None) => String::new(),
            (None, Some(aggregate)) => format!("{DIRECTORY}/{}", file_of(aggregate)),
            (Some(_), None) => format!("../{INDEX}"),
            (Some(here), Some(aggregate)) if here == aggregate => String::new(),
            (Some(_), Some(aggregate)) => file_of(aggregate),
        };
        format!("[{text}]({path}#{})", slug(heading))
    }

    /// A link to the section of a command, in the file of the aggregate it changes.
    fn command_link(&self, command: &str) -> String {
        let aggregate = self.model.command(command).map(|c| c.aggregate.as_str());
        self.link(&words(command), aggregate, &words(command))
    }

    fn line(&mut self, text: &str) {
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn blank(&mut self) {
        self.out.push('\n');
    }

    fn heading(&mut self, title: &str) {
        self.line(&format!("## {title}"));
        self.blank();
    }

    fn context_words(&self) -> String {
        small_words(&self.model.context.name)
    }

    fn routed_of(&self, command: &str) -> Option<&Routed> {
        self.model.routed(command)
    }

    fn aggregate_of_table(&self, table: &str) -> Option<&str> {
        self.model
            .context
            .tables
            .iter()
            .find(|t| t.name == table)
            .map(|t| t.aggregate.as_str())
    }

    fn aggregate_of_command(&self, routed: &str) -> Result<&str, Refusal> {
        let found = self
            .model
            .routed(routed)
            .and_then(|a| self.aggregate_of_table(&a.table));
        found.ok_or_else(|| {
            refusal(
                self.model,
                format!("the command `{routed}` changes no table the context holds"),
            )
        })
    }

    /// The head of a file, under its title and doc comment: the index's, which says once where it
    /// comes from and whose text is in code type, or an aggregate's, which links back to the index.
    fn header(&mut self, aggregate: Option<&Aggregate>) {
        let model = self.model;
        let context = &model.context;
        match aggregate {
            None => {
                self.line(&format!("# {}", words(&context.name)));
                self.blank();
                self.line(&format!("*{}*", context.doc));
                self.blank();
                self.line(&format!(
                    "Generated from the blocks of `{}` by `trustbelt document`; do not edit. Text in \
                     code type is the author's, as written.",
                    model.package
                ));
            }
            Some(aggregate) => {
                self.line(&format!("# {}", words(&aggregate.name)));
                self.blank();
                self.line(&format!("*{}*", aggregate.doc));
                self.blank();
                let helpers = if model.helpers.is_empty() {
                    String::new()
                } else {
                    format!(
                        ", which also prints [the helper formulas](../{INDEX}#{}) its conditions call",
                        slug(HELPERS)
                    )
                };
                self.line(&format!(
                    "An aggregate of the bounded context [{}](../{INDEX}){helpers}; generated, do \
                     not edit.",
                    words(&context.name)
                ));
            }
        }
        self.blank();
    }

    fn whole(&mut self) -> Result<(), Refusal> {
        let model = self.model;
        let context = &model.context;
        self.heading("The whole bounded context");
        self.line(&format!(
            "Who sends what, which aggregate it changes, what is carried out at once, and what the \
             {} asks of the outside.",
            self.context_words()
        ));
        self.blank();
        let mut forms = vec![Form::Flowchart("TB")];
        let mut arrows = Vec::new();
        for actor in &context.actors {
            let sends: Vec<&Routed> = context
                .commands
                .iter()
                .filter(|a| a.external && a.sent_by.names(&actor.name))
                .collect();
            if sends.is_empty() {
                continue;
            }
            forms.push(Form::Node {
                id: id("c", &actor.name),
                shape: Shape::Rounded,
                label: safe(model, &[words(&actor.name)], Quoting::Quoted)?,
            });
            for aggregate in &model.aggregates {
                let lines: Vec<String> = sends
                    .iter()
                    .filter(|a| self.aggregate_of_table(&a.table) == Some(aggregate.name.as_str()))
                    .map(|a| words(&a.name))
                    .collect();
                if !lines.is_empty() {
                    arrows.push(Form::Arrow {
                        from: id("c", &actor.name),
                        to: id("s", &aggregate.name),
                        line: Line::Solid,
                        label: Some(safe(model, &lines, Quoting::Quoted)?),
                    });
                }
            }
        }
        for aggregate in &model.aggregates {
            forms.push(Form::Node {
                id: id("s", &aggregate.name),
                shape: Shape::Box,
                label: safe(model, &[words(&aggregate.name)], Quoting::Quoted)?,
            });
        }
        let outside = id("out", &context.name);
        if !context.requests.is_empty() {
            forms.push(Form::Node {
                id: outside.clone(),
                shape: Shape::Rounded,
                label: safe(
                    model,
                    &[format!("Outside the {}", self.context_words())],
                    Quoting::Quoted,
                )?,
            });
        }
        let (mut thick, mut dotted, mut later) = (false, false, false);
        for group in &context.policies {
            let rows = || group.rows.iter().flat_map(|r| r.thens.iter());
            // Carried out at once or attempted: one thick arrow to each aggregate, its commands one
            // to a line.
            let mut at_once: Vec<(String, Vec<String>)> = Vec::new();
            let mut put_off: Vec<(String, Vec<String>)> = Vec::new();
            let mut requests: Vec<String> = Vec::new();
            for then in rows() {
                let each = matches!(then, Then::Each { .. });
                let (into, line) = match then.inner() {
                    Then::Now { routed, .. } if each => {
                        (&mut at_once, format!("for each: {}", words(routed)))
                    }
                    Then::Now { routed, .. } => (&mut at_once, words(routed)),
                    Then::Attempt { routed, .. } if each => (
                        &mut at_once,
                        format!("for each, attempted: {}", words(routed)),
                    ),
                    Then::Attempt { routed, .. } => {
                        (&mut at_once, format!("attempted: {}", words(routed)))
                    }
                    Then::Later { routed, .. } if each => {
                        (&mut put_off, format!("for each, later: {}", words(routed)))
                    }
                    Then::Later { routed, .. } => {
                        (&mut put_off, format!("later: {}", words(routed)))
                    }
                    Then::Outside { request, .. } | Then::Each { list: request, .. } => {
                        let line = words(request);
                        if !requests.contains(&line) {
                            requests.push(line);
                        }
                        continue;
                    }
                };
                let routed = match then.inner() {
                    Then::Now { routed, .. }
                    | Then::Attempt { routed, .. }
                    | Then::Later { routed, .. } => routed,
                    Then::Outside { request, .. } | Then::Each { list: request, .. } => request,
                };
                let target = self.aggregate_of_command(routed)?.to_string();
                match into.iter_mut().find(|(aggregate, _)| *aggregate == target) {
                    Some((_, lines)) => {
                        if !lines.contains(&line) {
                            lines.push(line);
                        }
                    }
                    None => into.push((target, vec![line])),
                }
            }
            for (target, lines) in at_once {
                thick = true;
                arrows.push(Form::Arrow {
                    from: id("s", &group.aggregate),
                    to: id("s", &target),
                    line: Line::Thick,
                    label: Some(safe(model, &lines, Quoting::Quoted)?),
                });
            }
            if !requests.is_empty() {
                dotted = true;
                arrows.push(Form::Arrow {
                    from: id("s", &group.aggregate),
                    to: outside.clone(),
                    line: Line::Dotted,
                    label: Some(safe(model, &requests, Quoting::Quoted)?),
                });
            }
            for (target, lines) in put_off {
                later = true;
                arrows.push(Form::Arrow {
                    from: id("s", &group.aggregate),
                    to: id("s", &target),
                    line: Line::Dotted,
                    label: Some(safe(model, &lines, Quoting::Quoted)?),
                });
            }
        }
        forms.extend(arrows);
        self.out.push_str(&fenced(&forms));
        self.blank();
        // One sentence: each kind of arrow the diagram draws.
        let mut legend = vec!["A solid arrow is a command an actor sends".to_string()];
        if thick {
            legend.push(
                "a thick one, a command carried out at once in the same unit of work \
                 (\"attempted\" where its rejection leaves no trace and the rest goes on)"
                    .to_string(),
            );
        }
        if dotted || later {
            legend.push(
                "a dotted one, a request to the outside or a command put off (\"later\")"
                    .to_string(),
            );
        }
        let legend = format!("{}.", legend.join("; "));
        self.line(&legend);
        self.blank();

        self.line("| Actor | Carries who it is | What it is | Sends |");
        self.line("|---|---|---|---|");
        for actor in &context.actors {
            let sends: Vec<String> = context
                .commands
                .iter()
                .filter(|a| a.external && a.sent_by.names(&actor.name))
                .map(|a| words(&a.name))
                .collect();
            let sends = if sends.is_empty() {
                "nothing".to_string()
            } else {
                sends.join(", ")
            };
            let carries = match actor.carries.first() {
                Some(carried) => code(carried),
                None => "nothing".to_string(),
            };
            self.line(&format!(
                "| {} | {} | {} | {} |",
                words(&actor.name),
                carries,
                cell(&actor.doc),
                sends
            ));
        }
        self.blank();
        if context.actors.iter().any(|actor| !actor.carries.is_empty()) {
            // The first permit of this context that names the value an actor must carry.
            let shown = context
                .commands
                .iter()
                .find_map(|routed| match &routed.sent_by {
                    SentBy::Listed(listed_senders) => listed_senders.iter().find_map(|sender| {
                        sender.carries.as_ref().map(|value| {
                            format!(
                                ": `sent by {}({value})` of {}",
                                sender.actor,
                                words(&routed.name)
                            )
                        })
                    }),
                    SentBy::Anyone => None,
                });
            self.line(&format!(
                "An actor that carries who it is stands for one person or system, which a permit \
                 names{}.",
                shown.unwrap_or_default()
            ));
            self.blank();
        }
        self.line(&format!("What the {} holds:", self.context_words()));
        self.blank();
        self.line("| Field | Holds | Under the key |");
        self.line("|---|---|---|");
        for table in &context.tables {
            let key = match (&table.key, &table.listed_in) {
                (Some(key), Some(list)) => format!(
                    "{}; the keys are listed in {}, in the order their aggregates were created",
                    code(key),
                    code(list)
                ),
                (Some(key), None) => code(key),
                (None, Some(list)) => format!("none; listed in {}", code(list)),
                (None, None) => "none: an aggregate alone".to_string(),
            };
            self.line(&format!(
                "| {} | {} | {} |",
                code(&table.name),
                words(&table.aggregate),
                key
            ));
        }
        self.blank();
        // A table's doc comment, which few write, under the table rather than in a column
        // that is empty in most rows.
        for table in &context.tables {
            if let Some(doc) = &table.doc {
                self.line(&format!("{}: {doc}", code(&table.name)));
                self.blank();
            }
        }
        if context.requests.is_empty() {
            self.line(&format!(
                "The {} asks nothing of the outside (`requests` is empty).",
                self.context_words()
            ));
        } else {
            self.line(&format!(
                "What the {} asks of the outside, and the external commands that answer each \
                 (`requests`). An answer is carried out under the place of its request, and a \
                 command that does not answer the request there is refused.",
                self.context_words()
            ));
            self.blank();
            self.line("| Request | What it asks | Carries | Answered by |");
            self.line("|---|---|---|---|");
            for request in &context.requests {
                let answered_by = if request.answered_by.is_empty() {
                    "nothing".to_string()
                } else {
                    request
                        .answered_by
                        .iter()
                        .map(|a| words(a))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                self.line(&format!(
                    "| {} | {} | {} | {} |",
                    words(&request.name),
                    cell(&request.doc),
                    carries(&request.carries),
                    answered_by
                ));
            }
        }
        self.blank();
        if context.waiting.is_empty() && context.idle.is_empty() {
            self.line(
                "No state waits for anything, and an actor is never told it waits (`waiting: \
                 none`).",
            );
        } else {
            self.line(
                "What each state waits for, and the requests that bring the answer (`waiting`). \
                 The actor of a command is told what the aggregate it was sent to then waits \
                 for, and every event that leaves an aggregate in such a state sends the requests \
                 of its row. Every state but the initial and the terminal ones is named here, \
                 with what it waits for or with nothing; an initial or a terminal state waits for \
                 nothing.",
            );
            self.blank();
            self.line("| While | Waits for | What it means | Carries | Asked by |");
            self.line("|---|---|---|---|---|");
            for wait in &context.waiting {
                let named = self.aggregate_of_table(&wait.table).unwrap_or_default();
                let aggregate = small_words(named);
                // The aggregate as its group of `waiting` names it, `Order(id)`.
                let group = if wait.key.is_empty() {
                    named.to_string()
                } else {
                    format!("{named}({})", wait.key)
                };
                let asked: Vec<String> = wait
                    .asked
                    .iter()
                    .map(|request| {
                        let name = request.split('(').next().unwrap_or(request);
                        format!("{} {}", words(name), code(request))
                    })
                    .collect();
                self.line(&format!(
                    "| the {aggregate} {} is {} | {} {} | {} | {} | {} |",
                    code(&group),
                    states_words(&wait.states),
                    words(&wait.name),
                    code(&wait.told),
                    cell(&wait.doc),
                    carries(&wait.carries),
                    asked.join("; ")
                ));
            }
            for idle in &context.idle {
                let named = self.aggregate_of_table(&idle.table).unwrap_or_default();
                self.line(&format!(
                    "| the {} {} is {} | nothing |  |  |  |",
                    small_words(named),
                    code(&format!("{named}({})", idle.key)),
                    states_words(&idle.states),
                ));
            }
        }
        self.blank();
        Ok(())
    }

    fn aggregate(&mut self, aggregate: &Aggregate) -> Result<(), Refusal> {
        let model = self.model;
        // Each arrow between states, as (from, to, label), in the order of `handles`.
        let mut arrows: Vec<(String, String, String)> = Vec::new();
        for name in &aggregate.commands {
            let command = self.command(name)?;
            // One arrow for each pair of states: the command, then each event between them.
            let mut pairs: Vec<((String, String), Vec<String>)> = Vec::new();
            for event in &command.events {
                for arrow in &event.arrows {
                    let pair = (arrow.from.state.clone(), arrow.to.state.clone());
                    match pairs.iter_mut().find(|(p, _)| *p == pair) {
                        Some((_, lines)) => lines.push(words(&event.name)),
                        None => pairs.push((pair, vec![words(&event.name)])),
                    }
                }
            }
            for ((from, to), events) in pairs {
                let mut lines = vec![words(&command.name)];
                lines.extend(events);
                arrows.push((from, to, safe(model, &lines, Quoting::AfterColon)?));
            }
        }
        let ends: Vec<&str> = aggregate
            .terminal
            .iter()
            .flatten()
            .map(|p| p.state.as_str())
            .collect();
        let start = Form::Start {
            to: id("p", &aggregate.initial.state),
            label: safe(
                model,
                &[format!("a new {}", small_words(&aggregate.name))],
                Quoting::AfterColon,
            )?,
        };
        let into_end = |to: &str| ends.contains(&to);
        if arrows.len() > SPLIT && arrows.iter().any(|(_, to, _)| into_end(to)) {
            self.line("Drawn in two: how it moves, then how it ends.");
            self.blank();
            let moves: Vec<_> = arrows.iter().filter(|(_, to, _)| !into_end(to)).collect();
            let ending: Vec<_> = arrows.iter().filter(|(_, to, _)| into_end(to)).collect();
            let mut forms = vec![Form::StateDiagram("TB")];
            forms.extend(states_of(model, aggregate, |state| {
                state == aggregate.initial.state
                    || moves
                        .iter()
                        .any(|(from, to, _)| from == state || to == state)
            })?);
            forms.push(start);
            forms.extend(moves.iter().map(|arrow| transition(arrow)));
            self.out.push_str(&fenced(&forms));
            self.blank();
            let mut forms = vec![Form::StateDiagram("LR")];
            forms.extend(states_of(model, aggregate, |state| {
                ends.contains(&state)
                    || ending
                        .iter()
                        .any(|(from, to, _)| from == state || to == state)
            })?);
            forms.extend(ending.iter().map(|arrow| transition(arrow)));
            forms.extend(ends.iter().map(|end| Form::End { from: id("p", end) }));
            self.out.push_str(&fenced(&forms));
        } else {
            let all: Vec<_> = arrows.iter().collect();
            let mut forms = vec![Form::StateDiagram("TB")];
            forms.extend(states_of(model, aggregate, |_| true)?);
            forms.push(start);
            forms.extend(all.iter().map(|arrow| transition(arrow)));
            forms.extend(ends.iter().map(|end| Form::End { from: id("p", end) }));
            self.out.push_str(&fenced(&forms));
        }
        self.blank();

        self.line("| State | What it means | Holds | Invariant | A value it refuses |");
        self.line("|---|---|---|---|---|");
        for state in &aggregate.states {
            let mut marks = Vec::new();
            if state.name == aggregate.initial.state {
                marks.push("start");
            }
            if aggregate
                .terminal
                .iter()
                .flatten()
                .any(|p| p.state == state.name)
            {
                marks.push("end");
            }
            let name = if marks.is_empty() {
                words(&state.name)
            } else {
                format!("{} ({})", words(&state.name), marks.join(", "))
            };
            let meaning = match &state.doc {
                Some(doc) => cell(doc),
                None => format!(
                    "The one state of a {}: what it holds is the whole aggregate.",
                    small_words(&aggregate.name)
                ),
            };
            let holds = match &state.holds {
                None => "nothing".to_string(),
                Some(fields) if fields.is_empty() => "nothing".to_string(),
                Some(fields) => fields
                    .iter()
                    .map(|(field, ty)| {
                        let at_first = (state.name == aggregate.initial.state)
                            .then(|| {
                                aggregate
                                    .initial
                                    .fields
                                    .iter()
                                    .flatten()
                                    .find(|(f, _)| f == field)
                            })
                            .flatten();
                        match at_first {
                            Some((_, value)) => {
                                format!(
                                    "{}, at first {}",
                                    code(&format!("{field}: {ty}")),
                                    code(value)
                                )
                            }
                            None => code(&format!("{field}: {ty}")),
                        }
                    })
                    .collect::<Vec<_>>()
                    .join("; "),
            };
            self.line(&format!(
                "| {name} | {meaning} | {holds} | {} | {} |",
                state.invariant.as_deref().map(code).unwrap_or_default(),
                state
                    .refused
                    .as_ref()
                    .map(|refused| code(&state_written(refused)))
                    .unwrap_or_default()
            ));
        }
        self.blank();

        self.heading("Commands");
        self.line(&format!(
            "Each command that changes {} (`handles`): who sends it, its errors, its decision, \
             where each event goes and what its policy issues, and its examples, each of which \
             gives what it names.",
            self.a(&aggregate.name)
        ));
        self.blank();
        for name in &aggregate.commands {
            let command = self.command(name)?;
            self.command_section(command)?;
        }

        self.heading("What never goes back");
        self.line("| From | May become | Only if |");
        self.line("|---|---|---|");
        for transition in &aggregate.transitions {
            // `itself`, as written: each state the row comes from, and no other of them.
            let to: Vec<String> = transition
                .to
                .iter()
                .map(|to| match (to.state.as_str(), to.binding.as_deref()) {
                    ("itself", Some(binding)) if binding != "_" => format!("itself (`{binding}`)"),
                    ("itself", Some(_) | None) => "itself".to_string(),
                    _ => state_words(to),
                })
                .collect();
            self.line(&format!(
                "| {} | {} | {} |",
                states_words(&transition.from),
                to.join(", "),
                transition.keeps.as_deref().map(code).unwrap_or_default()
            ));
        }
        // A terminal state may become only itself, as it is: the row the block writes.
        if let Some(terminal) = aggregate.terminal.as_ref().filter(|t| !t.is_empty()) {
            self.line(&format!(
                "| {} (`terminal`) | itself | every field kept |",
                states_words(terminal)
            ));
        }
        self.blank();

        self.heading("Where it ends");
        match (&aggregate.terminal, &aggregate.steps_left) {
            (Some(terminal), Some(steps_left)) => {
                let terminal: Vec<String> = terminal.iter().map(|p| words(&p.state)).collect();
                self.line(&format!(
                    "Every event lowers the steps left, the most events still to come, and none is \
                     left exactly in the terminal states of {} ({}).",
                    self.a(&aggregate.name),
                    terminal.join(", ")
                ));
                self.blank();
                self.measure(steps_left);
            }
            (None, _) | (Some(_), None) => {
                self.line(&format!(
                    "{} is no process: it has no terminal state and never ends (`terminal: none`).",
                    words(&aggregate.name)
                ));
            }
        }
        self.blank();
        Ok(())
    }

    /// "an order", "a parcel": the aggregate's name in words, with its article. The article is
    /// English grammar on the generated sentence, not a reading of the name.
    fn a(&self, name: &str) -> String {
        let small = small_words(name);
        let article = if small.starts_with(['a', 'e', 'i', 'o', 'u']) {
            "an"
        } else {
            "a"
        };
        format!("{article} {small}")
    }

    fn measure(&mut self, steps_left: &[(Vec<Pattern>, String)]) {
        self.line("| In state | Steps left |");
        self.line("|---|---|");
        for (states, value) in steps_left {
            self.line(&format!("| {} | {} |", states_words(states), code(value)));
        }
    }

    fn command(&self, name: &str) -> Result<&'a Command, Refusal> {
        let model: &'a Model = self.model;
        model
            .command(name)
            .ok_or_else(|| refusal(model, format!("no `command!` is named `{name}`")))
    }

    /// Who sends a command, or what carries it out.
    fn sent_by(&self, command: &Command) -> String {
        let model = self.model;
        let mut said = Vec::new();
        match self.routed_of(&command.name) {
            Some(routed) if routed.external => {
                said.push(format!("Sent by: {}.", senders(&routed.sent_by)));
            }
            Some(_) => {
                said.push(
                    "An internal command, carried out only by the policy of an event.".to_string(),
                );
            }
            None => said.push("No command of the context carries it out.".to_string()),
        }
        let mut issued = Vec::new();
        for group in &model.context.policies {
            for row in &group.rows {
                for then in &row.thens {
                    let how = match then.inner() {
                        Then::Now { routed, .. } if *routed == command.name => {
                            "carried out at once"
                        }
                        Then::Attempt { routed, .. } if *routed == command.name => "attempted",
                        Then::Later { routed, .. } if *routed == command.name => "put off",
                        Then::Now { .. }
                        | Then::Attempt { .. }
                        | Then::Later { .. }
                        | Then::Each { .. }
                        | Then::Outside { .. } => continue,
                    };
                    let how = match then {
                        Then::Each { .. } => format!("{how} for each element of a list"),
                        _ => how.to_string(),
                    };
                    issued.push(format!(
                        "{how} after {} of {}",
                        words(&row.event),
                        self.command_link(&row.command)
                    ));
                }
            }
        }
        if !issued.is_empty() {
            said.push(format!("It is {}.", issued.join("; ")));
        }
        if let Some(routed) = self.routed_of(&command.name) {
            let key = match &routed.key {
                Some((name, ty)) => format!(" under the key {}", code(&format!("{name}: {ty}"))),
                None => String::new(),
            };
            said.push(changes(routed, &key));
        }
        said.join(" ")
    }

    fn command_section(&mut self, command: &Command) -> Result<(), Refusal> {
        self.line(&format!("### {}", words(&command.name)));
        self.blank();
        let fields = if command.fields.is_empty() {
            "Carries nothing.".to_string()
        } else {
            let fields: Vec<String> = command
                .fields
                .iter()
                .map(|f| {
                    // A field `from facts` is not the sender's: the reader is told where it comes
                    // from and what holds it true.
                    let from_facts = f.from_facts.then_some(
                        "from facts: the application reads it from the context, and the fact of \
                         the command holds it true",
                    );
                    let said: Vec<&str> = f.doc.as_deref().into_iter().chain(from_facts).collect();
                    let field = code(&format!("{}: {}", f.name, f.ty));
                    if said.is_empty() {
                        field
                    } else {
                        format!("{field} ({})", said.join("; "))
                    }
                })
                .collect();
            format!("Carries: {}.", fields.join(", "))
        };
        // `errors: none` says the decision never rejects the command; the frame still rejects
        // one on a table with a key where the key is taken, or where nothing stands under it.
        let rejected = if command.errors.is_none() {
            let frame = self.model.routed(&command.name).and_then(|routed| {
                routed.key.as_ref()?;
                let aggregate = self.aggregate_of_table(&routed.table)?;
                Some(if routed.creates {
                    format!(
                        "; the frame rejects it where {} already stands under its key",
                        self.a(aggregate)
                    )
                } else {
                    format!(
                        "; the frame rejects it where no {} stands under its key",
                        small_words(aggregate)
                    )
                })
            });
            format!(
                " Its decision never rejects it (`errors: none`){}.",
                frame.unwrap_or_default()
            )
        } else {
            String::new()
        };
        self.line(&format!(
            "*{}* {} {fields}{rejected}",
            command.doc,
            self.sent_by(command)
        ));
        self.blank();
        if let Some(errors) = &command.errors {
            self.line("| Error | What it means |");
            self.line("|---|---|");
            for error in errors {
                let carries = if error.carries.is_empty() {
                    String::new()
                } else {
                    let fields: Vec<String> = error
                        .carries
                        .iter()
                        .map(|(field, ty)| code(&format!("{field}: {ty}")))
                        .collect();
                    format!(" It carries {}.", fields.join(", "))
                };
                self.line(&format!(
                    "| {} | {}{carries} |",
                    words(&error.name),
                    cell(&error.doc)
                ));
            }
            self.blank();
        }
        self.line("| In state | Decided in this order | Event or error | Goes to | Policy |");
        self.line("|---|---|---|---|---|");
        let mut described: Vec<&str> = Vec::new();
        // Where the row above goes, when it is an arrow, and each arrow shown with the event of
        // its row: an arrow is written out once, then named by the row above or by its event.
        let mut above: Option<String> = None;
        let mut shown: Vec<(String, String)> = Vec::new();
        for arm in &command.decide {
            let mut rows = Vec::new();
            decision_rows(&arm.decision, &[], false, &mut rows);
            for (index, (path, leaf)) in rows.iter().enumerate() {
                let in_state = if index == 0 {
                    states_words(&arm.states)
                } else {
                    String::new()
                };
                let (event, goes, then) = match leaf {
                    Decision::Event { name, gives } => {
                        let Some(declared) = command.events.iter().find(|o| &o.name == name) else {
                            return Err(refusal(
                                self.model,
                                format!(
                                    "`{}` decides `{name}`, which it does not declare",
                                    command.name
                                ),
                            ));
                        };
                        let mut said = format!("**{}**", words(name));
                        if !described.contains(&name.as_str()) {
                            said.push_str(&format!(": {}", cell(&declared.doc)));
                            described.push(name);
                        } else if !gives.is_empty() {
                            said.push('.');
                        }
                        said.push_str(&carried_given(&declared.carries, gives));
                        let going: Vec<(String, String)> = declared
                            .arrows
                            .iter()
                            .filter(|a| arm.states.iter().any(|p| p.state == a.from.state))
                            .map(|a| (a.from.state.clone(), goes_to(&a.to)))
                            .collect();
                        // From a row of several states, each arrow is said with the state it
                        // starts from, unless every one of them leads to the same, said once.
                        let same = going.windows(2).all(|pair| pair[0].1 == pair[1].1);
                        let arrows: Vec<String> = if arm.states.len() > 1 && same {
                            going.into_iter().take(1).map(|(_, to)| to).collect()
                        } else {
                            going
                                .into_iter()
                                .map(|(from, to)| {
                                    if arm.states.len() > 1 {
                                        format!("from {}: {to}", words(&from))
                                    } else {
                                        to
                                    }
                                })
                                .collect()
                        };
                        let row = self.model.row(command, name);
                        let then = match row {
                            Some(row) => thens(&row.binds, &row.thens),
                            None => String::new(),
                        };
                        // An arrow shown on an earlier row of this table is not written out
                        // again: the row just above is "above", another is named by its event.
                        let goes = arrows.join("; ");
                        let written = if above.as_ref() == Some(&goes) {
                            "as above".to_string()
                        } else if let Some((_, event)) = shown.iter().find(|(g, _)| *g == goes) {
                            format!("as for {} above", words(event))
                        } else {
                            shown.push((goes.clone(), name.clone()));
                            goes.clone()
                        };
                        above = Some(goes);
                        (said, written, then)
                    }
                    Decision::Nothing => (
                        "nothing happens".to_string(),
                        "stays".to_string(),
                        String::new(),
                    ),
                    Decision::Reject { name, gives } => {
                        let carries = command
                            .errors
                            .iter()
                            .flatten()
                            .find(|e| &e.name == name)
                            .map(|e| e.carries.clone())
                            .unwrap_or_default();
                        let mut said = format!("rejected: **{}**", words(name));
                        if !gives.is_empty() {
                            said.push('.');
                        }
                        said.push_str(&carried_given(&carries, gives));
                        (said, "stays".to_string(), String::new())
                    }
                    Decision::If { .. } | Decision::Match { .. } => {
                        return Err(refusal(
                            self.model,
                            "a branch of a decision was taken for a leaf".to_string(),
                        ));
                    }
                };
                if !matches!(leaf, Decision::Event { .. }) {
                    above = None;
                }
                self.line(&format!(
                    "| {in_state} | {path} | {event} | {goes} | {} |",
                    cell_keep(&then)
                ));
            }
        }
        self.blank();
        self.line("Examples (`examples`):");
        self.blank();
        self.line("| Gives | In | Command |");
        self.line("|---|---|---|");
        for example in &command.examples {
            let gives = match (&example.from, example.rejected) {
                (_, true) if example.carries.is_empty() => {
                    format!("rejected: {}", words(&example.name))
                }
                (_, true) => format!(
                    "rejected: {}, carrying {}",
                    words(&example.name),
                    written_fields(&example.carries)
                ),
                (Some(from), false) => format!("{}, from {}", words(&example.name), words(from)),
                (None, false) => words(&example.name),
            };
            self.line(&format!(
                "| {gives} | {} | {} |",
                code(&example.aggregate),
                code(&example.command)
            ));
        }
        self.blank();
        Ok(())
    }

    /// The tree of one external command, and under it what the frame rejects besides its
    /// decision, the facts it carries, if any, and, where `told` is given, what its actor is told.
    fn process(&mut self, process: &Process, told: Option<String>) -> Result<(), Refusal> {
        let model = self.model;
        let Some(routed) = model.routed(&process.routed) else {
            return Err(refusal(
                model,
                format!("no command `{}` in `commands`", process.routed),
            ));
        };
        let (actors, senders_in_box) = match &process.sent_by {
            SentBy::Anyone => ("anyone".to_string(), "Anyone".to_string()),
            SentBy::Listed(listed_senders) => {
                let small: Vec<String> = listed_senders
                    .iter()
                    .map(|sender| format!("the {}", small_words(&sender.actor)))
                    .collect();
                let named: Vec<String> = listed_senders
                    .iter()
                    .map(|sender| words(&sender.actor))
                    .collect();
                (listed(&small, "or"), listed(&named, "or"))
            }
        };
        self.line(&format!(
            "### When {} sends {}",
            actors,
            words(&process.routed)
        ));
        self.blank();
        let command = self.command(&process.routed)?;
        self.line(&format!("*{}*", command.doc));
        self.blank();
        let mut nodes = Vec::new();
        let mut arrows = Vec::new();
        let root = id("a", &process.routed);
        nodes.push(Form::Node {
            id: root.clone(),
            shape: Shape::Rounded,
            label: safe(
                model,
                &[format!("{senders_in_box} sends"), words(&process.routed)],
                Quoting::Quoted,
            )?,
        });
        for (index, child) in process.children.iter().enumerate() {
            self.node(
                child,
                &root,
                &format!("{}", index + 1),
                &mut nodes,
                &mut arrows,
            )?;
        }
        let mut forms = vec![Form::Flowchart(process.direction())];
        forms.extend(nodes);
        forms.extend(arrows);
        self.out.push_str(&fenced(&forms));
        self.blank();
        if let Some(rejects) = self.frame_rejects(process) {
            self.line(&rejects);
            self.blank();
        }
        if let Some(fact) = &routed.facts {
            let reads: Vec<String> = fact
                .reads
                .iter()
                .map(|read| match read {
                    Read::ByKey { table, key } => {
                        format!("one aggregate of `{table}`, by the key `{key}`")
                    }
                    Read::Walk { table } => format!("every aggregate of `{table}`"),
                    Read::EachByKey { list, table, key } => format!(
                        "for each element of `{list}`, one aggregate of `{table}`, by the key `{key}`"
                    ),
                    Read::ByHand { formula, tables } => format!(
                        "{}, through the formula written by hand `{formula}`, which the store \
                         answers as a question of its own",
                        tables
                            .iter()
                            .map(|t| format!("`{t}`"))
                            .collect::<Vec<_>>()
                            .join(" and ")
                    ),
                    Read::Alone { aggregate } => format!("the aggregate alone `{aggregate}`"),
                })
                .collect();
            self.line(&format!(
                "The facts it carries about other aggregates, which the unit of work checks \
                 against what is stored before any step (`facts`): *{}* They read: {}.",
                fact.doc,
                reads.join("; ")
            ));
            self.blank();
            self.line("```rust");
            self.line(&fact.text);
            self.line("```");
            self.blank();
        }
        if let Some(told) = told {
            self.line(&told);
            self.blank();
        }
        Ok(())
    }

    /// What the actor of a command on `table` is told, from the rows of `waiting` of that table:
    /// "The actor is told ..", or, said once above the trees of an aggregate, "The actor of each
    /// is told ..".
    fn told(&self, table: &str, each: bool) -> String {
        let rows: Vec<&Wait> = self
            .model
            .context
            .waiting
            .iter()
            .filter(|wait| wait.table == table)
            .collect();
        let aggregate = self
            .aggregate_of_table(table)
            .map(small_words)
            .unwrap_or_default();
        let actor = if each {
            "The actor of each"
        } else {
            "The actor"
        };
        if rows.is_empty() {
            return format!(
                "{actor} is told: done. No state of the {aggregate} waits for anything (`waiting`)."
            );
        }
        let states: Vec<String> = rows
            .iter()
            .flat_map(|wait| wait.states.iter().map(|p| words(&p.state)))
            .collect();
        format!(
            "{actor} is told what the {aggregate} then waits for where it is {} (`waiting`), and \
             done where it is in any other state.",
            listed(&states, "or")
        )
    }

    /// The rejection the frame itself gives and no block writes, for the command sent and each
    /// command its chain carries out at once or attempts on a table with a key: one that creates
    /// an aggregate is rejected where one stands under its key, one on a table where none does.
    /// "Also rejected when .." for what rejects the whole command; ".., attempted, leaves no trace
    /// where .." for an attempt, and for what an attempt carries out at once. `None` where no
    /// command of the tree is on a table with a key.
    fn frame_rejects(&self, process: &Process) -> Option<String> {
        /// Each command of the chain, how it is issued, and whether an attempt holds it.
        fn chain(nodes: &[Node], attempted: bool, into: &mut Vec<(String, &'static str, bool)>) {
            for node in nodes {
                let attempted = match &node.edge {
                    Edge::Now(routed) => {
                        into.push((routed.clone(), ", carried out at once,", attempted));
                        attempted
                    }
                    Edge::Each(inner, _) => match inner.as_ref() {
                        Edge::Now(routed) => {
                            into.push((
                                routed.clone(),
                                ", carried out at once for each element,",
                                attempted,
                            ));
                            attempted
                        }
                        Edge::Attempt(routed) => {
                            into.push((routed.clone(), ", attempted for each element,", true));
                            true
                        }
                        Edge::Decided | Edge::Outside | Edge::Later(_) | Edge::Each(..) => {
                            attempted
                        }
                    },
                    Edge::Attempt(routed) => {
                        into.push((routed.clone(), ", attempted,", true));
                        true
                    }
                    Edge::Decided | Edge::Outside | Edge::Later(_) => attempted,
                };
                chain(&node.children, attempted, into);
            }
        }
        let mut commands = vec![(process.routed.clone(), "", false)];
        chain(&process.children, false, &mut commands);
        let mut whole: Vec<String> = Vec::new();
        let mut no_trace: Vec<String> = Vec::new();
        let mut seen: Vec<String> = Vec::new();
        for (name, how, attempted) in commands {
            if seen.contains(&name) {
                continue;
            }
            seen.push(name.clone());
            let Some(routed) = self.model.routed(&name) else {
                continue;
            };
            if routed.key.is_none() {
                continue;
            }
            let Some(aggregate) = self.aggregate_of_table(&routed.table) else {
                continue;
            };
            // The command sent: "when an order already stands under its key"; one its chain
            // carries out: "when Pack, carried out at once, finds a parcel already under its key".
            let (stands, found) = if routed.creates {
                let one = self.a(aggregate);
                (format!("{one} already stands"), format!("{one} already"))
            } else {
                let none = format!("no {}", small_words(aggregate));
                (format!("{none} stands"), none)
            };
            if how.is_empty() {
                whole.push(format!("when {stands} under its key"));
            } else if attempted {
                no_trace.push(format!(
                    "{}{how} leaves no trace where {stands} under its key",
                    words(&name)
                ));
            } else {
                whole.push(format!(
                    "when {}{how} finds {found} under its key",
                    words(&name)
                ));
            }
        }
        let joined = |said: &[String]| match said {
            [] => String::new(),
            [one] => one.clone(),
            [first, second] => format!("{first}, or {second}"),
            [rest @ .., last] => format!("{}; or {last}", rest.join("; ")),
        };
        let mut out = Vec::new();
        if !whole.is_empty() {
            out.push(format!("Also rejected {}.", joined(&whole)));
        }
        out.extend(no_trace.into_iter().map(|said| format!("{said}.")));
        (!out.is_empty()).then(|| out.join(" "))
    }

    fn node(
        &self,
        node: &Node,
        parent: &str,
        path: &str,
        nodes: &mut Vec<Form>,
        arrows: &mut Vec<Form>,
    ) -> Result<(), Refusal> {
        let model = self.model;
        let (kind, name, shape, lines) = match &node.kind {
            Kind::Event {
                event,
                aggregate,
                goes,
                ..
            } => {
                let phrases: Vec<String> = goes
                    .iter()
                    .map(|(state, stays)| {
                        if *stays {
                            format!("stays {}", words(state))
                        } else {
                            format!("becomes {}", words(state))
                        }
                    })
                    .collect();
                (
                    "o",
                    event.clone(),
                    Shape::Box,
                    vec![
                        words(event),
                        format!("{} {}", words(aggregate), listed(&phrases, "or")),
                    ],
                )
            }
            Kind::Nothing {
                aggregate,
                always,
                sometimes,
            } => {
                let mut lines = Vec::new();
                if !always.is_empty() {
                    let states: Vec<String> = always.iter().map(|p| words(p)).collect();
                    lines.push(format!(
                        "{} is {}:",
                        words(aggregate),
                        listed(&states, "or")
                    ));
                    lines.push("nothing happens".to_string());
                }
                if !sometimes.is_empty() {
                    let states: Vec<String> = sometimes.iter().map(|p| words(p)).collect();
                    lines.push(format!(
                        "{} is {}:",
                        words(aggregate),
                        listed(&states, "or")
                    ));
                    lines.push("sometimes nothing happens".to_string());
                }
                ("n", "nothing".to_string(), Shape::Box, lines)
            }
            Kind::Rejection { errors, rejected } => {
                let mut lines = Vec::new();
                match (rejected, errors.as_slice()) {
                    (Rejected::NoTrace, [one]) => {
                        lines.push(format!("rejected: {}.", words(one)));
                    }
                    (Rejected::Command | Rejected::Never | Rejected::NoTrace, all) => {
                        lines.push("rejected:".to_string());
                        lines.extend(all.iter().map(|e| words(e)));
                    }
                }
                match rejected {
                    // `process` draws no rejection of a command carried out at once.
                    Rejected::Command | Rejected::Never => {}
                    Rejected::NoTrace => {
                        lines.push("It leaves no trace, and the rest goes on.".to_string())
                    }
                }
                ("x", "rejected".to_string(), Shape::Hexagon, lines)
            }
            Kind::Request { request } => {
                ("r", request.clone(), Shape::Slanted, vec![words(request)])
            }
            Kind::PutOff { routed, because } => {
                ("l", routed.clone(), Shape::Slanted, vec![words(because)])
            }
        };
        let me = id(kind, &format!("{path}_{name}"));
        nodes.push(Form::Node {
            id: me.clone(),
            shape,
            label: safe(model, &lines, Quoting::Quoted)?,
        });
        let (line, label) = edge_drawn(&node.edge);
        let label = match label {
            Some(label) => Some(safe(model, &[label], Quoting::Quoted)?),
            None => None,
        };
        arrows.push(Form::Arrow {
            from: parent.to_string(),
            to: me.clone(),
            line,
            label,
        });
        for (index, child) in node.children.iter().enumerate() {
            self.node(child, &me, &format!("{path}_{}", index + 1), nodes, arrows)?;
        }
        Ok(())
    }

    fn invariants(&mut self) {
        let context = &self.model.context;
        self.heading(INVARIANTS);
        if context.invariants.is_empty() {
            self.line(
                "The bounded context has no invariant across its aggregates (`invariants: none`).",
            );
        } else {
            self.line(
                "Each invariant holds after every external command, once everything its chain \
                 carries out at once is done. Beside each stands a context it refuses, in which \
                 every aggregate keeps the invariant of its state.",
            );
            self.blank();
            self.line("| Invariant | What it says | As written | A context it refuses |");
            self.line("|---|---|---|---|");
            for invariant in &context.invariants {
                self.line(&format!(
                    "| {} | {} | {} | {} |",
                    words(&invariant.name),
                    cell(&invariant.doc),
                    code(&invariant.text),
                    code(&invariant.broken)
                ));
            }
        }
        self.blank();
        self.line(
            "How each external command is proved to keep the invariants: in one step, where its \
             row in `commands` names no lemma and the block writes the proof, or by a proof \
             written by hand, which the row names after `proved by`:",
        );
        self.blank();
        self.line("| Command | Proved |");
        self.line("|---|---|");
        for (routed, proof) in &context.proofs {
            let proved = match proof {
                None => "in one step".to_string(),
                Some(lemma) => format!("by hand, in `{lemma}`"),
            };
            self.line(&format!("| {} | {proved} |", words(routed)));
        }
        self.blank();
    }

    /// The helper formulas the blocks name, each once, in the order of the crate's files: a
    /// section of their own, since one helper may be called from several conditions and from
    /// other helpers, and a formula of several lines does not fit in the cell of a table.
    fn helpers(&mut self) {
        let model = self.model;
        if model.helpers.is_empty() {
            return;
        }
        self.heading(HELPERS);
        let shared = if model.helpers.iter().any(|helper| helper.from.is_some()) {
            ", or in a crate of shared values the bounded context depends on, named beside it"
        } else {
            ""
        };
        self.line(&format!(
            "A condition above may call a formula written by hand beside the blocks{shared}, a \
             `spec fn`; what the formula says is part of the condition. Each such formula is here, \
             with its doc comment and as written, and so is each formula one of them calls.",
        ));
        self.blank();
        for helper in &model.helpers {
            for line in helper_lines(helper) {
                self.line(&line);
            }
        }
    }

    /// The stories whose command the aggregate handles: each `scenario!` that sends one of its
    /// commands.
    fn stories(&mut self, aggregate: &Aggregate) {
        let model = self.model;
        self.heading("Stories");
        let told: Vec<&super::model::Scenario> = model
            .scenarios
            .iter()
            .filter(|scenario| self.aggregate_of_scenario(scenario) == Some(&aggregate.name))
            .collect();
        if told.is_empty() {
            self.line(&format!(
                "No story sends a command to {}.",
                self.a(&aggregate.name)
            ));
            self.blank();
            return;
        }
        self.line(&format!(
            "Each story is a `scenario!` that sends a command to {}: one command, sent in a \
             stated context, and everything that follows it, on these values.",
            self.a(&aggregate.name)
        ));
        self.blank();
        let puts_off = model.context.policies.iter().any(|group| {
            group.rows.iter().any(|row| {
                row.thens
                    .iter()
                    .any(|then| matches!(then, Then::Later { .. }))
            })
        });
        for scenario in told {
            self.line(&format!("### {}", words(&scenario.name)));
            self.blank();
            let example_of: Vec<String> = model
                .context
                .examples
                .iter()
                .filter(|(_, s)| *s == scenario.name)
                .map(|(a, _)| words(a))
                .collect();
            if example_of.is_empty() {
                self.line(&format!("*{}*", scenario.doc));
            } else {
                self.line(&format!(
                    "*{}* The example of {} that the context names (`shown by`).",
                    scenario.doc,
                    listed(&example_of, "and")
                ));
            }
            self.blank();
            match &scenario.given {
                Some(Start::Initial) => {
                    self.line("- Given: the context before anything happened (`initial`)");
                }
                Some(Start::After(earlier)) => {
                    let file = model
                        .scenarios
                        .iter()
                        .find(|s| s.name == *earlier)
                        .and_then(|s| self.aggregate_of_scenario(s));
                    let link = self.link(&words(earlier), file, &words(earlier));
                    self.line(&format!(
                        "- Given: where the story \"{link}\" ends (`after {earlier}`)"
                    ))
                }
                Some(Start::Supposed(given, None)) => self.line(&format!(
                    "- Given, supposed: a context written out, which no command is shown to reach \
                     (`supposing`): {}",
                    code(given)
                )),
                Some(Start::Supposed(given, Some(earlier))) => {
                    let file = model
                        .scenarios
                        .iter()
                        .find(|s| s.name == *earlier)
                        .and_then(|s| self.aggregate_of_scenario(s));
                    let link = self.link(&words(earlier), file, &words(earlier));
                    self.line(&format!(
                        "- Given, supposed: where the story \"{link}\" ends, with the rows written \
                         here put in, which no command is shown to reach (`supposing`): {}",
                        code(given)
                    ))
                }
                None => {}
            }
            let actor = match &scenario.carries {
                Some(value) => format!("{} {}", words(&scenario.actor), code(value)),
                None => words(&scenario.actor),
            };
            self.line(&format!("- When: {actor} sends {}", code(&scenario.sent)));
            match &scenario.ending {
                Ending::Carried {
                    then,
                    happened,
                    sent,
                    later,
                    reply,
                    proved_by,
                } => {
                    let each = |list: &[String]| {
                        if list.is_empty() {
                            "nothing".to_string()
                        } else {
                            list.iter().map(|i| code(i)).collect::<Vec<_>>().join(", ")
                        }
                    };
                    if then == "nothing" {
                        self.line("- Then: nothing changes (`nothing`)");
                    } else {
                        self.line(&format!(
                            "- Then, what changes, everything else as it was: {}",
                            code(then)
                        ));
                    }
                    self.line(&format!("- Events, in order: {}", each(happened)));
                    self.line(&format!("- Requests to the outside: {}", each(sent)));
                    // Where no policy of the context puts anything off, "nothing" would be said
                    // of every story.
                    if puts_off || !later.is_empty() {
                        self.line(&format!("- Put off: {}", each(later)));
                    }
                    self.line(&format!("- The actor is told: {}", code(reply)));
                    if let Some(lemma) = proved_by {
                        self.line(&format!("- The ending is proved by hand, in `{lemma}`"));
                    }
                }
                Ending::Rejected((command, error, fields)) => {
                    let (carrying, written) = if fields.is_empty() {
                        (String::new(), String::new())
                    } else {
                        (
                            format!(", carrying {}", code(fields)),
                            format!(" {{ {fields} }}"),
                        )
                    };
                    self.line(&format!(
                        "- It is rejected: the decision of {} rejects it with {}{carrying} \
                         (`rejected: {command}::{error}{written}`).",
                        words(command),
                        words(error)
                    ))
                }
                Ending::Refused(refusal) => {
                    let why = crate::scenario::REFUSALS
                        .iter()
                        .find(|(name, _)| name == refusal)
                        .map_or("", |(_, when)| when);
                    self.line(&format!(
                        "- It is rejected elsewhere than by its own decision, by the frame \
                         (`rejected: {refusal}`): {why}. Nothing changes."
                    ))
                }
                Ending::Untrue => self.line(
                    "- The facts it carries are not true of what is stored, so the unit of work \
                     turns it away before any step (`untrue`).",
                ),
                Ending::Unauthorized => self.line(
                    "- The actor may not send this command, and it is turned away (`unauthorized`).",
                ),
            }
            self.blank();
        }
    }

    fn values(&mut self) {
        self.heading("The value objects");
        let model = self.model;
        if !model.values.is_empty() || model.shared.is_empty() {
            for line in value_table(&model.values) {
                self.line(&line);
            }
        }
        if !model.shared.is_empty() {
            let links: Vec<String> = model
                .shared
                .iter()
                .map(|shared| format!("[`{}`]({})", shared.package, shared.document))
                .collect();
            let own = if model.values.is_empty() {
                "The bounded context declares no value object of its own: it uses"
            } else {
                "It also uses"
            };
            self.line(&format!(
                "{own}, as its own, the values of the crates of shared values it depends on, each \
                 listed in the document of its crate: {}.",
                listed(&links, "and")
            ));
            self.blank();
        }
    }

    /// The aggregate whose command a story sends.
    fn aggregate_of_scenario(&self, scenario: &super::model::Scenario) -> Option<&'a str> {
        let model: &'a Model = self.model;
        model
            .command(&scenario.routed)
            .map(|c| c.aggregate.as_str())
    }

    /// In the index, a line for each aggregate, linking to its file.
    fn aggregates(&mut self) {
        let model = self.model;
        self.heading("The aggregates");
        self.line(
            "Each aggregate has a file of its own: its diagram and its states, each command that \
             changes it, what happens when each of its external commands is sent, and the stories \
             whose command it handles.",
        );
        self.blank();
        for aggregate in &model.aggregates {
            self.line(&format!(
                "- [{}]({DIRECTORY}/{}): {}",
                words(&aggregate.name),
                file_of(&aggregate.name),
                aggregate.doc
            ));
        }
        self.blank();
    }

    /// In an aggregate's file, the tree of what happens when each of its external commands is
    /// sent.
    fn trees(&mut self, aggregate: &Aggregate, processes: &[Process]) -> Result<(), Refusal> {
        self.heading("What happens when a command is sent");
        let mine: Vec<&Process> = processes
            .iter()
            .filter(|process| {
                self.model
                    .command(&process.routed)
                    .map(|c| c.aggregate.as_str())
                    == Some(aggregate.name.as_str())
            })
            .collect();
        if mine.is_empty() {
            self.line(&format!(
                "No actor sends a command to {}: each of its commands is internal, carried out by \
                 the policy of an event.",
                self.a(&aggregate.name)
            ));
            self.blank();
            return Ok(());
        }
        self.line(&format!(
            "One tree for each external command sent to {}: who sends it, what its decision can \
             give, and what the policy of each event issues, to the end of the chain.",
            self.a(&aggregate.name)
        ));
        self.blank();
        // What the actor is told is said once, above the trees, where it is the same for each;
        // otherwise under each tree.
        let table = |process: &Process| {
            self.model
                .routed(&process.routed)
                .map(|routed| routed.table.clone())
        };
        let tables: Vec<Option<String>> = mine.iter().map(|process| table(process)).collect();
        let same = tables.windows(2).all(|pair| pair[0] == pair[1]);
        if same && let Some(Some(table)) = tables.first() {
            self.line(&self.told(table, mine.len() > 1));
            self.blank();
        }
        for (process, table) in mine.into_iter().zip(tables) {
            let told = match table {
                Some(table) if !same => Some(self.told(&table, false)),
                Some(_) | None => None,
            };
            self.process(process, told)?;
        }
        Ok(())
    }
}

/// A cell that already holds code spans: only line breaks are taken out.
fn cell_keep(text: &str) -> String {
    text.replace('\n', " ")
}

/// What an event or an error the decision gives carries, each field with its type and the value
/// given: ` It carries `amount: Paise`, given `command.amount`.`; nothing for one that carries
/// nothing.
fn carried_given(carries: &[(String, String)], gives: &[(String, String)]) -> String {
    if gives.is_empty() {
        return String::new();
    }
    let given: Vec<String> = gives
        .iter()
        .map(|(field, value)| {
            let ty = carries
                .iter()
                .find(|(f, _)| f == field)
                .map(|(_, t)| t.as_str())
                .unwrap_or_default();
            format!("{}, given {}", code(&format!("{field}: {ty}")), code(value))
        })
        .collect();
    format!(" It carries {}.", given.join("; "))
}

/// The value of each field as written, in code type: `` `owed: Paise(5000000)` ``.
fn written_fields(fields: &[(String, String)]) -> String {
    let written: Vec<String> = fields
        .iter()
        .map(|(field, value)| format!("{field}: {value}"))
        .collect();
    code(&written.join(", "))
}

fn carries(types: &[String]) -> String {
    if types.is_empty() {
        "nothing".to_string()
    } else {
        types.iter().map(|t| code(t)).collect::<Vec<_>>().join(", ")
    }
}

/// The table of the value objects, as lines, with the sentence above it and the blank line
/// below.
fn value_table(values: &[super::model::Value]) -> Vec<String> {
    let mut out = vec![
        String::from(
            "Every number and text of the domain has a type of its own (`value_objects!`).",
        ),
        String::new(),
        String::from("| Value object | What it is | Made of | Named constants | Operations |"),
        String::from("|---|---|---|---|---|"),
    ];
    let with_doc = |m: &super::model::Member| match &m.doc {
        Some(doc) => format!("{} ({})", code(&m.written), cell(doc)),
        None => code(&m.written),
    };
    for value in values {
        let (made, constants, operations) = match &value.kind {
            ValueKind::Number {
                holds,
                constants,
                operations,
            } => (
                format!("a number, {}", code(holds)),
                constants
                    .iter()
                    .map(|c| match &c.doc {
                        Some(doc) => format!(
                            "{} ({})",
                            code(&format!("{} = {}", c.name, c.written)),
                            cell(doc)
                        ),
                        None => code(&format!("{} = {}", c.name, c.written)),
                    })
                    .collect::<Vec<_>>()
                    .join("<br/>"),
                operations
                    .iter()
                    .map(with_doc)
                    .collect::<Vec<_>>()
                    .join("<br/>"),
            ),
            ValueKind::Choice { variants } => (
                format!(
                    "one of: {}",
                    variants.iter().map(with_doc).collect::<Vec<_>>().join(", ")
                ),
                String::new(),
                String::new(),
            ),
            ValueKind::Record { fields } => (
                format!(
                    "a record: {}",
                    fields
                        .iter()
                        .map(|f| match &f.doc {
                            Some(doc) => format!(
                                "{} ({})",
                                code(&format!("{}: {}", f.name, f.written)),
                                cell(doc)
                            ),
                            None => code(&format!("{}: {}", f.name, f.written)),
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                String::new(),
                String::new(),
            ),
            ValueKind::Text => (
                "a text, stored and compared and never looked into".to_string(),
                String::new(),
                String::new(),
            ),
            ValueKind::List { element, most } => (
                format!("a list of {}, at most {most}", code(element)),
                code("EMPTY"),
                [
                    "with",
                    "count",
                    "is_empty",
                    "is_full",
                    "has",
                    "all",
                    "any",
                    "sum",
                    "without",
                    "replacing",
                ]
                .iter()
                .map(|operation| code(operation))
                .collect::<Vec<_>>()
                .join(", "),
            ),
        };
        out.push(format!(
            "| {} | {} | {made} | {constants} | {operations} |",
            code(&value.name),
            cell(&value.doc)
        ));
    }
    out.push(String::new());
    out
}

/// One helper formula, as lines: its heading, which names its crate when it is a crate of shared
/// values, its doc comment and its text as written.
pub(crate) fn helper_lines(helper: &Helper) -> Vec<String> {
    let mut out = vec![match &helper.from {
        None => format!("### `{}`", helper.name),
        Some(package) => format!("### `{}`, of `{package}`", helper.name),
    }];
    out.push(String::new());
    if let Some(doc) = &helper.doc {
        out.push(doc.clone());
        out.push(String::new());
    }
    out.push("```rust".to_string());
    out.push(helper.written.clone());
    out.push("```".to_string());
    out.push(String::new());
    out
}

/// The document of a crate of shared values: one file, the index, of its values and of every
/// helper formula it writes.
pub fn values(values: &Values) -> Page {
    let mut out: Vec<String> = vec![
        format!("# The shared values of `{}`", values.package),
        String::new(),
        format!(
            "Generated from the blocks of `{}` by `trustbelt document`; do not edit. Text in code \
             type is the author's, as written.",
            values.package
        ),
        String::new(),
        "The values that two or more bounded contexts use as their own, and the helper formulas \
         over them."
            .to_string(),
        String::new(),
        "## The value objects".to_string(),
        String::new(),
    ];
    out.extend(value_table(&values.values));
    if !values.helpers.is_empty() {
        out.push(format!("## {HELPERS}"));
        out.push(String::new());
        out.push(
            "A condition of a context that depends on this crate may call a formula written here \
             by hand, a `spec fn`; what the formula says is part of the condition, and the \
             context's document prints it too. Each is here, with its doc comment and as written."
                .to_string(),
        );
        out.push(String::new());
        for helper in &values.helpers {
            out.extend(helper_lines(helper));
        }
    }
    let mut text = out.join("\n");
    text.push('\n');
    while text.ends_with("\n\n") {
        text.pop();
    }
    Page {
        path: INDEX.to_string(),
        text,
    }
}

/// The document of a model: the index, then the file of each aggregate, in the order the context
/// lists its tables.
pub fn write(model: &Model) -> Result<Vec<Page>, Refusal> {
    let processes = processes(model)?;
    let mut index = Writer::new(model, None);
    index.header(None);
    index.whole()?;
    index.aggregates();
    index.invariants();
    index.helpers();
    index.values();
    let mut pages = vec![Page {
        path: INDEX.to_string(),
        text: index.out,
    }];
    for aggregate in &model.aggregates {
        let path = format!("{DIRECTORY}/{}", file_of(&aggregate.name));
        if let Some(other) = model
            .aggregates
            .iter()
            .take_while(|other| other.name != aggregate.name)
            .find(|other| file_of(&other.name) == file_of(&aggregate.name))
        {
            return Err(refusal(
                model,
                format!(
                    "the aggregates `{}` and `{}` would have one file, `{path}`: an aggregate's \
                     file is its name in small words joined by `_`; rename one of them",
                    other.name, aggregate.name
                ),
            ));
        }
        let mut page = Writer::new(model, Some(&aggregate.name));
        page.header(Some(aggregate));
        page.aggregate(aggregate)?;
        page.trees(aggregate, &processes)?;
        page.stories(aggregate);
        pages.push(Page {
            path,
            text: page.out,
        });
    }
    for page in &mut pages {
        // One blank line ends each file.
        while page.text.ends_with("\n\n") {
            page.text.pop();
        }
    }
    Ok(pages)
}

/// What a command does to its table: it creates an aggregate there, changes one under its key, or
/// changes the aggregate alone, which is named by no key.
fn changes(routed: &Routed, key: &str) -> String {
    match (routed.creates, &routed.key) {
        (true, _) => format!("It creates an aggregate in `{}`{key}.", routed.table),
        (false, Some(_)) => format!("It changes an aggregate of `{}`{key}.", routed.table),
        (false, None) => format!("It changes `{}`, an aggregate alone.", routed.table),
    }
}
