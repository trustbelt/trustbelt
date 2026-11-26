//! A process: what happens when an actor sends a command that starts a chain, as a tree drawn
//! from the model and nothing else.
//!
//! Under the root, in the order of `decide`: a box for each event the command can have, one box
//! for the states where nothing happens, one hexagon for the command's rejections. From the box of
//! an event, what its row of `policies` says, in its order: a command carried out at once (`now`)
//! or attempted leads to the boxes of its own events, and so on to the end of the chain; a request
//! leads to the outside; a command put off leads to its reason.
//!
//! The chain ends: `bounded_context!` refuses a cycle of commands carried out at once or attempted
//! (the weights of `bounded_context.rs`: each command is one heavier than the heaviest it issues at
//! once, which a cycle cannot be). The tree is built with the commands on the way, and a command
//! met again on its own way is refused here with a message rather than followed for ever, should a
//! block ever let one through.

use super::model::{Command, Decision, Model, Refusal, SentBy, Then};

/// How the edge into a node is drawn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Edge {
    /// From the root: what the command's own decision gives.
    Decided,
    /// `now Command`: carried out at once.
    Now(String),
    /// `attempt Command`.
    Attempt(String),
    /// `outside Request`.
    Outside,
    /// `later Command because Reason`.
    Later(String),
    /// `each list, |..| ..`: what the edge inside it draws, for each element of the list; never
    /// an `Each` inside.
    Each(Box<Edge>, String),
}

/// What a rejection does to the command that led to it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rejected {
    /// The command itself is rejected.
    Command,
    /// A command carried out at once, which is never rejected there: the frame proves of every
    /// chain that nothing after its first step rejects it (`Sound::command_keeps_sound`), so its
    /// errors are not drawn.
    Never,
    /// An attempted command is rejected: it leaves no trace, and the rest goes on.
    NoTrace,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    /// An event of a command: the aggregate it changes and, for each state its arrows lead to,
    /// whether it stays there (the arrow ends where it starts) or becomes it.
    Event {
        command: String,
        event: String,
        aggregate: String,
        goes: Vec<(String, bool)>,
    },
    /// The states where the decision is `nothing`: those where it always is, and those where it
    /// is in some branch.
    Nothing {
        aggregate: String,
        always: Vec<String>,
        sometimes: Vec<String>,
    },
    /// The errors, in the order the decision names them.
    Rejection {
        errors: Vec<String>,
        rejected: Rejected,
    },
    Request {
        request: String,
    },
    PutOff {
        routed: String,
        because: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub kind: Kind,
    pub edge: Edge,
    pub children: Vec<Node>,
}

/// One process: the command that starts the chain, who may send it, and the tree under the root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Process {
    pub routed: String,
    pub sent_by: SentBy,
    pub children: Vec<Node>,
}

impl Node {
    fn ends(&self) -> usize {
        if self.children.is_empty() {
            1
        } else {
            self.children.iter().map(Node::ends).sum()
        }
    }

    fn depth(&self) -> usize {
        1 + self.children.iter().map(Node::depth).max().unwrap_or(0)
    }
}

impl Process {
    /// The nodes with no node under them.
    pub fn ends(&self) -> usize {
        self.children.iter().map(Node::ends).sum()
    }

    /// The number of arrows on the longest path from the root.
    pub fn longest(&self) -> usize {
        self.children.iter().map(Node::depth).max().unwrap_or(0)
    }

    /// The number of nodes at each depth under the root; the largest is the widest row.
    pub fn rows(&self) -> Vec<usize> {
        let mut rows = Vec::new();
        let mut level: Vec<&Node> = self.children.iter().collect();
        while !level.is_empty() {
            rows.push(level.len());
            level = level.iter().flat_map(|n| n.children.iter()).collect();
        }
        rows
    }

    /// The direction the tree is drawn in: left to right when it has more than twice as many
    /// ends as arrows on its longest path, and top to bottom otherwise.
    pub fn direction(&self) -> &'static str {
        if self.ends() > 2 * self.longest() {
            "LR"
        } else {
            "TB"
        }
    }
}

/// The events a decision names, in the order written, each once.
fn decided_events(decision: &Decision, out: &mut Vec<String>) {
    match decision {
        Decision::If {
            then, otherwise, ..
        } => {
            decided_events(then, out);
            decided_events(otherwise, out);
        }
        Decision::Match { arms, .. } => {
            for (_, tree) in arms {
                decided_events(tree, out);
            }
        }
        Decision::Event { name, .. } => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        Decision::Nothing | Decision::Reject { .. } => {}
    }
}

/// The errors a decision names, in the order written, each once.
fn decided_errors(decision: &Decision, out: &mut Vec<String>) {
    match decision {
        Decision::If {
            then, otherwise, ..
        } => {
            decided_errors(then, out);
            decided_errors(otherwise, out);
        }
        Decision::Match { arms, .. } => {
            for (_, tree) in arms {
                decided_errors(tree, out);
            }
        }
        Decision::Reject { name, .. } => {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        Decision::Event { .. } | Decision::Nothing => {}
    }
}

fn holds_nothing(decision: &Decision) -> bool {
    match decision {
        Decision::If {
            then, otherwise, ..
        } => holds_nothing(then) || holds_nothing(otherwise),
        Decision::Match { arms, .. } => arms.iter().any(|(_, tree)| holds_nothing(tree)),
        Decision::Nothing => true,
        Decision::Event { .. } | Decision::Reject { .. } => false,
    }
}

/// The events of a command in the order of `decide`, then any it declares that `decide` does
/// not name, so that none is left out.
pub fn event_order(command: &Command) -> Vec<String> {
    let mut order = Vec::new();
    for arm in &command.decide {
        decided_events(&arm.decision, &mut order);
    }
    for event in &command.events {
        if !order.contains(&event.name) {
            order.push(event.name.clone());
        }
    }
    order
}

/// The errors of a command in the order `decide` names them, then any it declares that
/// `decide` does not name.
pub fn error_order(command: &Command) -> Vec<String> {
    let mut order = Vec::new();
    for arm in &command.decide {
        decided_errors(&arm.decision, &mut order);
    }
    for error in command.errors.iter().flatten() {
        if !order.contains(&error.name) {
            order.push(error.name.clone());
        }
    }
    order
}

/// The states where the decision is `nothing`: always, and in some branch.
pub fn nothing_states(command: &Command) -> (Vec<String>, Vec<String>) {
    let mut always = Vec::new();
    let mut sometimes = Vec::new();
    for arm in &command.decide {
        let states = arm.states.iter().map(|p| p.state.clone());
        match &arm.decision {
            Decision::Nothing => always.extend(states),
            other @ (Decision::If { .. }
            | Decision::Match { .. }
            | Decision::Event { .. }
            | Decision::Reject { .. }) => {
                if holds_nothing(other) {
                    sometimes.extend(states);
                }
            }
        }
    }
    (always, sometimes)
}

/// The nodes a command's decision gives, each with what its policy issues: its events, the states
/// where nothing happens, and its rejections.
fn decided(
    model: &Model,
    command: &Command,
    edge: &Edge,
    rejected: Rejected,
    on_the_way: &mut Vec<String>,
) -> Result<Vec<Node>, Refusal> {
    if on_the_way.contains(&command.name) {
        return Err(Refusal {
            block: format!(
                "`bounded_context!` {} at {}",
                model.context.name, model.context.at
            ),
            message: format!(
                "the commands carried out at once form a cycle: {} -> {}; the document draws a \
                 chain to its end, and this one has none",
                on_the_way.join(" -> "),
                command.name
            ),
        });
    }
    on_the_way.push(command.name.clone());
    let mut nodes = Vec::new();
    for name in event_order(command) {
        let Some(event) = command.events.iter().find(|o| o.name == name) else {
            return Err(Refusal {
                block: format!("`command!` {} at {}", command.name, command.at),
                message: format!("`decide` names `{name}`, which is not an event"),
            });
        };
        let mut goes: Vec<(String, bool)> = Vec::new();
        for arrow in &event.arrows {
            let to = arrow.to.state.clone();
            let stays = arrow.from.state == to;
            match goes.iter_mut().find(|(state, _)| *state == to) {
                Some((_, stays_there)) => *stays_there = *stays_there && stays,
                None => goes.push((to, stays)),
            }
        }
        let Some(row) = model.row(command, &name) else {
            return Err(Refusal {
                block: format!(
                    "`bounded_context!` {} at {}",
                    model.context.name, model.context.at
                ),
                message: format!(
                    "`policies` has no row for `{}::{name}` of `{}`",
                    command.name, command.aggregate
                ),
            });
        };
        let mut children = Vec::new();
        for then in &row.thens {
            // One thing for each element of a list is drawn as what it issues, its edge read
            // "for each".
            let each = |edge: Edge| match then {
                Then::Each { list, .. } => Edge::Each(Box::new(edge), list.clone()),
                Then::Now { .. }
                | Then::Attempt { .. }
                | Then::Outside { .. }
                | Then::Later { .. } => edge,
            };
            match then.inner() {
                Then::Now { routed, .. } | Then::Attempt { routed, .. } => {
                    let (edge, rejected) = match then.inner() {
                        Then::Now { .. } => (Edge::Now(routed.clone()), Rejected::Never),
                        Then::Attempt { .. }
                        | Then::Outside { .. }
                        | Then::Later { .. }
                        | Then::Each { .. } => (Edge::Attempt(routed.clone()), Rejected::NoTrace),
                    };
                    let Some(issued) = model.command(routed) else {
                        return Err(Refusal {
                            block: format!(
                                "`bounded_context!` {} at {}",
                                model.context.name, model.context.at
                            ),
                            message: format!(
                                "`policies` issues `{routed}`, and no command has that name"
                            ),
                        });
                    };
                    children.extend(decided(model, issued, &each(edge), rejected, on_the_way)?);
                }
                Then::Outside { request, .. } => children.push(Node {
                    kind: Kind::Request {
                        request: request.clone(),
                    },
                    edge: each(Edge::Outside),
                    children: Vec::new(),
                }),
                Then::Later {
                    routed, because, ..
                } => children.push(Node {
                    kind: Kind::PutOff {
                        routed: routed.clone(),
                        because: because.clone(),
                    },
                    edge: each(Edge::Later(routed.clone())),
                    children: Vec::new(),
                }),
                Then::Each { .. } => {}
            }
        }
        nodes.push(Node {
            kind: Kind::Event {
                command: command.name.clone(),
                event: name,
                aggregate: command.aggregate.clone(),
                goes,
            },
            edge: edge.clone(),
            children,
        });
    }
    // A command that creates decides in the initial state alone, the one row it writes.
    let (always, sometimes) = nothing_states(command);
    if !always.is_empty() || !sometimes.is_empty() {
        nodes.push(Node {
            kind: Kind::Nothing {
                aggregate: command.aggregate.clone(),
                always,
                sometimes,
            },
            edge: edge.clone(),
            children: Vec::new(),
        });
    }
    let errors = error_order(command);
    if !errors.is_empty() && rejected != Rejected::Never {
        nodes.push(Node {
            kind: Kind::Rejection { errors, rejected },
            edge: edge.clone(),
            children: Vec::new(),
        });
    }
    on_the_way.pop();
    Ok(nodes)
}

/// The process of each command that starts a chain, in the order of `commands`.
pub fn processes(model: &Model) -> Result<Vec<Process>, Refusal> {
    let mut out = Vec::new();
    for routed in model.context.commands.iter().filter(|a| a.external) {
        let Some(command) = model.command(&routed.name) else {
            return Err(Refusal {
                block: format!(
                    "`bounded_context!` {} at {}",
                    model.context.name, model.context.at
                ),
                message: format!(
                    "the command `{}` of `commands` has no `command!` of its name",
                    routed.name
                ),
            });
        };
        out.push(Process {
            routed: routed.name.clone(),
            sent_by: routed.sent_by.clone(),
            children: decided(
                model,
                command,
                &Edge::Decided,
                Rejected::Command,
                &mut Vec::new(),
            )?,
        });
    }
    Ok(out)
}
