//! The Mermaid the document emits: the forms below and no other, each written by one arm of
//! [`Form::line`]; every label made safe by one function, [`label`]; every node named by
//! [`id`], from the kind of thing and its name, so that two things never share one.
//!
//! The forms (every diagram of the three examples rendered by Mermaid in a browser at 730 and
//! 390 pixels wide, on dark and on light, and looked at):
//!
//! | Form | Written |
//! |---|---|
//! | a flowchart, top to bottom or left to right | `flowchart TB`, `flowchart LR` |
//! | a rounded node: an actor, the outside, the root of a process | `id(["label"])` |
//! | a box: an aggregate, an event, the states where nothing happens | `id["label"]` |
//! | a hexagon: rejections | `id{{"label"}}` |
//! | a slanted node: a request, a command put off | `id[/"label"/]` |
//! | a solid arrow, with a label or without | `a -->|"label"| b`, `a --> b` |
//! | a thick arrow: carried out at once, or attempted | `a ==>\|"label"\| b` |
//! | a dotted arrow: to the outside, or put off | `a -.->\|"label"\| b` |
//! | a state diagram, top to bottom or left to right | `stateDiagram-v2`, `direction TB`, `direction LR` |
//! | a state | `state "label" as id` |
//! | the start | `[*] --> id : label` |
//! | an arrow between states | `a --> b : label` |
//! | the end | `id --> [*]` |
//!
//! No sequence diagram, no note, no subgraph, no style.

/// The longest line of a label, in characters: the longest line of a label in the forms checked
/// in a browser, "Failed with attempts left", is 25.
pub const LINE: usize = 25;

/// The characters a line of a label may hold: letters, digits, the space, and `,`, `.`, `:` and
/// `-`. No quote, bracket, `#`, `;`, `<`, `>`, `|` or line break can reach Mermaid.
fn allowed(c: char, colon: bool) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, ' ' | ',' | '.' | '-') || (colon && c == ':')
}

/// Where a label stands: in quotes (a node or a flowchart's arrow), or bare after the `:` of a
/// state diagram's arrow, where a second `:` is a syntax error.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Quoting {
    Quoted,
    AfterColon,
}

/// A label made safe: each line refused if it holds a character outside the allowed set, each
/// line longer than [`LINE`] broken between its words, the lines joined with `<br/>`.
pub fn label(lines: &[String], quoting: Quoting) -> Result<String, String> {
    let mut out: Vec<String> = Vec::new();
    for line in lines {
        if let Some(bad) = line
            .chars()
            .find(|c| !allowed(*c, quoting == Quoting::Quoted))
        {
            return Err(format!(
                "the label line \"{line}\" holds `{bad}`, which the document never writes in a \
                 diagram"
            ));
        }
        let mut current = String::new();
        for word in line.split(' ').filter(|w| !w.is_empty()) {
            if word.chars().count() > LINE {
                return Err(format!(
                    "the word \"{word}\" is longer than a line of a label ({LINE} characters)"
                ));
            }
            if current.is_empty() {
                current.push_str(word);
            } else if current.chars().count() + 1 + word.chars().count() <= LINE {
                current.push(' ');
                current.push_str(word);
            } else {
                out.push(std::mem::take(&mut current));
                current.push_str(word);
            }
        }
        if !current.is_empty() {
            out.push(current);
        }
    }
    Ok(out.join("<br/>"))
}

/// The identifier of a node: its kind and its name, `s_Order`, `c_PaymentProvider`, or its kind
/// and its path in a tree, `o_1_2_Packed`.
pub fn id(kind: &str, name: &str) -> String {
    format!("{kind}_{name}")
}

/// How an arrow of a flowchart is drawn.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Line {
    Solid,
    Thick,
    Dotted,
}

/// The shape of a node of a flowchart.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Rounded,
    Box,
    Hexagon,
    Slanted,
}

/// One line of a diagram: each form the document emits, and no other.
pub enum Form {
    Flowchart(&'static str),
    Node {
        id: String,
        shape: Shape,
        label: String,
    },
    Arrow {
        from: String,
        to: String,
        line: Line,
        label: Option<String>,
    },
    StateDiagram(&'static str),
    State {
        id: String,
        label: String,
    },
    Start {
        to: String,
        label: String,
    },
    Transition {
        from: String,
        to: String,
        label: String,
    },
    End {
        from: String,
    },
}

impl Form {
    /// The line of Mermaid, indented as the document writes it. A label here has been made safe
    /// by [`label`].
    pub fn line(&self) -> String {
        match self {
            Form::Flowchart(direction) => format!("flowchart {direction}"),
            Form::Node { id, shape, label } => match shape {
                Shape::Rounded => format!("    {id}([\"{label}\"])"),
                Shape::Box => format!("    {id}[\"{label}\"]"),
                Shape::Hexagon => format!("    {id}{{{{\"{label}\"}}}}"),
                Shape::Slanted => format!("    {id}[/\"{label}\"/]"),
            },
            Form::Arrow {
                from,
                to,
                line,
                label,
            } => {
                let arrow = match line {
                    Line::Solid => "-->",
                    Line::Thick => "==>",
                    Line::Dotted => "-.->",
                };
                match label {
                    Some(label) => format!("    {from} {arrow}|\"{label}\"| {to}"),
                    None => format!("    {from} {arrow} {to}"),
                }
            }
            Form::StateDiagram(direction) => format!("stateDiagram-v2\n    direction {direction}"),
            Form::State { id, label } => format!("    state \"{label}\" as {id}"),
            Form::Start { to, label } => format!("    [*] --> {to} : {label}"),
            Form::Transition { from, to, label } => format!("    {from} --> {to} : {label}"),
            Form::End { from } => format!("    {from} --> [*]"),
        }
    }
}

/// A diagram: its lines, in a fenced block of Mermaid.
pub fn fenced(forms: &[Form]) -> String {
    let mut out = String::from("```mermaid\n");
    for form in forms {
        out.push_str(&form.line());
        out.push('\n');
    }
    out.push_str("```\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_label_is_wrapped_between_words_and_refuses_what_mermaid_reads() {
        assert_eq!(
            label(
                &["Referred for middling score".to_string()],
                Quoting::Quoted
            ),
            Ok("Referred for middling<br/>score".to_string())
        );
        assert_eq!(
            label(
                &["Record payment".to_string(), "Paid".to_string()],
                Quoting::AfterColon
            ),
            Ok("Record payment<br/>Paid".to_string())
        );
        assert!(label(&["a: b".to_string()], Quoting::AfterColon).is_err());
        for bad in ["a\"b", "a[b", "a#b", "a;b", "a<b", "a|b"] {
            assert!(label(&[bad.to_string()], Quoting::Quoted).is_err(), "{bad}");
        }
    }
}
