//! The four transformations of text the document allows, and no other:
//!
//! - a name becomes words, split where its capitals or underscores stand ([`words`]), and the
//!   file of an aggregate is named by its words, written small and joined by `_`
//!   (`super::write::file_of`);
//! - a doc comment is copied as written (`crate::fields::doc_text`);
//! - a condition, a value or an expression is copied as written, in code type ([`code`]): the
//!   author's tokens printed with Rust's usual spacing, on one line; or, in a fenced block of
//!   code ([`code_block`]), on the lines the author broke it over, each indented as written from
//!   the least indented of them, and when the author wrote it on one line, with each arm of a
//!   `match` on a line of its own;
//! - a helper formula written by hand is copied as written, its lines as the author broke them,
//!   in a fenced block of code (`super::model::Helper::written`, which the tool cuts from the
//!   file).

use proc_macro2::{Delimiter, LineColumn, Spacing, Span, TokenStream, TokenTree};
use quote::ToTokens;

/// A name as words: `FailedWithAttemptsLeft` is "Failed with attempts left",
/// `paid_orders_are_packed` is "Paid orders are packed". The first word keeps its capital, the
/// others are written small.
pub fn words(name: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut current = String::new();
    for c in name.chars() {
        if c == '_' {
            if !current.is_empty() {
                parts.push(std::mem::take(&mut current));
            }
        } else if c.is_uppercase() && !current.is_empty() {
            parts.push(std::mem::take(&mut current));
            current.push(c);
        } else {
            current.push(c);
        }
    }
    if !current.is_empty() {
        parts.push(current);
    }
    let mut out = String::new();
    for (at, part) in parts.iter().enumerate() {
        if at > 0 {
            out.push(' ');
            out.push_str(&part.to_lowercase());
        } else {
            let mut chars = part.chars();
            if let Some(first) = chars.next() {
                out.extend(first.to_uppercase());
                out.push_str(&chars.as_str().to_lowercase());
            }
        }
    }
    out
}

/// A name as words, all written small, for the middle of a sentence: "payment provider".
pub fn small_words(name: &str) -> String {
    words(name).to_lowercase()
}

/// Words joined as a sentence lists them: "A", "A or B", "A, B or C".
pub fn listed(items: &[String], last: &str) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., final_one] => format!("{} {last} {final_one}", init.join(", ")),
    }
}

/// The author's text of anything that is tokens, on one line.
pub fn code(tokens: &impl ToTokens) -> String {
    print(&tokens.to_token_stream(), false, 0, &mut None)
}

/// The author's text of anything that is tokens, for a fenced block of code: on the lines the
/// author broke it over, or, written on one line, with each arm of a `match` on a line of its
/// own.
pub fn code_block(tokens: &impl ToTokens) -> String {
    let tokens = tokens.to_token_stream();
    match Layout::of(&tokens) {
        Some(layout) => {
            let printed = print(&tokens, true, 0, &mut Some(layout));
            printed
                .lines()
                .map(str::trim_end)
                .collect::<Vec<_>>()
                .join("\n")
        }
        None => print(&tokens, true, 0, &mut None),
    }
}

/// The lines an author broke an expression over, as its tokens' places say: the line the last
/// token printed ends on, and the indentation each line keeps. A line is indented as written
/// from the least indented line after the first; when no line after the first opens with a
/// closing delimiter, every one of them is a continuation, and keeps four spaces more.
struct Layout {
    line: usize,
    base: usize,
    hanging: usize,
}

impl Layout {
    /// The layout of tokens written over more than one line; `None` for tokens on one line, or
    /// whose places are not known.
    fn of(tokens: &TokenStream) -> Option<Layout> {
        let mut places = Vec::new();
        places_of(tokens, &mut places);
        let first = places.first()?.0;
        if first.line == 0 {
            return None;
        }
        let mut line = first.line;
        let mut openers = Vec::new();
        for (start, end, closes) in &places {
            if start.line > line {
                openers.push((start.column, *closes));
            }
            line = line.max(end.line);
        }
        let base = openers.iter().map(|(column, _)| *column).min()?;
        let hanging = if openers.iter().any(|(_, closes)| *closes) {
            0
        } else {
            4
        };
        Some(Layout {
            line: first.line,
            base,
            hanging,
        })
    }

    /// Where a token printed at `mark` of `out` stands: on a later line than the last, its text
    /// goes on a new line of its own, indented as the author's.
    fn place(&mut self, out: &mut String, mark: usize, span: Span) {
        let (start, end) = (span.start(), span.end());
        if start.line > self.line {
            let text = out[mark..].trim_start().to_string();
            out.truncate(mark);
            self.break_line(out, start);
            out.push_str(&text);
        }
        self.line = self.line.max(end.line);
    }

    /// A new line in `out` for what stands at `at`, indented as the author's.
    fn break_line(&mut self, out: &mut String, at: LineColumn) {
        let kept = out.trim_end().len();
        out.truncate(kept);
        out.push('\n');
        let indent = at.column.saturating_sub(self.base) + self.hanging;
        out.push_str(&" ".repeat(indent));
        self.line = at.line;
    }
}

/// The places of a stream's tokens in order, each `(start, end, closes)`: every leaf, and each
/// group's opening and closing delimiter, the closing one marked.
fn places_of(tokens: &TokenStream, out: &mut Vec<(LineColumn, LineColumn, bool)>) {
    for tree in tokens.clone() {
        match &tree {
            TokenTree::Group(group) => {
                let delimited = group.delimiter() != Delimiter::None;
                if delimited {
                    let open = group.span_open();
                    out.push((open.start(), open.end(), false));
                }
                places_of(&group.stream(), out);
                if delimited {
                    let close = group.span_close();
                    out.push((close.start(), close.end(), true));
                }
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
                let span = tree.span();
                out.push((span.start(), span.end(), false));
            }
        }
    }
}

/// What the last token printed was, for the space before the next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Last {
    Start,
    /// A name that is a keyword after which an operator is a prefix (`if !x`).
    Keyword,
    Word,
    /// A punctuation mark after which no space is written (`.`, `::`, `#`, a prefix `!`, `&`,
    /// `-`, the `|` that opens a closure's parameters).
    Tight,
    /// A joint punctuation mark: the next mark belongs to it (`=` of `==`).
    Joint,
    /// A punctuation mark after which a space is written.
    Spaced,
    Group,
}

const KEYWORDS: [&str; 9] = [
    "if", "else", "match", "return", "in", "forall", "exists", "move", "let",
];

fn print(tokens: &TokenStream, broken: bool, depth: usize, layout: &mut Option<Layout>) -> String {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let mut out = String::new();
    let mut last = Last::Start;
    let mut closure_open = false;
    for (at, tree) in trees.iter().enumerate() {
        let mark = out.len();
        match tree {
            TokenTree::Ident(ident) => {
                if matches!(
                    last,
                    Last::Word | Last::Keyword | Last::Group | Last::Spaced
                ) {
                    out.push(' ');
                }
                let word = ident.to_string();
                out.push_str(&word);
                last = if KEYWORDS.contains(&word.as_str()) {
                    Last::Keyword
                } else {
                    Last::Word
                };
            }
            TokenTree::Literal(literal) => {
                if matches!(
                    last,
                    Last::Word | Last::Keyword | Last::Group | Last::Spaced
                ) {
                    out.push(' ');
                }
                out.push_str(&literal.to_string());
                last = Last::Word;
            }
            TokenTree::Punct(punct) => {
                let c = punct.as_char();
                let prefix_position = matches!(
                    last,
                    Last::Start | Last::Keyword | Last::Spaced | Last::Tight
                );
                let next_is_punct = matches!(trees.get(at + 1), Some(TokenTree::Punct(_)));
                if last == Last::Joint {
                    out.push(c);
                    last = if punct.spacing() == Spacing::Joint && next_is_punct {
                        Last::Joint
                    } else if c == ':' || c == '.' {
                        // The second `:` of `::`, or the second `.` of `..before`.
                        Last::Tight
                    } else {
                        Last::Spaced
                    };
                    continue;
                }
                let joint = punct.spacing() == Spacing::Joint && next_is_punct;
                match c {
                    ',' | ';' => {
                        out.push(c);
                        last = Last::Spaced;
                    }
                    '.' if matches!(last, Last::Word | Last::Group) && !joint => {
                        out.push('.');
                        last = Last::Tight;
                    }
                    ':' if joint => {
                        out.push(':');
                        last = Last::Joint;
                    }
                    ':' => {
                        out.push(':');
                        last = Last::Spaced;
                    }
                    '#' => {
                        if last != Last::Start && last != Last::Tight {
                            out.push(' ');
                        }
                        out.push('#');
                        last = Last::Tight;
                    }
                    '!' if last == Last::Word
                        && matches!(trees.get(at + 1), Some(TokenTree::Group(_))) =>
                    {
                        // A macro: `seq![..]`.
                        out.push('!');
                        last = Last::Tight;
                    }
                    '!' | '&' | '-' | '*' if prefix_position && !joint => {
                        if !matches!(last, Last::Start | Last::Tight) {
                            out.push(' ');
                        }
                        out.push(c);
                        last = Last::Tight;
                    }
                    '|' if !joint && (closure_open || prefix_position) => {
                        if closure_open {
                            out.push('|');
                            closure_open = false;
                            last = Last::Spaced;
                        } else {
                            if !matches!(last, Last::Start | Last::Tight) {
                                out.push(' ');
                            }
                            out.push('|');
                            closure_open = true;
                            last = Last::Tight;
                        }
                    }
                    _ => {
                        if !matches!(last, Last::Start | Last::Tight) {
                            out.push(' ');
                        }
                        out.push(c);
                        last = if joint { Last::Joint } else { Last::Spaced };
                    }
                }
            }
            TokenTree::Group(group) => {
                let inner = group.stream();
                match group.delimiter() {
                    Delimiter::Parenthesis | Delimiter::Bracket => {
                        let tight = matches!(last, Last::Word | Last::Group | Last::Tight);
                        if !tight && last != Last::Start {
                            out.push(' ');
                        }
                        let (open, close) = if group.delimiter() == Delimiter::Parenthesis {
                            ('(', ')')
                        } else {
                            ('[', ']')
                        };
                        out.push(open);
                        opened(layout, &mut out, mark, group);
                        let printed = print(&inner, broken, depth, layout);
                        let apart = closes_apart(layout, group);
                        // A list's last comma, which an author writes where its entries stand a
                        // line each, says nothing on one line; a tuple's of one stays, `(x,)`.
                        out.push_str(if close == ']' && !apart {
                            printed.strip_suffix(',').unwrap_or(&printed)
                        } else {
                            &printed
                        });
                        closed(layout, &mut out, group, apart);
                        out.push(close);
                    }
                    Delimiter::Brace => {
                        if last != Last::Start && last != Last::Tight {
                            out.push(' ');
                        }
                        if inner.is_empty() {
                            out.push_str("{}");
                            opened(layout, &mut out, mark, group);
                        } else if broken && layout.is_none() && holds_arms(&inner) {
                            out.push_str(&arms(&inner, depth + 1));
                        } else {
                            out.push('{');
                            opened(layout, &mut out, mark, group);
                            let printed = print(&inner, broken, depth, layout);
                            let apart = closes_apart(layout, group);
                            if !printed.starts_with('\n') {
                                out.push(' ');
                            }
                            out.push_str(if apart {
                                &printed
                            } else {
                                printed.strip_suffix(',').unwrap_or(&printed)
                            });
                            closed(layout, &mut out, group, apart);
                            if !apart {
                                out.push(' ');
                            }
                            out.push('}');
                        }
                    }
                    Delimiter::None => {
                        if matches!(
                            last,
                            Last::Word | Last::Keyword | Last::Group | Last::Spaced
                        ) {
                            out.push(' ');
                        }
                        out.push_str(&print(&inner, broken, depth, layout));
                    }
                }
                last = Last::Group;
                continue;
            }
        }
        if let Some(layout) = layout.as_mut() {
            layout.place(&mut out, mark, tree.span());
        }
    }
    out
}

/// A group's opening delimiter, printed at `mark` of `out`, placed on the author's line.
fn opened(layout: &mut Option<Layout>, out: &mut String, mark: usize, group: &proc_macro2::Group) {
    if let Some(layout) = layout.as_mut() {
        layout.place(out, mark, group.span_open());
    }
}

/// Whether a group's closing delimiter stands on a line after its last token, as the author
/// wrote it.
fn closes_apart(layout: &Option<Layout>, group: &proc_macro2::Group) -> bool {
    layout
        .as_ref()
        .is_some_and(|layout| group.span_close().start().line > layout.line)
}

/// A group's closing delimiter, about to be printed: on a line of its own when the author put it
/// there.
fn closed(layout: &mut Option<Layout>, out: &mut String, group: &proc_macro2::Group, apart: bool) {
    if let Some(layout) = layout.as_mut() {
        let close = group.span_close();
        if apart {
            layout.break_line(out, close.start());
        }
        layout.line = layout.line.max(close.end().line);
    }
}

/// Whether the inside of braces is the arms of a `match`: a `=>` at its own level.
fn holds_arms(inner: &TokenStream) -> bool {
    let trees: Vec<TokenTree> = inner.clone().into_iter().collect();
    trees.windows(2).any(|pair| {
        matches!((&pair[0], &pair[1]),
            (TokenTree::Punct(a), TokenTree::Punct(b))
                if a.as_char() == '=' && a.spacing() == Spacing::Joint && b.as_char() == '>')
    })
}

/// The arms of a `match`, each on a line of its own, indented.
fn arms(inner: &TokenStream, depth: usize) -> String {
    let mut pieces: Vec<TokenStream> = vec![TokenStream::new()];
    for tree in inner.clone() {
        let ends = matches!(&tree, TokenTree::Punct(p) if p.as_char() == ',');
        if let Some(last) = pieces.last_mut() {
            last.extend([tree]);
        }
        if ends {
            pieces.push(TokenStream::new());
        }
    }
    let indent = "    ".repeat(depth);
    let mut out = String::from("{\n");
    for piece in pieces.iter().filter(|p| !p.is_empty()) {
        out.push_str(&indent);
        out.push_str(&print(piece, true, depth, &mut None));
        out.push('\n');
    }
    out.push_str(&"    ".repeat(depth - 1));
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn printed(text: &str) -> String {
        let tokens: TokenStream = text.parse().expect("tokens");
        code(&tokens)
    }

    #[test]
    fn a_name_becomes_words() {
        assert_eq!(words("FailedWithAttemptsLeft"), "Failed with attempts left");
        assert_eq!(words("paid_orders_are_packed"), "Paid orders are packed");
        assert_eq!(words("Shop"), "Shop");
        assert_eq!(small_words("PaymentProvider"), "payment provider");
    }

    #[test]
    fn text_is_printed_as_rust_writes_it() {
        for text in [
            "command.payment == Payment::Succeeded",
            "order.attempts.more_than_one()",
            "Open { attempts: Attempts::THREE }",
            "forall |id: OrderId| (#[trigger] parcels.has(id) <==> (orders.has(id) && orders.at(id) is Paid)) && (parcels.has(id) ==> parcels.at(id) is Packed)",
            "command.amount > loan.outstanding",
            "command.by != (Party::Borrower { person: loan.borrower })",
            "Shop { orders: { OrderId(1) => Order::Paid }, parcels: {} }",
            "Shop { orders: { OrderId(1) => Order::Paid }, rest: empty }",
            "Shop { orders: { OrderId(7) => Order::Open { attempts: Attempts::TWO, ..before } } }",
            "members.any(|member| match member { Joined(joined) => joined.card == command.card, NotJoined => false })",
            "Some(Paid) | Some(Closed) | None",
            "if self > 0 { self - 1 } else { self }",
            "#![trigger people.has(a), people.has(b)] people.has(a)",
            "Collect::Collected { member, price }",
            "{ due, .. }",
            "order.attempts.count() + 1",
            "Settle(TillId::COUNTER) { amount: price }",
            "[Order(OrderId(7)): RecordPayment::Paid, Parcel(OrderId(7)): Pack::Packed]",
            "a - b",
            "-1",
        ] {
            assert_eq!(printed(text), text);
        }
    }

    fn in_a_block(text: &str) -> String {
        let tokens: TokenStream = text.parse().expect("tokens");
        code_block(&tokens)
    }

    /// In a block of code, an expression keeps the lines the author broke it over, each indented
    /// as written from the least indented; one written on one line stays as it is, with the arms
    /// of a `match` on lines of their own.
    #[test]
    fn a_block_of_code_keeps_the_authors_lines() {
        let written = "match applications.get(id) {\n            Some(Offered(application)) | Some(Accepted(application))\n            | Some(Expired(application)) =>\n                (command.open_loans == OpenLoans::HasOne) == loans.any(|loan| match loan {\n                    Outstanding(open) => open.borrower == application.applicant,\n                    NotOpened | Closed => false,\n                }),\n            // Nobody applied.\n            Some(NotApplied) | None => true,\n        }";
        assert_eq!(
            in_a_block(written),
            "match applications.get(id) {\n    Some(Offered(application)) | Some(Accepted(application))\n    | Some(Expired(application)) =>\n        (command.open_loans == OpenLoans::HasOne) == loans.any(|loan| match loan {\n            Outstanding(open) => open.borrower == application.applicant,\n            NotOpened | Closed => false,\n        }),\n    Some(NotApplied) | None => true,\n}"
        );
        // A line that continues the one before keeps its indentation beside the first.
        assert_eq!(
            in_a_block("command.a == Taken\n        && people.any(|p| p.pan == command.pan)"),
            "command.a == Taken\n    && people.any(|p| p.pan == command.pan)"
        );
        assert_eq!(
            in_a_block("match x { A => 1, B => 2 }"),
            "match x {\n    A => 1,\n    B => 2\n}"
        );
        assert_eq!(
            in_a_block("command.payment == Payment::Succeeded"),
            "command.payment == Payment::Succeeded"
        );
    }

    /// The last comma of braces or of a list, written where the entries stand a line each, is
    /// left out on one line; a tuple of one keeps its own.
    #[test]
    fn a_last_comma_is_left_out_on_one_line() {
        assert_eq!(
            printed(
                "Lender { applications: { ApplicationId(10) => Application::Offered { due: Day(109), }, }, }"
            ),
            "Lender { applications: { ApplicationId(10) => Application::Offered { due: Day(109) } } }"
        );
        assert_eq!(
            printed("[AskKyc(ApplicationId(10)), WakeOn(ApplicationId(10), Day(107)),]"),
            "[AskKyc(ApplicationId(10)), WakeOn(ApplicationId(10), Day(107))]"
        );
        assert_eq!(printed("(id,)"), "(id,)");
    }
}
