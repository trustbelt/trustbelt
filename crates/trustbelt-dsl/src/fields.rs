//! The fields of a block: each one written, in a fixed order, and an error that names the one
//! left out, says what it decides and shows how to write it.

use proc_macro2::{Delimiter, Group, Span, TokenStream, TokenTree};
use syn::buffer::Cursor;
use syn::parse::ParseStream;
use syn::{Attribute, Ident, Token};

/// A field of a block: its name, what it decides, and an example of it.
pub struct Field {
    pub key: &'static str,
    pub decides: &'static str,
    pub example: &'static str,
}

/// One block being read: which macro, and the name of what it declares.
pub struct Block {
    pub macro_name: &'static str,
    pub name: String,
    pub fields: &'static [Field],
}

impl Block {
    fn field(&self, key: &str) -> &Field {
        match self.fields.iter().find(|field| field.key == key) {
            Some(field) => field,
            None => panic!("{key} is not a field of `{}!`", self.macro_name),
        }
    }

    fn order(&self) -> String {
        let keys: Vec<String> = self.fields.iter().map(|f| format!("`{}`", f.key)).collect();
        keys.join(", ")
    }

    /// The last sentence of a message about a field: every field is written, in this order, and
    /// one whose words say it is written only in some case (`later` of a scenario) only then.
    fn every_field(&self) -> String {
        let only: Vec<String> = self
            .fields
            .iter()
            .filter_map(|f| {
                let (_, case) = f.decides.split_once("written only ")?;
                Some(format!("`{}` only {case}", f.key))
            })
            .collect();
        let only = if only.is_empty() {
            String::new()
        } else {
            format!("; {}", only.join(", "))
        };
        format!(
            "Nothing is left out and nothing is by default: every field is written, in this \
             order: {}{only}",
            self.order()
        )
    }

    /// The message for a field that is not written where it belongs.
    pub fn missing(&self, key: &str) -> String {
        let field = self.field(key);
        format!(
            "`{}!` for `{}` has no `{}` here: {}. Write it, for example:\n    {}\n{}",
            self.macro_name,
            self.name,
            key,
            field.decides,
            field.example,
            self.every_field()
        )
    }

    /// The message for another field of the block, `found`, written where `key` belongs: a field
    /// that comes before `key` is written a second time, one that comes after it is written
    /// before `key`, which is left out or stands later.
    fn misplaced(&self, key: &str, found: &str) -> String {
        let field = self.field(key);
        let index = |name: &str| self.fields.iter().position(|f| f.key == name);
        let said = if index(found) < index(key) {
            format!("where `{found}` is written a second time: each field is written once")
        } else {
            format!("where `{found}` is written: `{key}` is left out, or written after `{found}`")
        };
        format!(
            "`{}!` for `{}` has no `{key}` here, {said}. `{key}` holds {}; write it here, for \
             example:\n    {}\n{}",
            self.macro_name,
            self.name,
            field.decides,
            field.example,
            self.every_field()
        )
    }

    /// Reads the name of the field `key`, of one word or of several (`steps left`), refusing
    /// anything else in its place; it gives the first word, where the field is reported.
    pub fn key(&self, input: ParseStream<'_>, key: &str) -> syn::Result<Ident> {
        if is_key(input, key) {
            use syn::ext::IdentExt;
            let first = Ident::parse_any(input)?;
            for _ in key.split(' ').skip(1) {
                let _next = Ident::parse_any(input)?;
            }
            Ok(first)
        } else if let Some(found) = self.fields.iter().find(|f| is_key(input, f.key)) {
            Err(here(input, self.misplaced(key, found.key)))
        } else {
            Err(here(input, self.missing(key)))
        }
    }

    /// Reads `key:`.
    pub fn key_colon(&self, input: ParseStream<'_>, key: &str) -> syn::Result<Ident> {
        let name = self.key(input, key)?;
        let _colon: Token![:] = self
            .place(key)
            .token(input, &format!("`:` after `{key}`"))?;
        Ok(name)
    }

    /// The place of the field `key`, with its example.
    pub fn place(&self, key: &str) -> Place {
        Place::new(
            self.macro_name,
            format!("in `{key}` of `{}`", self.name),
            self.field(key).example,
        )
    }

    /// The end of the block: nothing may follow its last field.
    pub fn end(&self, input: ParseStream<'_>) -> syn::Result<()> {
        if input.is_empty() {
            Ok(())
        } else {
            Err(here(
                input,
                format!(
                    "`{}!` for `{}` has nothing after its last field; the fields are, in this order: {}",
                    self.macro_name,
                    self.name,
                    self.order()
                ),
            ))
        }
    }
}

/// A place in a block where its parser reads the author's text: the block's macro, the part of
/// the block the place is in, in the block's words (in a row of `steps left`), and that part written as
/// the block accepts it. Every token the parser expects is read through a place, so that a token
/// left out or mistyped is refused with what the block wanted there and an example of the line,
/// and an error of `syn` inside the author's Rust (an expression, a type, a pattern) says which
/// part of the block it stands in.
#[derive(Clone)]
pub struct Place {
    block: &'static str,
    part: String,
    example: String,
}

impl Place {
    /// The place `part` of the block `block` (`aggregate`), with `example`, the part written.
    pub fn new(block: &'static str, part: impl Into<String>, example: impl Into<String>) -> Place {
        Place {
            block,
            part: part.into(),
            example: example.into(),
        }
    }

    /// The part of the block, in its words: in a row of `steps left` of `Order`.
    pub fn part(&self) -> &str {
        &self.part
    }

    /// Another place of the same block.
    pub fn at(&self, part: impl Into<String>, example: impl Into<String>) -> Place {
        Place::new(self.block, part, example)
    }

    /// The refusal of what stands at the next token, where `wanted` belongs: what the block wants,
    /// in its words (`` `=>` after the states ``), what is written instead, and the example.
    pub fn refused(&self, input: ParseStream<'_>, wanted: &str) -> syn::Error {
        let found = match shown(input) {
            Some(found) => format!(", not `{found}`"),
            None => String::new(),
        };
        here(
            input,
            format!(
                "`{}!`, {}: write {wanted}{found}. For example:\n    {}",
                self.block, self.part, self.example
            ),
        )
    }

    /// Reads a token of the block's grammar, a punctuation (`Token![=>]`) or a keyword of Rust the
    /// block takes (`Token![while]`), or refuses what stands there.
    pub fn token<T: syn::parse::Parse>(
        &self,
        input: ParseStream<'_>,
        wanted: &str,
    ) -> syn::Result<T> {
        if input.fork().parse::<T>().is_ok() {
            input.parse()
        } else {
            Err(self.refused(input, wanted))
        }
    }

    /// Reads a name: of what the block declares, or of what it names.
    pub fn name(&self, input: ParseStream<'_>, wanted: &str) -> syn::Result<Ident> {
        self.token(input, wanted)
    }

    /// Reads the word `word` of the block's grammar.
    pub fn word(&self, input: ParseStream<'_>, word: &str, wanted: &str) -> syn::Result<Ident> {
        if is_word(input, word) {
            input.parse()
        } else {
            Err(self.refused(input, wanted))
        }
    }

    /// Refuses anything but a group in `delimiter` at the next token; the caller then reads it
    /// with `syn::braced!`, `syn::parenthesized!` or `syn::bracketed!`.
    pub fn group(
        &self,
        input: ParseStream<'_>,
        delimiter: proc_macro2::Delimiter,
        wanted: &str,
    ) -> syn::Result<()> {
        if input.cursor().group(delimiter).is_some() {
            Ok(())
        } else {
            Err(self.refused(input, wanted))
        }
    }

    /// Refuses anything after the last token this part reads, where a group ends.
    pub fn ended(&self, input: ParseStream<'_>, wanted: &str) -> syn::Result<()> {
        if input.is_empty() {
            Ok(())
        } else {
            Err(self.refused(input, wanted))
        }
    }

    /// Reads the author's Rust, an expression, a type or a pattern, with `parse`: an error of
    /// `syn` inside it stays in `syn`'s words and says which part of the block it stands in.
    pub fn rust<T>(
        &self,
        input: ParseStream<'_>,
        parse: impl FnOnce(ParseStream<'_>) -> syn::Result<T>,
    ) -> syn::Result<T> {
        parse(input).map_err(|error| self.in_rust(error))
    }

    /// An expression of the author's.
    pub fn expr(&self, input: ParseStream<'_>) -> syn::Result<syn::Expr> {
        self.rust(input, |input| input.parse())
    }

    /// A type of the author's.
    pub fn ty(&self, input: ParseStream<'_>) -> syn::Result<syn::Type> {
        self.rust(input, |input| input.parse())
    }

    /// An error of `syn` in the author's Rust, said where in the block it stands: each of its
    /// messages, at its place.
    pub fn in_rust(&self, error: syn::Error) -> syn::Error {
        let mut out: Option<syn::Error> = None;
        for each in error {
            let said = each.to_string();
            let placed = if said.starts_with('`') {
                // Already a message of a block.
                each
            } else {
                syn::Error::new(
                    each.span(),
                    format!(
                        "`{}!`, {}: {}. For example:\n    {}",
                        self.block,
                        self.part,
                        shorter(&said),
                        self.example
                    ),
                )
            };
            match &mut out {
                Some(out) => out.combine(placed),
                None => out = Some(placed),
            }
        }
        match out {
            Some(out) => out,
            None => syn::Error::new(
                Span::call_site(),
                format!("`{}!`, {}", self.block, self.part),
            ),
        }
    }
}

/// `syn`'s message, with the long lists it gives of what may begin a type or a pattern said in a
/// word.
fn shorter(said: &str) -> String {
    const LISTS: [(&str, &str); 2] = [
        (
            "expected one of: `for`, parentheses, `fn`",
            "expected a type",
        ),
        (
            "expected one of: identifier, `::`, `<`, `_`, literal",
            "expected a pattern",
        ),
    ];
    for (list, word) in LISTS {
        if let Some(at) = said.find(list) {
            return format!("{}{word}", &said[..at]);
        }
    }
    said.to_string()
}

/// The next token, as a message shows it: a punctuation of several characters whole (`=>`), a
/// group by its delimiters (`{ .. }`), a long literal cut short; none where nothing follows.
fn shown(input: ParseStream<'_>) -> Option<String> {
    let mut cursor = input.cursor();
    let mut text = String::new();
    loop {
        let (tree, next) = cursor.token_tree()?;
        match &tree {
            TokenTree::Punct(punct) => {
                text.push(punct.as_char());
                if punct.spacing() == proc_macro2::Spacing::Joint
                    && matches!(next.token_tree(), Some((TokenTree::Punct(_), _)))
                {
                    cursor = next;
                    continue;
                }
                return Some(text);
            }
            TokenTree::Group(group) => {
                return Some(
                    match group.delimiter() {
                        proc_macro2::Delimiter::Brace => "{ .. }",
                        proc_macro2::Delimiter::Parenthesis => "( .. )",
                        proc_macro2::Delimiter::Bracket => "[ .. ]",
                        proc_macro2::Delimiter::None => "..",
                    }
                    .to_string(),
                );
            }
            TokenTree::Ident(_) | TokenTree::Literal(_) => {
                let written = tree.to_string();
                return Some(if written.chars().count() > 24 {
                    let cut: String = written.chars().take(20).collect();
                    format!("{cut} ..")
                } else {
                    written
                });
            }
        }
    }
}

/// An error at the next token, or where the group ends when nothing follows: `syn`'s
/// `ParseStream::error` would put its own words before the message there.
pub fn here(input: ParseStream<'_>, message: impl std::fmt::Display) -> syn::Error {
    syn::Error::new(input.span(), message)
}

/// Whether the next token is the word `word`.
pub fn is_word(input: ParseStream<'_>, word: &str) -> bool {
    input
        .fork()
        .parse::<Ident>()
        .is_ok_and(|found| found == word)
}

/// Whether the next tokens are the words of `key`, one (`initial`) or several (`steps left`), a
/// keyword Rust reserves among them (`may become`).
pub fn is_key(input: ParseStream<'_>, key: &str) -> bool {
    use syn::ext::IdentExt;
    let ahead = input.fork();
    key.split(' ')
        .all(|word| Ident::parse_any(&ahead).is_ok_and(|found| found == word))
}

/// Reads the word `word`, or fails with `message`.
pub fn word(input: ParseStream<'_>, word: &str, message: &str) -> syn::Result<Ident> {
    if is_word(input, word) {
        input.parse()
    } else {
        Err(here(input, message))
    }
}

/// What ends an entry of a block: the `,` of most, or the `;` that ends the head of a command, a
/// row of `examples` and a command of `commands`. One way: the other mark is refused there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ends {
    Comma,
    Semicolon,
}

/// Reads the mark that ends the entry begun at `begin`, the last of a list too; refuses an entry
/// without it, or with the other mark, showing the entry as written with its mark.
pub fn end_of_entry(input: ParseStream<'_>, begin: Cursor<'_>, ends: Ends) -> syn::Result<()> {
    let (mark, other) = match ends {
        Ends::Comma => (",", ";"),
        Ends::Semicolon => (";", ","),
    };
    let written = |input: ParseStream<'_>| {
        let mut tokens = TokenStream::new();
        let mut at = begin;
        let end = input.cursor();
        // The doc comments of the entry are not shown.
        while let Some((hash, after)) = at.punct()
            && hash.as_char() == '#'
            && let Some((_, _, next)) = after.group(Delimiter::Bracket)
        {
            at = next;
        }
        let mut last = None;
        while at < end {
            match at.token_tree() {
                Some((tree, next)) => {
                    last = Some(tree.span());
                    tokens.extend([tree]);
                    at = next;
                }
                None => break,
            }
        }
        (crate::document::text::code(&tokens), last)
    };
    match ends {
        Ends::Comma if input.peek(Token![,]) => {
            let _comma: Token![,] = input.parse()?;
            Ok(())
        }
        Ends::Semicolon if input.peek(Token![;]) => {
            let _semi: Token![;] = input.parse()?;
            Ok(())
        }
        _ if input.peek(Token![,]) || input.peek(Token![;]) => Err(here(
            input,
            format!(
                "a `{mark}` ends this entry, not a `{other}`: write `{}{mark}`",
                written(input).0
            ),
        )),
        _ => {
            // At the end of the entry, where the mark is missing, and not at what follows it.
            let (text, last) = written(input);
            let message = format!("a `{mark}` ends each entry, the last too: write `{text}{mark}`");
            Err(match last {
                Some(span) => syn::Error::new(span, message),
                None => here(input, message),
            })
        }
    }
}

/// After an entry that ends in braces (`Order(id) { .. }`), refuses a `,` or a `;`: the closing
/// brace ends it, as it ends `events { .. }`.
pub fn end_of_group(input: ParseStream<'_>) -> syn::Result<()> {
    if input.peek(Token![,]) || input.peek(Token![;]) {
        return Err(here(
            input,
            "an entry that ends in braces ends there, as `events { .. }` does: delete this mark",
        ));
    }
    Ok(())
}

/// The doc comments of an item, which the block passes on to what it becomes.
pub fn docs(input: ParseStream<'_>) -> syn::Result<Vec<Attribute>> {
    let attributes = input.call(Attribute::parse_outer)?;
    for attribute in &attributes {
        if !attribute.path().is_ident("doc") {
            return Err(syn::Error::new_spanned(
                attribute,
                "a block takes doc comments and no other attribute",
            ));
        }
    }
    Ok(attributes)
}

/// Whether the tokens name `ident` anywhere.
pub fn uses(tokens: &TokenStream, ident: &Ident) -> bool {
    tokens.clone().into_iter().any(|tree| match tree {
        TokenTree::Ident(found) => found == *ident,
        TokenTree::Group(group) => uses(&group.stream(), ident),
        TokenTree::Punct(_) | TokenTree::Literal(_) => false,
    })
}

/// A name the block writes for itself beside the author's text (a parameter, a binding, the name
/// of what a function gives): made at the site of the macro, where the author's text cannot name
/// it, so that a name of the author's that is spelled the same neither reads it nor hides it. In a
/// context written in parts, whose author's tokens are given the hygiene of the call that gathers
/// them, it is still the block's own: it is made by that call, at its macro's site.
pub fn own(name: &str) -> Ident {
    Ident::new(name, Span::mixed_site())
}

/// The block's own name, as `own` makes it, at the place of `at` in the author's text: what the
/// compiler or Verus says of it is said at that line, as of the author's tokens around it.
pub fn own_at(name: &str, at: Span) -> Ident {
    Ident::new(name, Span::mixed_site().located_at(at))
}

/// Refuses `self` and `Self` in the text of a block other than `value_objects!`: the block writes
/// the functions the author's text stands in, and there `self` and `Self` would be what the block
/// holds (the aggregate, the context, the unit of work), not a name of the author's. A path that
/// starts at the current module, `self::..`, is a path and not the value. `instead` says what the
/// block's text reads in their place.
pub fn no_self(tokens: &TokenStream, macro_name: &str, instead: &str) -> syn::Result<()> {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(name) if name == "self" || name == "Self" => {
                let a_path = name == "self"
                    && matches!(trees.get(at + 1), Some(TokenTree::Punct(p)) if p.as_char() == ':');
                if !a_path {
                    return Err(syn::Error::new(
                        name.span(),
                        format!(
                            "`{name}` names nothing of yours in `{macro_name}!`: the block writes \
                             the functions your text stands in, and there `{name}` would be what \
                             the block holds, not what you wrote. {instead}"
                        ),
                    ));
                }
            }
            TokenTree::Group(group) => no_self(&group.stream(), macro_name, instead)?,
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
    Ok(())
}

/// The forms of a closure over a list, for the messages.
const OVER_A_LIST: &str = "`lines.all(|line: Line| line.quantity.at_least_one())`, \
                           `lines.any(|line: Line| line.item == command.item)`, and for a sum, \
                           from a start and by an operation of the total, \
                           `lines.sum(Quantity::NONE, |total: Quantity, line: Line| \
                           total.plus(line.quantity))`";

/// The form of `.without`, for the messages.
const WITHOUT: &str = "`lines.without(|line: Line| line.item == command.item)`";

/// The form of `.replacing`, for the messages: the tool hire's, whose replacement is a record.
const REPLACING: &str = "`rack.tools.replacing(|held: Tool| held.id == command.tool, |held: Tool| \
                         Tool { id: held.id, rate: command.rate })`";

/// The form of `.first`, for the messages: the tool hire's, where a tool not on the rack is read
/// as one already at the new rate.
pub(crate) const FIRST: &str = "`rack.tools.first(|held: Tool| held.id == command.tool, Tool { id: \
                                command.tool, rate: command.rate })`";

/// The operations of a list that take a closure.
const OVER_A_LIST_NAMES: [&str; 6] = ["all", "any", "sum", "without", "replacing", "first"];

/// Refuses a closure given to `.all`, `.any`, `.sum`, `.without` or `.replacing` whose parameters
/// do not each name their type, or that takes the wrong number of them, or a second closure
/// missing from `.replacing`: the block writes each twice, as code and as a formula, and the
/// formula's parameters must say their type, as a `forall` does. `tables` are the tables a fact
/// walks with `.any`, `members.any(|member| match member { .. })`, where the block knows the type
/// and the closure names none; a bare name is a table when `tables` holds it.
pub fn typed_closures(tokens: &TokenStream, tables: &[Ident]) -> syn::Result<()> {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        let TokenTree::Group(group) = tree else {
            continue;
        };
        let dot = at.checked_sub(2).map(|before| &trees[before]);
        let called = at.checked_sub(1).map(|before| &trees[before]);
        let over = match (dot, called) {
            (Some(TokenTree::Punct(dot)), Some(TokenTree::Ident(name)))
                if dot.as_char() == '.'
                    && OVER_A_LIST_NAMES.contains(&name.to_string().as_str())
                    && group.delimiter() == proc_macro2::Delimiter::Parenthesis =>
            {
                Some(name.clone())
            }
            _ => None,
        };
        if let Some(name) = over {
            // A table a fact walks: a bare name, not read through a `.`.
            let table = at >= 3
                && matches!(&trees[at - 3], TokenTree::Ident(receiver) if tables.contains(receiver))
                && !(at >= 4
                    && matches!(&trees[at - 4], TokenTree::Punct(p) if p.as_char() == '.'));
            if !table {
                closure_over_a_list(&name, group)?;
            }
        }
        typed_closures(&group.stream(), tables)?;
    }
    Ok(())
}

/// Refuses the arguments of `.all(..)`, `.any(..)`, `.sum(..)`, `.without(..)` or
/// `.replacing(..)` where a closure in them does not name the type of each parameter, takes too
/// many or too few, or where `.replacing` is not given its two closures.
fn closure_over_a_list(name: &Ident, group: &proc_macro2::Group) -> syn::Result<()> {
    use syn::parse::Parser;
    let Ok(arguments) = syn::punctuated::Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated
        .parse2(group.stream())
    else {
        return Ok(());
    };
    let closures: Vec<&syn::ExprClosure> = arguments
        .iter()
        .filter_map(|a| match a {
            syn::Expr::Closure(closure) => Some(closure),
            _ => None,
        })
        .collect();
    let Some(first) = closures.first() else {
        return Ok(());
    };
    let forms = match name.to_string().as_str() {
        "without" => WITHOUT,
        "replacing" => REPLACING,
        "first" => FIRST,
        _ => OVER_A_LIST,
    };
    if name == "replacing" {
        let both = arguments.len() == 2 && closures.len() == 2;
        if !both || closures.iter().any(|closure| closure.inputs.len() != 1) {
            let at = closures
                .iter()
                .find(|closure| closure.inputs.len() != 1)
                .map_or(first.or1_token.span, |closure| closure.or1_token.span);
            return Err(syn::Error::new(
                at,
                format!(
                    "`.replacing` over a list takes two closures of an element: the condition an \
                     element to replace satisfies, then what replaces it, an element of the same \
                     list, as in {REPLACING}"
                ),
            ));
        }
    } else if name == "first" {
        let closure_first = matches!(arguments.first(), Some(syn::Expr::Closure(_)));
        if !closure_first || arguments.len() != 2 || closures.len() != 1 || first.inputs.len() != 1
        {
            return Err(syn::Error::new(
                first.or1_token.span,
                format!(
                    "`.first` over a list takes a closure of an element, the condition the element \
                     read satisfies, then the element it gives where none does: nothing is given \
                     by default, so the decision writes it, as in {FIRST}"
                ),
            ));
        }
    } else {
        let wanted = if name == "sum" { 2 } else { 1 };
        let what = if name == "sum" {
            "the total so far and an element"
        } else {
            "an element"
        };
        if first.inputs.len() != wanted || arguments.len() != wanted {
            return Err(syn::Error::new(
                first.or1_token.span,
                format!(
                    "`.{name}` over a list takes {}a closure of {what}: {forms}",
                    if name == "sum" { "the start and " } else { "" }
                ),
            ));
        }
    }
    for input in closures.iter().flat_map(|closure| closure.inputs.iter()) {
        let typed = matches!(input, syn::Pat::Type(typed) if matches!(typed.pat.as_ref(), syn::Pat::Ident(_)));
        if !typed {
            return Err(syn::Error::new_spanned(
                input,
                format!(
                    "a closure over a list names the type of what it binds, as a `forall` does: \
                     the block writes it as code and as a formula, and the formula is told the \
                     type here. Write {forms}"
                ),
            ));
        }
    }
    Ok(())
}

/// A name made of others, at the span of the first. A part written raw (`r#Parcel`) gives the
/// name it stands for (`ParcelEvent`).
pub fn joined(span: Span, parts: &[&dyn std::fmt::Display]) -> Ident {
    let text: String = parts
        .iter()
        .map(|part| {
            let part = part.to_string();
            part.strip_prefix("r#").map_or(part.clone(), str::to_string)
        })
        .collect();
    Ident::new(&text, span)
}

/// Refuses a name bound where an earlier binding of the same row is still seen: the second would
/// hide the first, and a condition that reads the name would read the one the author did not
/// mean (`Open(order) => itself(order): order.attempts <= order.attempts` compares a value
/// with itself).
pub fn not_hiding(seen: &[Ident], name: &Ident) -> syn::Result<()> {
    if name == "_" || !seen.iter().any(|earlier| earlier == name) {
        return Ok(());
    }
    if name == "command" {
        // In `decide` and in a fact the first `command` is the block's, not the author's.
        return Err(syn::Error::new(
            name.span(),
            "`command` is bound here where a `command` is already seen: in `decide` and in a \
             fact it is the name the block gives the command (`command.payment`), elsewhere a \
             name bound before it in this row; this one would hide it, so whatever reads \
             `command` would read only this one. Give it a name of its own, as in \
             `members.any(|member| ..)`",
        ));
    }
    Err(syn::Error::new(
        name.span(),
        format!(
            "`{name}` is bound here a second time in this row, which would hide the first \
             `{name}`: whatever reads `{name}` would read only the last; give each a name of its \
             own"
        ),
    ))
}

/// The names a pattern binds, in the order written: `Some(Joined(joined))` binds `joined`; a name
/// that starts with a capital is a variant or a constant, which binds nothing.
pub fn bound_in(pattern: &syn::Pat, out: &mut Vec<Ident>) {
    use syn::Pat;
    match pattern {
        Pat::Ident(ident) => {
            let name = ident.ident.to_string();
            if !name.starts_with(|c: char| c.is_uppercase()) {
                out.push(ident.ident.clone());
            }
            if let Some((_, inner)) = &ident.subpat {
                bound_in(inner, out);
            }
        }
        Pat::Or(or) => {
            if let Some(first) = or.cases.first() {
                bound_in(first, out);
            }
        }
        Pat::Paren(inner) => bound_in(&inner.pat, out),
        Pat::Reference(inner) => bound_in(&inner.pat, out),
        Pat::Slice(slice) => slice.elems.iter().for_each(|p| bound_in(p, out)),
        Pat::Struct(made) => made.fields.iter().for_each(|f| bound_in(&f.pat, out)),
        Pat::Tuple(tuple) => tuple.elems.iter().for_each(|p| bound_in(p, out)),
        Pat::TupleStruct(made) => made.elems.iter().for_each(|p| bound_in(p, out)),
        Pat::Type(typed) => bound_in(&typed.pat, out),
        Pat::Const(_)
        | Pat::Lit(_)
        | Pat::Macro(_)
        | Pat::Path(_)
        | Pat::Range(_)
        | Pat::Rest(_)
        | Pat::Verbatim(_)
        | Pat::Wild(_) => {}
        // `Pat` is not exhaustive: a pattern of a later `syn` binds nothing the block reads.
        _ => {}
    }
}

/// Refuses each name a pattern binds that hides one in `seen`, or that the pattern binds twice,
/// and adds them to `seen`.
pub fn binds(seen: &mut Vec<Ident>, pattern: &syn::Pat) -> syn::Result<()> {
    let mut bound = Vec::new();
    bound_in(pattern, &mut bound);
    for name in bound {
        not_hiding(seen, &name)?;
        seen.push(name);
    }
    Ok(())
}

/// Refuses a name written a second time in one list, at the second: `what` says which list, as in
/// "`errors`". A list keyed by a name holds each name once, so that nothing written is
/// silently dropped, merged or left to the compiler.
pub fn once<'a>(names: impl IntoIterator<Item = &'a Ident>, what: &str) -> syn::Result<()> {
    let mut seen: Vec<&Ident> = Vec::new();
    for name in names {
        if seen.contains(&name) {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "`{name}` is written twice in {what}: write each once; nothing written is \
                     dropped or merged without a word"
                ),
            ));
        }
        seen.push(name);
    }
    Ok(())
}

/// What `parse` reads, and the author's tokens it read, as written: the document generated from
/// the blocks shows a value as the author wrote it, before a block rewrites it as a formula.
pub fn written<T>(
    input: ParseStream<'_>,
    parse: impl FnOnce(ParseStream<'_>) -> syn::Result<T>,
) -> syn::Result<(T, TokenStream)> {
    let begin = input.cursor();
    let value = parse(input)?;
    let end = input.cursor();
    let mut tokens = TokenStream::new();
    let mut at = begin;
    while at < end {
        match at.token_tree() {
            Some((tree, next)) => {
                tokens.extend([tree]);
                at = next;
            }
            None => break,
        }
    }
    Ok((value, tokens))
}

/// The text of doc comments, each line without the one space `///` leaves, the lines joined by
/// a space; `None` when there is none.
pub fn doc_text(docs: &[Attribute]) -> Option<String> {
    let mut lines = Vec::new();
    for attribute in docs {
        if let syn::Meta::NameValue(pair) = &attribute.meta
            && let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(text),
                ..
            }) = &pair.value
        {
            let line = text.value();
            let line = line
                .strip_prefix(' ')
                .unwrap_or(&line)
                .trim_end()
                .to_string();
            lines.push(line);
        }
    }
    let joined = lines
        .iter()
        .map(|line| line.trim())
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join(" ");
    if joined.is_empty() {
        None
    } else {
        Some(joined)
    }
}

/// What a bare type of Rust says too little about to stand where a domain holds a value (nothing
/// by default): it has no name of the domain, so it mixes with every other of its kind.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Bare {
    /// `bool`: yes or no, not what either means.
    Flag,
    /// `()`: nothing at all, so that `Option<()>` is a `bool` by another name.
    Nothing,
    /// A machine integer or a float: a number that says nothing of what it counts.
    Integer,
    /// `nat` or `int`: a mathematical integer, which only a formula holds.
    Measure,
    /// `char`, `str` or `String`, or the frame's `Text` held bare: text, which a domain holds as
    /// a value of its own, `Address(Text);`.
    Text,
    /// A collection: the frame's `List` held bare, or `Vec`, `VecDeque`, `LinkedList`, `Seq`, an
    /// array or a slice, which a domain holds as a list of its own, `Lines(List<Line>, at most
    /// 10);`.
    List,
    /// A map: `Map`, `HashMap` or `BTreeMap` with what it maps, which a domain does not hold.
    Map,
    /// A set: `Set`, `HashSet` or `BTreeSet` with what it holds, which a domain does not hold.
    Set,
    /// A type of the standard library's clock, written through its module
    /// (`std::time::Instant`): a domain reads no clock, and the time arrives as a value.
    Time,
}

/// The machine integers a number of `value_objects!` may wrap.
pub const INTEGERS: [&str; 12] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
];

/// A bare type as written, where it is written: `bool`, `r#bool` or `()`.
pub struct Written {
    span: Span,
    text: String,
    plain: String,
}

impl Written {
    /// Where the bare type is written.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The type it names, spelled plain: `bool` for `r#bool`.
    pub fn plain(&self) -> &str {
        &self.plain
    }
}

impl std::fmt::Display for Written {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

/// What kind of bare type `name` is, if it is one. A raw identifier is the name it spells:
/// `r#bool` is `bool`.
pub fn bare_name(name: &Ident) -> Option<Bare> {
    use syn::ext::IdentExt;
    let text = name.unraw().to_string();
    if text == "bool" {
        Some(Bare::Flag)
    } else if INTEGERS.contains(&text.as_str()) || text == "f32" || text == "f64" {
        Some(Bare::Integer)
    } else if text == "nat" || text == "int" {
        Some(Bare::Measure)
    } else if text == "char" || text == "str" || text == "String" || text == "Text" {
        Some(Bare::Text)
    } else if ["List", "Vec", "VecDeque", "LinkedList", "Seq"].contains(&text.as_str()) {
        Some(Bare::List)
    } else {
        None
    }
}

/// What kind of bare type a segment of a path written with type arguments is, if it is a map or
/// a set. A type of `value_objects!` takes no type arguments, so `Map<..>` and `Set<..>` are never
/// a value of the domain, while a value may be called `Map` or `Set`.
fn bare_generic(name: &Ident) -> Option<Bare> {
    use syn::ext::IdentExt;
    let text = name.unraw().to_string();
    if ["Map", "HashMap", "BTreeMap"].contains(&text.as_str()) {
        Some(Bare::Map)
    } else if ["Set", "HashSet", "BTreeSet"].contains(&text.as_str()) {
        Some(Bare::Set)
    } else {
        None
    }
}

/// The first bare type written anywhere in `ty`, with its kind: at its top (`u8`), as a segment of
/// a path (`core::primitive::bool`), inside what the type is built of (`Option<bool>`, `(Day,
/// u8)`, `&u8`), spelled raw (`r#bool`), or the empty tuple, which holds nothing (`Option<()>`).
/// A collection is bare too: the frame's `Text` and `List` written where a value of the domain
/// stands, `Vec<..>`, an array or a slice, a map or a set (`Map<..>`, `HashSet<..>`), and a type
/// of the clock (`std::time::Instant`). A name the block cannot see into, a type of another crate
/// or of `vstd` that holds one, is not found.
pub fn bare_in(ty: &syn::Type) -> Option<(Written, Bare)> {
    use syn::Type;
    match ty {
        Type::Path(path) => {
            if let Some(qself) = &path.qself
                && let Some(found) = bare_in(&qself.ty)
            {
                return Some(found);
            }
            let segments: Vec<&syn::PathSegment> = path.path.segments.iter().collect();
            for (at, segment) in segments.iter().enumerate() {
                use syn::ext::IdentExt;
                let generic = matches!(segment.arguments, syn::PathArguments::AngleBracketed(_));
                // A type of the clock, written through its module: `std::time::Instant`.
                let kind = if at > 0 && segments[at - 1].ident.unraw() == "time" {
                    Some(Bare::Time)
                } else if generic {
                    bare_generic(&segment.ident).or_else(|| bare_name(&segment.ident))
                } else {
                    bare_name(&segment.ident)
                };
                if let Some(kind) = kind {
                    let written = Written {
                        span: segment.ident.span(),
                        text: segment.ident.to_string(),
                        plain: segment.ident.unraw().to_string(),
                    };
                    return Some((written, kind));
                }
                if let syn::PathArguments::AngleBracketed(arguments) = &segment.arguments {
                    for argument in &arguments.args {
                        if let syn::GenericArgument::Type(inner) = argument
                            && let Some(found) = bare_in(inner)
                        {
                            return Some(found);
                        }
                    }
                }
            }
            None
        }
        Type::Array(array) => Some((
            Written {
                span: array.bracket_token.span.join(),
                text: "[..]".to_string(),
                plain: "array".to_string(),
            },
            Bare::List,
        )),
        Type::Group(group) => bare_in(&group.elem),
        Type::Paren(paren) => bare_in(&paren.elem),
        Type::Ptr(pointer) => bare_in(&pointer.elem),
        Type::Reference(reference) => bare_in(&reference.elem),
        Type::Slice(slice) => Some((
            Written {
                span: slice.bracket_token.span.join(),
                text: "[..]".to_string(),
                plain: "slice".to_string(),
            },
            Bare::List,
        )),
        Type::Tuple(tuple) if tuple.elems.is_empty() => {
            let written = Written {
                span: tuple.paren_token.span.join(),
                text: "()".to_string(),
                plain: "()".to_string(),
            };
            Some((written, Bare::Nothing))
        }
        Type::Tuple(tuple) => tuple.elems.iter().find_map(bare_in),
        Type::BareFn(_)
        | Type::ImplTrait(_)
        | Type::Infer(_)
        | Type::Macro(_)
        | Type::Never(_)
        | Type::TraitObject(_)
        | Type::Verbatim(_) => None,
        // `Type` is not exhaustive: a type of a later `syn` is not looked into.
        _ => None,
    }
}

/// What a bare type of kind `kind` is wanting, and the value of `value_objects!` to declare in its
/// place, named `camel`, as an example the block accepts. The caller says how to write it where
/// the bare type stood.
pub fn declare(bare: &Written, kind: Bare, camel: &str) -> String {
    let plain = bare.plain();
    match kind {
        Bare::Flag => "A `bool` says yes or no and not what either means: declare in \
                       `value_objects!` a choice whose variants name each case, as the shop's \
                       `Payment { Succeeded, Failed }` names the answers to a payment"
            .to_string(),
        Bare::Nothing => "`()` holds nothing, so a value of it or one of `Option<()>` is a `bool` \
                          by another name, yes or no and not what either means: declare in \
                          `value_objects!` a choice whose variants name each case, as the shop's \
                          `Payment { Succeeded, Failed }` names the answers to a payment"
            .to_string(),
        Bare::Integer => format!(
            "A bare `{bare}` says nothing of what it counts and mixes with every other number: \
             declare a number in `value_objects!`, `{camel}({plain});`"
        ),
        Bare::Measure => format!(
            "`{plain}` is a mathematical integer, which only a formula holds (a measure an \
             operation gives, `fn count(self) -> nat`): declare a number in `value_objects!`, \
             `{camel}(u64);`"
        ),
        Bare::Text => format!(
            "A text has a type of its own, which a domain stores and compares and never looks \
             into: declare it in `value_objects!`, `{camel}(Text);`, as the shop's `Address(Text);`"
        ),
        Bare::List => format!(
            "A list has a type of its own, with the most it holds and the operations the frame \
             proves (`with`, `all`, `any`, `sum`, ..): declare it in `value_objects!`, \
             `{camel}(List<..>, at most 10);`, as the shop's `Lines(List<Line>, at most 10);`, \
             holding a value of the block"
        ),
        Bare::Map => "A domain holds no map: a table of the bounded context holds aggregates by \
                      their key (`orders: Order by OrderId`), and a value that pairs a few keys \
                      with values is a list of records, `Prices(List<Price>, at most 10);` with \
                      `Price { item: ItemId, amount: Money }`, read by its key with `first` \
                      (`prices.first(|price: Price| price.item == command.item, Price { item: \
                      command.item, amount: Money::ZERO })`), changed with `replacing` and taken \
                      off with `without`"
            .to_string(),
        Bare::Set => "A domain holds no set: a list of the block, `Items(List<ItemId>, at most \
                      10);`, holds its elements in the order they were added, and `has` says \
                      whether it holds one, which a decision that adds one asks first, so that \
                      no element is held twice; `without` takes one off"
            .to_string(),
        Bare::Time => format!(
            "A domain reads no clock: the time arrives as a value the command carries, a number \
             of `value_objects!` such as `Day(u32);`, as the grammar example's `Expire {{ today: \
             Day }}`; `{plain}` is the standard library's clock"
        ),
    }
}

/// `card_use` as `CardUse`.
pub fn upper_camel(name: &str) -> String {
    let name = name.strip_prefix("r#").unwrap_or(name);
    name.split('_')
        .filter(|part| !part.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().chain(chars).collect::<String>(),
                None => String::new(),
            }
        })
        .collect()
}

/// Refuses a type that is bare or holds a bare type, at the bare type, with the message `said`
/// gives for it.
pub fn named_type(ty: &syn::Type, said: impl FnOnce(&Written, Bare) -> String) -> syn::Result<()> {
    match bare_in(ty) {
        None => Ok(()),
        Some((bare, kind)) => Err(syn::Error::new(bare.span(), said(&bare, kind))),
    }
}

/// Refuses a field whose type is bare or holds a bare type, at that type: `field` is its name and
/// `of` says whose it is, as in "the state `Open`".
pub fn named_field(field: &Ident, ty: &syn::Type, of: &str) -> syn::Result<()> {
    named_type(ty, |bare, kind| {
        let camel = upper_camel(&field.to_string());
        format!(
            "the field `{field}` of {of} is of the bare type `{bare}`: a field holds a value of \
             the domain, with a name that says what it means. {}; and write `{field}: {camel}` \
             here, with the name you declare",
            declare(bare, kind, &camel),
        )
    })
}

/// The kinds of thing the document names, each with how the shop writes its doc comment.
const DOCUMENTED: &str = "a doc comment is written for every aggregate, state, command (in its \
                          `command!` and in `commands`), event, error, actor, request, thing \
                          waited for, invariant, scenario and value type, and for the bounded \
                          context and each of its parts";

/// Refuses a thing the document names that has no doc comment: says what to write, with an
/// example.
pub fn documented(
    docs: &[Attribute],
    name: &Ident,
    macro_name: &str,
    what: &str,
    example: &str,
) -> syn::Result<()> {
    if doc_text(docs).is_some() {
        return Ok(());
    }
    Err(syn::Error::new(
        name.span(),
        format!(
            "`{macro_name}!`: {what} `{name}` has no doc comment. The document generated from the \
             blocks (`trustbelt document`, `DOMAIN.md`) names it, and a reader needs a true \
             sentence about it: write above it what it is or what it does, as the shop does:\n    \
             {example}\nNothing is by default: {DOCUMENTED}."
        ),
    ))
}

/// Values named once at the top of a block of example data, `let open = Open { .. };`, and read
/// in place of their names: a row writes the name for the value (`given open`), or `Open {
/// attempts: Attempts::ONE, ..open }` for a value that differs from it in the fields written. The
/// `let`s are read first, then the rest of `group` with each name replaced by its value and each
/// `..name` merged with it, field by field in the order of the value named; that is what the
/// block reads, so what it becomes is what the values written out would give, token for token.
/// Each value keeps the spans of the line that writes it. `words` are the words of the block's
/// grammar the rows read where a value stands (`given`, `when`): no name takes one of them.
///
/// A field whose value is a name, written alone in the fields of a value (`{ buyer: BuyerId(1),
/// address }`), is the field of that name with the value the name names, as in Rust. `..word`,
/// where `word` is a word of the block (`..before` in a scenario), is left as written, for the
/// block to read.
///
/// Refused, each where it is written: a name declared twice, one that begins with a capital (a
/// state's, an event's, a command's or a value's), a word of the block, a name used once or
/// never, a `let` below a row, `..name` where `name` is no `let` or a value of another kind, and
/// `..name` under which every field of the value named is written again.
pub fn named_values(group: &Group, place: &Place, words: &[&str]) -> syn::Result<Group> {
    let mut named: Vec<(Ident, TokenStream, usize)> = Vec::new();
    let rest = syn::parse::Parser::parse2(
        |input: ParseStream<'_>| -> syn::Result<TokenStream> {
            while input.peek(Token![let]) {
                let _let: Token![let] = input.parse()?;
                let name = place.name(input, "the name of the value after `let`, as `open`")?;
                let said = name.to_string();
                if said.starts_with(|c: char| c.is_uppercase()) {
                    return Err(syn::Error::new(
                        name.span(),
                        format!(
                            "`let {said}`: a name of `let` is written in lower case, as \
                             `{}`; a name that begins with a capital is a state's, an event's, \
                             a command's or a value's",
                            said.to_lowercase()
                        ),
                    ));
                }
                if words.contains(&said.as_str()) {
                    return Err(syn::Error::new(
                        name.span(),
                        format!(
                            "`let {said}`: `{said}` is a word of the block, which the rows read \
                             where a value stands; name the value otherwise"
                        ),
                    ));
                }
                if named.iter().any(|(n, _, _)| *n == name) {
                    return Err(syn::Error::new(
                        name.span(),
                        format!(
                            "`{said}` is named by `let` twice: give each value a name of its own"
                        ),
                    ));
                }
                let _equals: Token![=] =
                    place.token(input, &format!("`=` and the value `{said}` names"))?;
                let mut value = TokenStream::new();
                while !input.is_empty() && !input.peek(Token![;]) {
                    let tree: TokenTree = input.parse()?;
                    value.extend([tree]);
                }
                if value.is_empty() {
                    return Err(place.refused(input, &format!("the value `{said}` names")));
                }
                let _semi: Token![;] =
                    place.token(input, &format!("`;` after the value `{said}` names"))?;
                let value = merged(&value, &mut named, words, false)?;
                named.push((name, value, 0));
            }
            input.parse()
        },
        group.stream(),
    )?;
    if let Some(late) = rest.clone().into_iter().find_map(|tree| match tree {
        TokenTree::Ident(word) if word == "let" => Some(word),
        TokenTree::Ident(_) | TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {
            None
        }
    }) {
        return Err(syn::Error::new(
            late.span(),
            "a `let` stands at the top of the block, before the first row: move it there",
        ));
    }
    let rest = merged(&rest, &mut named, words, false)?;
    for (name, _, uses) in &named {
        if *uses < 2 {
            let said = if *uses == 0 {
                "is never used: delete it"
            } else {
                "is used once: write the value where it is used, and name with `let` a value \
                 several rows use"
            };
            return Err(syn::Error::new(
                name.span(),
                format!("the value `let {name}` names {said}"),
            ));
        }
    }
    let mut out = Group::new(group.delimiter(), rest);
    out.set_span(group.span());
    Ok(out)
}

/// `tokens` with each name of `named` that stands for a value replaced by the value, and each
/// group `{ .., ..name }` merged with the value `name` names; counts each use. `in_fields` says
/// that `tokens` are the fields of a value in braces, where a name written alone is a field of
/// that name (`{ address }` is `{ address: <the value> }`).
fn merged(
    tokens: &TokenStream,
    named: &mut [(Ident, TokenStream, usize)],
    words: &[&str],
    in_fields: bool,
) -> syn::Result<TokenStream> {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    let punct =
        |at: usize, c: char| matches!(trees.get(at), Some(TokenTree::Punct(p)) if p.as_char() == c);
    let mut out: Vec<TokenTree> = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(name) => {
                // After `.` or `::`, a field or a segment of a path; after the `:` of a field, a
                // value.
                let after_path = at > 0
                    && (punct(at - 1, '.') || (at > 1 && punct(at - 1, ':') && punct(at - 2, ':')));
                let before = punct(at + 1, ':')
                    || punct(at + 1, '.')
                    || punct(at + 1, '!')
                    || matches!(trees.get(at + 1), Some(TokenTree::Group(g)) if g.delimiter() != Delimiter::Bracket);
                let alone = in_fields
                    && (at == 0 || punct(at - 1, ','))
                    && (at + 1 == trees.len() || punct(at + 1, ','));
                match named.iter_mut().find(|(n, _, _)| n == name) {
                    Some((_, value, uses)) if !after_path && !before => {
                        *uses += 1;
                        if alone {
                            out.push(tree.clone());
                            let mut colon =
                                proc_macro2::Punct::new(':', proc_macro2::Spacing::Alone);
                            colon.set_span(name.span());
                            out.push(TokenTree::Punct(colon));
                        }
                        out.extend(value.clone());
                    }
                    Some(_) | None => out.push(tree.clone()),
                }
            }
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => {
                let head = match out.last() {
                    Some(TokenTree::Ident(head)) => Some(head.clone()),
                    Some(_) | None => None,
                };
                // The fields of a value: after its name, or after its name and its key in
                // parentheses (`PlaceOrder(OrderId(7)) { .. }`).
                let fields = head.is_some()
                    || matches!(
                        out.as_slice(),
                        [.., TokenTree::Ident(_), TokenTree::Group(g)] if g.delimiter() == Delimiter::Parenthesis
                    );
                let inner = merged(&group.stream(), named, words, fields)?;
                let made = match head {
                    Some(head) => merge_rest(&head, inner, named, words)?,
                    None => inner,
                };
                let mut made = Group::new(Delimiter::Brace, made);
                made.set_span(group.span());
                out.push(TokenTree::Group(made));
            }
            TokenTree::Group(group) => {
                let mut made = Group::new(
                    group.delimiter(),
                    merged(&group.stream(), named, words, false)?,
                );
                made.set_span(group.span());
                out.push(TokenTree::Group(made));
            }
            TokenTree::Punct(_) | TokenTree::Literal(_) => out.push(tree.clone()),
        }
    }
    Ok(out.into_iter().collect())
}

/// The entries of the fields of a value, `attempts: Attempts::ONE, ..open`, split at each `,` that
/// stands among them, each with the field it gives.
fn entries(inner: &TokenStream) -> Vec<(Option<Ident>, Vec<TokenTree>)> {
    let mut out: Vec<(Option<Ident>, Vec<TokenTree>)> = Vec::new();
    let mut entry: Vec<TokenTree> = Vec::new();
    let push = |entry: &mut Vec<TokenTree>, out: &mut Vec<(Option<Ident>, Vec<TokenTree>)>| {
        if !entry.is_empty() {
            let field = match entry.first() {
                Some(TokenTree::Ident(field)) => Some(field.clone()),
                Some(_) | None => None,
            };
            out.push((field, std::mem::take(entry)));
        }
    };
    for tree in inner.clone() {
        match &tree {
            TokenTree::Punct(p) if p.as_char() == ',' => push(&mut entry, &mut out),
            TokenTree::Punct(_)
            | TokenTree::Ident(_)
            | TokenTree::Group(_)
            | TokenTree::Literal(_) => entry.push(tree),
        }
    }
    push(&mut entry, &mut out);
    out
}

/// The fields of `head { .. }` with `..name` at their end merged with the value `name` names, a
/// value of the same `head`: its fields in its order, each the one written here where one is;
/// `inner` as it is where it ends in no `..name`.
fn merge_rest(
    head: &Ident,
    inner: TokenStream,
    named: &mut [(Ident, TokenStream, usize)],
    words: &[&str],
) -> syn::Result<TokenStream> {
    let mut written = entries(&inner);
    let rest = match written.last() {
        Some((None, last))
            if last.len() == 3
                && matches!(&last[0], TokenTree::Punct(p) if p.as_char() == '.')
                && matches!(&last[1], TokenTree::Punct(p) if p.as_char() == '.') =>
        {
            match &last[2] {
                TokenTree::Ident(name) => Some((last[0].span(), name.clone())),
                TokenTree::Punct(_) | TokenTree::Group(_) | TokenTree::Literal(_) => None,
            }
        }
        Some(_) | None => None,
    };
    let Some((dots, name)) = rest else {
        return Ok(inner);
    };
    if words.contains(&name.to_string().as_str()) {
        return Ok(inner);
    }
    written.pop();
    let Some((_, value, uses)) = named.iter_mut().find(|(n, _, _)| *n == name) else {
        return Err(syn::Error::new(
            name.span(),
            format!(
                "`..{name}` merges a value a `let` names at the top of the block, and no `let` \
                 names `{name}`: name it there, `let {name} = {head} {{ .. }};`, or write each \
                 field"
            ),
        ));
    };
    let trees: Vec<TokenTree> = value.clone().into_iter().collect();
    let base = match trees.as_slice() {
        [.., TokenTree::Ident(kind), TokenTree::Group(fields)]
            if fields.delimiter() == Delimiter::Brace =>
        {
            if kind != head {
                return Err(syn::Error::new(
                    name.span(),
                    format!(
                        "`..{name}` merges `{name}`, a value of `{kind}`, into one of `{head}`: \
                         merge a value of `{head}`, or write each field"
                    ),
                ));
            }
            entries(&fields.stream())
        }
        _ => {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "`..{name}` merges `{name}`, which holds no fields to merge: write the value \
                     whole"
                ),
            ));
        }
    };
    let named_field = |entries: &[(Option<Ident>, Vec<TokenTree>)], field: &Ident| {
        entries.iter().any(|(f, _)| f.as_ref() == Some(field))
    };
    if base
        .iter()
        .all(|(field, _)| field.as_ref().is_some_and(|f| named_field(&written, f)))
    {
        return Err(syn::Error::new(
            dots,
            format!(
                "every field of `{name}` is written again here, so `..{name}` merges nothing: \
                 write the value without it"
            ),
        ));
    }
    *uses += 1;
    let mut fields: Vec<Vec<TokenTree>> = Vec::new();
    for (field, entry) in &base {
        let here = field
            .as_ref()
            .and_then(|field| written.iter().find(|(f, _)| f.as_ref() == Some(field)));
        fields.push(match here {
            Some((_, entry)) => entry.clone(),
            None => entry.clone(),
        });
    }
    for (field, entry) in &written {
        if !field.as_ref().is_some_and(|f| named_field(&base, f)) {
            fields.push(entry.clone());
        }
    }
    let mut out: Vec<TokenTree> = Vec::new();
    for (at, entry) in fields.into_iter().enumerate() {
        if at > 0 {
            out.push(TokenTree::Punct(proc_macro2::Punct::new(
                ',',
                proc_macro2::Spacing::Alone,
            )));
        }
        out.extend(entry);
    }
    Ok(out.into_iter().collect())
}

/// Reads `, proved by <lemma>` after what a block proves at the author's line, where an argument
/// written by hand helps Verus see it (an arrow of `command!`, a command of `handles` or a row of
/// `steps left` of `aggregate!`): the lemma, which the block calls before it asserts the
/// obligation, or `None` where the clause is not written. `proved by` written without the comma
/// before it is refused, as `what` says the clause follows, with `example`.
pub fn proved_by(
    input: ParseStream<'_>,
    place: &Place,
    what: &str,
    example: &str,
) -> syn::Result<Option<Ident>> {
    if is_word(input, "proved") {
        let proved: Ident = input.parse()?;
        return Err(syn::Error::new(
            proved.span(),
            format!(
                "`proved by` is a clause after a comma, as in a row of `commands`: write `, proved \
                 by lemma_..` after {what}, as in\n    {example}"
            ),
        ));
    }
    let ahead = input.fork();
    if ahead.parse::<Token![,]>().is_err() || !is_word(&ahead, "proved") {
        return Ok(None);
    }
    let _comma: Token![,] = input.parse()?;
    let _proved: Ident = input.parse()?;
    let place = place.at(format!("in `proved by` after {what}"), example.to_string());
    place.word(
        input,
        "by",
        "`by` after `proved`, then the lemma written by hand",
    )?;
    let lemma = place.name(input, "the lemma written by hand after `proved by`")?;
    if !lemma.to_string().starts_with("lemma_") {
        return Err(syn::Error::new(
            lemma.span(),
            format!(
                "`proved by` names a lemma written by hand, a `proof fn` whose name begins with \
                 `lemma_`, not `{lemma}`; as in\n    {example}"
            ),
        ));
    }
    Ok(Some(lemma))
}

/// A name written in Rust's way for a function: `AcceptOffer` is `accept_offer`.
pub fn snake_case(name: &Ident) -> String {
    let mut out = String::new();
    for (at, c) in name.to_string().chars().enumerate() {
        if c.is_uppercase() {
            if at > 0 {
                out.push('_');
            }
            out.extend(c.to_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}
