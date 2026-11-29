//! A tie: what ties one bounded context, the left, to contexts after it, each its own crate.
//!
//! ```text
//! bounded_context! {
//!     /// What ties the bookings to the members.
//!     tie of Bookings to Members;
//!     facts {
//!         /// Whether the member asking joined, as the command says.
//!         Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {
//!             Some(Joined) | Some(Rewarded) => true,
//!             Some(NotJoined) | None => false,
//!         };
//!     }
//!     policies {
//!         Booking(id) {
//!             Collect::Collected { member } => now Reward(member);
//!         }
//!     }
//!     invariants {
//!         /// The member of what is collected is rewarded.
//!         collected_are_rewarded: forall |id: BookingId| #![trigger bookings.has(id)] ..
//!             refuses { bookings: { .. }, members: { .. }, rest: empty },
//!     }
//!     proofs: none,
//! }
//! ```
//!
//! `facts` states what a command of the left whose row says `facts: tied` says of the contexts
//! after it, in the language of a fact over the tables they open; `policies` what an event of the
//! left issues into them at once, `now` and an entry they open; `invariants` the rules across the
//! left and one other; `proofs` the lemmas written by hand where the block's proof does not go
//! through. The tables are named bare, as each context names them.
//!
//! A procedural macro sees only its own text, so the tie reads the contexts it names through the
//! macro each writes of its name (`open::carrier`): the block becomes a call of the left's, which
//! hands the tie and its text to each named context's in turn, and the last to `bounded_context!`
//! again, with every block gathered (`@shown`). The tie is then written in a module of its own,
//! `<left>_tie`, given back with `pub use`: the tie's type, generic in where each context stands
//! in what follows the left (`both::Finds`), its formulas (`both::Tie`), the proofs of `Joint` and
//! `Link`, and the code (`pair::Knit`), with a question for each table it reads.

use std::collections::BTreeMap;

use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use quote::{ToTokens, quote, quote_spanned};
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Expr, Ident, Token};

use crate::bounded_context::{
    BoundedContext, CommandDecl, ContextValue, Invariant, Kind, Policies, Table, Then, Unnamed,
    snake,
};
use crate::fields::{Block, Ends, Field, Place, docs, end_of_entry, is_word};
use crate::formula::{Mode, formula, twin};
use crate::open::Opened;

/// A tie, as its block is written.
#[derive(Clone)]
pub(crate) struct Tie {
    pub(crate) docs: Vec<Attribute>,
    /// The word `tie`.
    pub(crate) word: Ident,
    pub(crate) left: Ident,
    pub(crate) to: Vec<Ident>,
    pub(crate) facts: Vec<TieFact>,
    /// The word `facts`.
    pub(crate) facts_word: Ident,
    pub(crate) policies: Vec<Policies>,
    pub(crate) invariants: Vec<Invariant>,
    pub(crate) proofs: Vec<Proof>,
    /// The block's text, which the macro of the tie's name carries to a `joins`.
    pub(crate) text: TokenStream,
}

/// A fact of a tie: what a command of the left says of the contexts after it.
#[derive(Clone)]
pub(crate) struct TieFact {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) key: Option<Ident>,
    pub(crate) fact: Expr,
}

/// A row of `proofs`: a command of the left, or of a context after it (`Members::Join`), and the
/// lemma written by hand that proves it.
#[derive(Clone)]
pub(crate) struct Proof {
    pub(crate) context: Option<Ident>,
    pub(crate) command: Ident,
    pub(crate) lemma: Ident,
}

const FACTS: Field = Field {
    key: "facts",
    decides: "what each command of the left whose row says `facts: tied` says of the contexts after it, with a doc comment: the command, its key by name, `:` and a condition in the language of a fact over the tables they open; or `none`",
    example: "facts {\n        /// Whether the member asking joined, as the command says.\n        Ask(id): (command.membership == Membership::Member) == match members.get(command.member) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n    }",
};
const POLICIES: Field = Field {
    key: "policies",
    decides: "what an event of the left issues into the contexts after it, in the same unit of work: rows as in `policies` of a context, each issuing `now` an entry they open; or `none`",
    example: "policies {\n        Booking(id) {\n            Collect::Collected { member } => now Reward(member);\n        }\n    }",
};
const INVARIANTS: Field = Field {
    key: "invariants",
    decides: "the invariants across the left and one context after it, each named, with a context it refuses after `refuses` whose tables are of both; or `none`",
    example: "invariants {\n        /// The member of what is collected is rewarded.\n        collected_are_rewarded: forall |id: BookingId| #![trigger bookings.has(id)]\n            (bookings.has(id) && bookings.at(id) is Collected) ==> members.has(bookings.at(id)->Collected_0.member)\n            refuses { bookings: { BookingId(1) => Booking::Collected { member: MemberId(1) } }, rest: empty },\n    }",
};
const PROOFS: Field = Field {
    key: "proofs",
    decides: "the lemmas written by hand where the block's proof does not go through: a command of the left whose chain is no line to its crossing (`Finish proved by lemma_..;`), or a command of the left or of a context after it whose step needs more than Verus finds alone (`Members::Join proved by lemma_..;`); or `none`",
    example: "proofs {\n        Finish proved by lemma_finishing_certifies_the_member;\n    }",
};

/// The fields of a tie, after its head, in their order.
pub(crate) const TIE_FIELDS: &[Field] = &[FACTS, POLICIES, INVARIANTS, PROOFS];

/// A tie's head, for the messages.
pub(crate) const HEAD_EXAMPLE: &str =
    "/// What ties the bookings to the members.\n    tie of Bookings to Members;";

/// Whether the block is a tie: `tie of ..`, after its doc comments.
pub(crate) fn is_tie(input: ParseStream<'_>) -> bool {
    let fork = input.fork();
    if fork.call(Attribute::parse_outer).is_err() || !is_word(&fork, "tie") {
        return false;
    }
    let _tie: syn::Result<Ident> = fork.parse();
    is_word(&fork, "of")
}

/// The head of a tie, `tie of Bookings to Members;`: its doc comments, the word `tie`, the left,
/// and the contexts after it.
pub(crate) fn head(
    input: ParseStream<'_>,
) -> syn::Result<(Vec<Attribute>, Ident, Ident, Vec<Ident>)> {
    let docs = docs(input)?;
    let place = Place::new("bounded_context", "in the head of a tie", HEAD_EXAMPLE);
    let word_tie = place.word(input, "tie", "`tie of <Context> to <Context>;`")?;
    place.word(
        input,
        "of",
        "`of` and the context the tie ties to those after it",
    )?;
    let left = place.name(input, "the context the tie ties, after `of`")?;
    place.word(
        input,
        "to",
        &format!("`to` and the contexts `{left}` is tied to, which stand after it in `joins`"),
    )?;
    let mut to = vec![place.name(input, "a context after `to`")?];
    while input.peek(Token![,]) {
        let _comma: Token![,] = input.parse()?;
        to.push(place.name(input, "a context after `,`")?);
    }
    let _semi: Token![;] = place.token(input, "`;` after the head of a tie")?;
    Ok((docs, word_tie, left, to))
}

impl Parse for Tie {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let text: TokenStream = input.fork().parse()?;
        let (docs, word_tie, left, to) = head(input)?;
        let block = Block {
            macro_name: "bounded_context",
            name: format!("the tie of {left}"),
            fields: TIE_FIELDS,
        };
        let mut said = Vec::new();
        let facts_word = Ident::new("facts", input.span());
        let facts =
            crate::bounded_context::field(&block, input, "facts", false, &mut said, |input| {
                facts_of(input, &left)
            })?;
        let policies = crate::bounded_context::field(
            &block,
            input,
            "policies",
            false,
            &mut said,
            crate::bounded_context::policies_of,
        )?;
        let invariants = crate::bounded_context::field(
            &block,
            input,
            "invariants",
            false,
            &mut said,
            |input| crate::bounded_context::invariants_of(input, &left),
        )?;
        let proofs =
            crate::bounded_context::field(&block, input, "proofs", false, &mut said, proofs_of)?;
        block.end(input)?;
        Ok(Tie {
            docs,
            word: word_tie,
            left,
            to,
            facts,
            facts_word,
            policies,
            invariants,
            proofs,
            text,
        })
    }
}

/// The body of `facts`: each fact, with its doc comment.
fn facts_of(input: ParseStream<'_>, left: &Ident) -> syn::Result<Vec<TieFact>> {
    let place = Place::new("bounded_context", "in `facts` of a tie", FACTS.example);
    place.group(input, Delimiter::Brace, "the facts in braces, or `: none`")?;
    let inside;
    syn::braced!(inside in input);
    let mut facts = Vec::new();
    while !inside.is_empty() {
        let docs = docs(&inside)?;
        let begin = inside.cursor();
        let name = place.name(
            &inside,
            &format!("a command of `{left}` whose fact the tie states"),
        )?;
        let key = if inside.peek(syn::token::Paren) {
            let key;
            syn::parenthesized!(key in inside);
            let bound = place.name(&key, &format!("the name `{name}` binds its key to"))?;
            place.ended(&key, "nothing after the name of the key")?;
            Some(bound)
        } else {
            None
        };
        let _colon: Token![:] = place.token(&inside, &format!("`:` and the fact of `{name}`"))?;
        let fact = place
            .at(format!("in the fact of `{name}`"), FACTS.example)
            .expr(&inside)?;
        end_of_entry(&inside, begin, Ends::Semicolon)?;
        crate::fields::documented(
            &docs,
            &name,
            "bounded_context",
            "the fact",
            "/// Whether the member asking joined, as the command says.\n    Ask(id): (command.membership == Membership::Member) == match members.get(command.member) { .. };",
        )?;
        facts.push(TieFact {
            docs,
            name,
            key,
            fact,
        });
    }
    Ok(facts)
}

/// The body of `proofs`: `Collect proved by lemma_..;`, `Members::Join proved by lemma_..;`.
fn proofs_of(input: ParseStream<'_>) -> syn::Result<Vec<Proof>> {
    let place = Place::new("bounded_context", "in `proofs` of a tie", PROOFS.example);
    place.group(input, Delimiter::Brace, "the proofs in braces, or `: none`")?;
    let inside;
    syn::braced!(inside in input);
    let mut proofs = Vec::new();
    while !inside.is_empty() {
        let begin = inside.cursor();
        let first = place.name(&inside, "a command of the left, or `<Context>::<Command>`")?;
        let (context, command) = if inside.peek(Token![::]) {
            let _path: Token![::] = inside.parse()?;
            (Some(first), place.name(&inside, "the command after `::`")?)
        } else {
            (None, first)
        };
        place.word(
            &inside,
            "proved",
            "`proved by` and the lemma written by hand",
        )?;
        place.word(&inside, "by", "`proved by` and the lemma written by hand")?;
        let lemma = place.name(&inside, "the lemma after `proved by`")?;
        end_of_entry(&inside, begin, Ends::Semicolon)?;
        proofs.push(Proof {
            context,
            command,
            lemma,
        });
    }
    Ok(proofs)
}

/// What the author's tie becomes: the call of the left's macro, which gathers the contexts the
/// tie names, each by the macro of its name, and hands them back to `bounded_context!`.
pub(crate) fn expand_written(tie: &Tie) -> TokenStream {
    let left = &tie.left;
    let to = &tie.to;
    let text = &tie.text;
    quote! { #left! { @shown [#(#to),*] { #text } } }
}

/// A context gathered for a tie or a `joins`: the path of the module its block stands in, from
/// its crate's root, and its block.
pub(crate) struct Shown {
    pub(crate) path: TokenStream,
    pub(crate) text: TokenStream,
}

/// A gathered block, `{ $crate::module { <block> } }`.
pub(crate) fn shown(group: &proc_macro2::Group) -> syn::Result<Shown> {
    let trees: Vec<TokenTree> = group.stream().into_iter().collect();
    match trees.split_last() {
        Some((TokenTree::Group(text), path)) if text.delimiter() == Delimiter::Brace => Ok(Shown {
            path: path.iter().cloned().collect(),
            text: crate::open::with_crate(crate::bounded_context::at_call_site(text.stream())),
        }),
        _ => Err(syn::Error::new(group.span(), crate::bounded_context::SHOWN)),
    }
}

/// A context the tie reads, with where its crate names it.
struct Context {
    path: TokenStream,
    context: BoundedContext,
}

impl Context {
    fn ty(&self) -> TokenStream {
        let (path, name) = (&self.path, &self.context.name);
        let name = Ident::new(&name.to_string(), Span::call_site());
        quote! { #path::#name }
    }

    fn opened_tables(&self) -> Vec<Ident> {
        match &self.context.open {
            Some(Opened::Opens(opens)) => opens.tables.clone(),
            Some(Opened::Nothing) | None => Vec::new(),
        }
    }

    fn opens(&self) -> Option<&crate::open::Opens> {
        match &self.context.open {
            Some(Opened::Opens(opens)) => Some(opens),
            Some(Opened::Nothing) | None => None,
        }
    }

    fn table(&self, name: &Ident) -> Option<&Table> {
        self.context.tables.iter().find(|t| t.name == *name)
    }

    fn command(&self, name: &Ident) -> Option<&CommandDecl> {
        self.context.commands.iter().find(|c| c.name == *name)
    }

    fn fixed(&self, fixed: &str) -> TokenStream {
        let path = &self.path;
        let name = Ident::new(fixed, Span::call_site());
        quote! { #path::#name }
    }

    fn named(&self, name: &Ident) -> TokenStream {
        let path = &self.path;
        let name = Ident::new(&name.to_string(), Span::call_site());
        quote! { #path::#name }
    }

    /// An aggregate, a command or the events of one, by the name the context gives it out
    /// under (`open::names_module`): wherever its author wrote it, a part's module among them.
    fn aliased(&self, name: &Ident) -> TokenStream {
        let path = &self.path;
        let names = crate::open::names_of(&self.context.name);
        let name = Ident::new(&name.to_string(), Span::call_site());
        quote! { #path::#names::#name }
    }

    /// A command as a row writes it, `Reward` or `Grant { amount: price }`, by the name the
    /// context gives it out under: a command that carries nothing is written with braces, as a
    /// type of another name builds it.
    fn command_value(&self, value: &TokenStream) -> TokenStream {
        let mut trees = value.clone().into_iter();
        let Some(proc_macro2::TokenTree::Ident(name)) = trees.next() else {
            return value.clone();
        };
        let rest: TokenStream = trees.collect();
        let named = self.aliased(&name);
        if rest.is_empty() {
            quote! { #named {} }
        } else {
            quote! { #named #rest }
        }
    }
}

/// The pattern of a command of a context, `External::Ask(id, command)`, at `path`, with the key and
/// the command bound to `key` and `command`, or `..`.
fn command_pattern(
    context: &Context,
    routed: &CommandDecl,
    key: Option<&TokenStream>,
    command: Option<&TokenStream>,
) -> TokenStream {
    let kind = match routed.kind {
        Kind::External => context.fixed("External"),
        Kind::Internal => context.fixed("Internal"),
    };
    let name = &routed.name;
    let name = Ident::new(&name.to_string(), name.span());
    match (key, command) {
        (None, None) => quote! { #kind::#name(..) },
        (key, command) => {
            let command = command.cloned().unwrap_or_else(|| quote! { _ });
            match routed.key {
                Some(_) => {
                    let key = key.cloned().unwrap_or_else(|| quote! { _ });
                    quote! { #kind::#name(#key, #command) }
                }
                None => quote! { #kind::#name(#command) },
            }
        }
    }
}

/// What a tie becomes, its contexts gathered: `left`, then each of `to`, in order.
pub(crate) fn expand_shown(tie: Tie, gathered: Vec<Shown>) -> syn::Result<TokenStream> {
    let mut contexts = Vec::new();
    for shown in gathered {
        let context: BoundedContext = syn::parse2(shown.text)?;
        contexts.push(Context {
            path: shown.path,
            context,
        });
    }
    if contexts.len() != tie.to.len() + 1 {
        return Err(syn::Error::new(
            tie.word.span(),
            crate::bounded_context::SHOWN,
        ));
    }
    let left = contexts.remove(0);
    Written::new(&tie, &left, &contexts)?.written()
}

/// What the block knows of a tie and its contexts once it has read them, and checked.
struct Written<'a> {
    tie: &'a Tie,
    left: &'a Context,
    to: &'a [Context],
    /// For each invariant, the context after the left it reads, by index in `to`.
    reads: Vec<usize>,
    /// For each command of the left, whether its chain reaches a row of the tie.
    crossing: BTreeMap<String, bool>,
    /// The rows of the tie, each with the index of the context of each entry it issues.
    rows: Vec<Row<'a>>,
}

/// A row of the tie's `policies`, with the aggregate it is of.
struct Row<'a> {
    group: &'a Policies,
    command: &'a Ident,
    event: &'a Ident,
    fields: &'a TokenStream,
    issued: Vec<(usize, &'a Ident, Option<&'a Expr>, &'a TokenStream)>,
}

/// A link of a chain of the left, before the command whose event crosses: the command each of its
/// events issues at once, and the rows that issue it.
struct HomeLink<'a> {
    next: &'a CommandDecl,
    rows: Vec<HomeRow<'a>>,
}

/// A row of the left's own `policies` that issues the next command of a chain at once.
struct HomeRow<'a> {
    group: &'a Policies,
    command: &'a Ident,
    event: &'a Ident,
    fields: &'a TokenStream,
    key: Option<&'a Expr>,
    value: &'a TokenStream,
}

/// The commands a chain the block proves goes through before the one whose event crosses.
const MOST_LINKS: usize = 8;

impl<'a> Written<'a> {
    fn new(tie: &'a Tie, left: &'a Context, to: &'a [Context]) -> syn::Result<Written<'a>> {
        let left_name = &left.context.name;
        if left.context.open.is_none() {
            return Err(syn::Error::new(
                tie.left.span(),
                format!(
                    "`{left_name}` writes no `open`, and a tie ties only a context joined with \
                     others: write `open` last in the block that declares `{left_name}`, what it \
                     opens to the contexts tied to it, or `open: nothing,` where it opens nothing"
                ),
            ));
        }
        for (at, context) in to.iter().enumerate() {
            let name = &context.context.name;
            if context.context.open.is_none() {
                return Err(syn::Error::new(
                    tie.to[at].span(),
                    format!(
                        "`{name}` writes no `open`, and a tie reads and enters only what a context \
                         opens: write `open` last in the block that declares `{name}`, as in\n    \
                         {}",
                        crate::open::OPEN_EXAMPLE
                    ),
                ));
            }
            if *name == *left_name || to[..at].iter().any(|c| c.context.name == *name) {
                return Err(syn::Error::new(
                    tie.to[at].span(),
                    format!(
                        "`{name}` is named twice: a tie names its left once, after `of`, and each \
                         context after it once, after `to`"
                    ),
                ));
            }
            // A table is named bare, so no two contexts the tie reads hold one of the same name.
            for table in &context.context.tables {
                let clash = left.context.tables.iter().any(|t| t.name == table.name)
                    || to[..at]
                        .iter()
                        .any(|c| c.context.tables.iter().any(|t| t.name == table.name));
                if clash {
                    return Err(syn::Error::new(
                        tie.to[at].span(),
                        format!(
                            "`{name}` holds a table `{}`, and so does another context this tie \
                             names: a tie names tables bare, so the contexts it ties hold tables \
                             of different names; rename one of them",
                            table.name
                        ),
                    ));
                }
            }
        }
        let mut written = Written {
            tie,
            left,
            to,
            reads: Vec::new(),
            crossing: BTreeMap::new(),
            rows: Vec::new(),
        };
        written.facts_fit()?;
        written.rows_fit()?;
        written.invariants_fit()?;
        written.proofs_fit()?;
        written.crossing = written.crossings();
        written.entries_stay()?;
        Ok(written)
    }

    /// The tables of the contexts after the left the tie reads, each as a fact of the tie reads it.
    fn others_tables(&self) -> Vec<(usize, &Table)> {
        self.to
            .iter()
            .enumerate()
            .flat_map(|(at, c)| c.context.tables.iter().map(move |t| (at, t)))
            .collect()
    }

    /// Refuses a table of another context the text reads that it does not open, and a table of
    /// the left in a fact.
    fn reads_opened(&self, tokens: &TokenStream, left_too: bool) -> syn::Result<()> {
        for (at, table) in self.others_tables() {
            let context = &self.to[at];
            let read = crate::formula::tables_read(tokens, std::slice::from_ref(&table.name));
            if read.is_empty() || context.opened_tables().contains(&table.name) {
                continue;
            }
            let span = first_use(tokens, &table.name).unwrap_or_else(|| table.name.span());
            return Err(syn::Error::new(
                span,
                format!(
                    "`{}` is a table of `{}` that it does not open: a tie reads only the tables a \
                     context names in `tables` of its `open`; add `{}` there, in the block that \
                     declares `{}`",
                    table.name, context.context.name, table.name, context.context.name
                ),
            ));
        }
        if !left_too {
            for table in &self.left.context.tables {
                if crate::formula::tables_read(tokens, std::slice::from_ref(&table.name)).is_empty()
                {
                    continue;
                }
                let span = first_use(tokens, &table.name).unwrap_or_else(|| table.name.span());
                return Err(syn::Error::new(
                    span,
                    format!(
                        "`{}` is a table of `{}`, the left of the tie: a fact of the tie states \
                         what a command says of the contexts after it, and what it says of its \
                         own tables is its fact in `{}`, `facts: <condition> and tied`",
                        table.name, self.left.context.name, self.left.context.name
                    ),
                ));
            }
        }
        Ok(())
    }

    fn facts_fit(&self) -> syn::Result<()> {
        let left = &self.left.context.name;
        for fact in &self.tie.facts {
            let Some(routed) = self.left.command(&fact.name) else {
                return Err(syn::Error::new(
                    fact.name.span(),
                    format!("`{}` is not a command of `{left}`", fact.name),
                ));
            };
            if routed.tied.is_none() {
                return Err(syn::Error::new(
                    fact.name.span(),
                    format!(
                        "`{0}` of `{left}` does not say that a tie states its fact: its row says \
                         `facts: tied`, or `facts: <condition> and tied`, where a tie states one",
                        fact.name
                    ),
                ));
            }
            match (&routed.key, &fact.key) {
                (Some(_), Some(_)) | (None, None) => {}
                (Some(_), None) => {
                    return Err(syn::Error::new(
                        fact.name.span(),
                        format!("name the key of `{0}`: `{0}(id): ..`", fact.name),
                    ));
                }
                (None, Some(key)) => {
                    return Err(syn::Error::new(
                        key.span(),
                        format!(
                            "`{0}` is a command on an aggregate alone, named by no key: `{0}: ..`",
                            fact.name
                        ),
                    ));
                }
            }
            let tokens = {
                let fact = &fact.fact;
                quote! { #fact }
            };
            self.reads_opened(&tokens, false)?;
            for (at, table) in self.others_tables() {
                if table.key.is_none()
                    && !crate::formula::tables_read(&tokens, std::slice::from_ref(&table.name))
                        .is_empty()
                {
                    return Err(syn::Error::new(
                        first_use(&tokens, &table.name).unwrap_or_else(|| table.name.span()),
                        format!(
                            "`{}` is an aggregate alone of `{}`, and a fact of a tie reads another \
                             context's tables by key alone: ask a question `{}` opens",
                            table.name, self.to[at].context.name, self.to[at].context.name
                        ),
                    ));
                }
            }
        }
        crate::fields::once(self.tie.facts.iter().map(|f| &f.name), "`facts` of the tie")?;
        for routed in &self.left.context.commands {
            if routed.tied.is_some() && !self.tie.facts.iter().any(|f| f.name == routed.name) {
                return Err(syn::Error::new(
                    self.tie.facts_word.span(),
                    format!(
                        "`{0}` of `{left}` says that a tie states its fact (`facts: tied`), and \
                         this tie states none: write it in `facts`, with a doc comment, `{0}{1}: \
                         <condition>;`",
                        routed.name,
                        if routed.key.is_some() { "(id)" } else { "" }
                    ),
                ));
            }
        }
        Ok(())
    }

    /// The entry an issued command names, by the context that opens it.
    fn entry_of(&self, issued: &Ident) -> Option<usize> {
        self.to.iter().position(|c| {
            c.opens()
                .is_some_and(|opens| opens.entries.iter().any(|e| e.name == *issued))
        })
    }

    fn rows_fit(&mut self) -> syn::Result<()> {
        let left = &self.left.context.name;
        let tie = self.tie;
        for group in &tie.policies {
            if !self
                .left
                .context
                .tables
                .iter()
                .any(|t| t.aggregate == group.aggregate)
            {
                return Err(syn::Error::new(
                    group.aggregate.span(),
                    format!(
                        "no table of `{left}` holds `{}`: the rows of a tie follow the events of \
                         the left's aggregates",
                        group.aggregate
                    ),
                ));
            }
            for (command, event, fields, thens) in &group.rows {
                if self.left.command(command).is_none() {
                    return Err(syn::Error::new(
                        command.span(),
                        format!("`{command}` is not a command of `{left}`"),
                    ));
                }
                let mut issued = Vec::new();
                for then in thens {
                    let (routed, key, value) = match then {
                        Then::Now(routed, key, value) => (routed, key, value),
                        Then::Attempt(routed, ..) => {
                            return Err(syn::Error::new(
                                routed.span(),
                                format!(
                                    "a tie issues into another context at once and in whole, \
                                     `now`, and attempts nothing there: give `{routed}` an event \
                                     for the case where nothing changes, and issue it `now {routed}(..)`"
                                ),
                            ));
                        }
                        Then::Each(each) => {
                            return Err(syn::Error::new(
                                each.word.span(),
                                "a tie issues one command for each entry it names, and no `each`: \
                                 issue one entry that carries the list, and fan it out inside its \
                                 context, with `each` in that context's own `policies`",
                            ));
                        }
                        Then::Later(routed, ..) => {
                            return Err(syn::Error::new(
                                routed.span(),
                                format!(
                                    "a tie puts nothing off into another context: issue `now` an \
                                     entry whose own policy puts `{routed}` off, inside its context"
                                ),
                            ));
                        }
                        Then::Outside(request, _) => {
                            return Err(syn::Error::new(
                                request.span(),
                                format!(
                                    "a request to the outside is the left's own: write `outside \
                                     {request}(..)` in `policies` of `{left}`"
                                ),
                            ));
                        }
                    };
                    let Some(at) = self.entry_of(routed) else {
                        let entries: Vec<String> = self
                            .to
                            .iter()
                            .flat_map(|c| {
                                c.opens()
                                    .into_iter()
                                    .flat_map(|o| o.entries.iter())
                                    .map(move |e| format!("`{}::{}`", c.context.name, e.name))
                            })
                            .collect();
                        return Err(syn::Error::new(
                            routed.span(),
                            format!(
                                "`{routed}` is no entry a context after `{left}` opens: a tie issues \
                                 `now` an entry one of them names in `entries` of its `open` ({})",
                                if entries.is_empty() {
                                    "they open none".to_string()
                                } else {
                                    entries.join(", ")
                                }
                            ),
                        ));
                    };
                    let declared = self.to[at]
                        .command(routed)
                        .expect("an entry is an internal command of its context");
                    match (&declared.key, key) {
                        (Some(_), Some(_)) | (None, None) => {}
                        (Some(_), None) => {
                            return Err(syn::Error::new(
                                routed.span(),
                                format!(
                                    "name the key of the aggregate `{routed}` changes: `now {routed}(key)`"
                                ),
                            ));
                        }
                        (None, Some(key)) => {
                            return Err(syn::Error::new_spanned(
                                key,
                                format!("`{routed}` changes an aggregate alone: `now {routed}`"),
                            ));
                        }
                    }
                    issued.push((at, routed, key.as_ref(), value));
                }
                self.rows.push(Row {
                    group,
                    command,
                    event,
                    fields,
                    issued,
                });
            }
        }
        Ok(())
    }

    fn invariants_fit(&mut self) -> syn::Result<()> {
        let left_tables: Vec<Ident> = self
            .left
            .context
            .tables
            .iter()
            .flat_map(|t| std::iter::once(t.name.clone()).chain(t.list.clone()))
            .collect();
        for invariant in &self.tie.invariants {
            let body = &invariant.formula;
            self.reads_opened(body, true)?;
            let read: Vec<usize> = (0..self.to.len())
                .filter(|at| {
                    let names: Vec<Ident> = self.to[*at]
                        .context
                        .tables
                        .iter()
                        .map(|t| t.name.clone())
                        .collect();
                    !crate::formula::tables_read(body, &names).is_empty()
                })
                .collect();
            if crate::formula::tables_read(body, &left_tables).is_empty() {
                return Err(syn::Error::new(
                    invariant.name.span(),
                    format!(
                        "`{}` reads no table of `{}`: an invariant across reads the tie's left and \
                         one context after it; one of another context alone is that context's own, \
                         in its `invariants`",
                        invariant.name, self.left.context.name
                    ),
                ));
            }
            match read.as_slice() {
                [one] => self.reads.push(*one),
                [] => {
                    return Err(syn::Error::new(
                        invariant.name.span(),
                        format!(
                            "`{}` reads no table of a context after `{}`: an invariant of `{}` \
                             alone is its own, in its `invariants`",
                            invariant.name, self.left.context.name, self.left.context.name
                        ),
                    ));
                }
                [..] => {
                    return Err(syn::Error::new(
                        invariant.name.span(),
                        format!(
                            "`{}` reads the tables of {} contexts after `{}`, and an invariant \
                             across reads the tie's left and one of them: state it pairwise, one \
                             invariant for each, or merge those contexts into one",
                            invariant.name,
                            read.len(),
                            self.left.context.name
                        ),
                    ));
                }
            }
        }
        crate::fields::once(
            self.tie.invariants.iter().map(|i| &i.name),
            "`invariants` of the tie",
        )?;
        Ok(())
    }

    fn proofs_fit(&self) -> syn::Result<()> {
        for proof in &self.tie.proofs {
            match &proof.context {
                None => {
                    if self
                        .left
                        .command(&proof.command)
                        .is_none_or(|c| c.kind != Kind::External)
                    {
                        return Err(syn::Error::new(
                            proof.command.span(),
                            format!(
                                "`{}` is no external command of `{}`: `proofs` names a command of \
                                 the left, or `<Context>::<Command>` of a context after it",
                                proof.command, self.left.context.name
                            ),
                        ));
                    }
                }
                Some(context) => {
                    let Some(other) = self.to.iter().find(|c| c.context.name == *context) else {
                        return Err(syn::Error::new(
                            context.span(),
                            format!("`{context}` is not a context this tie names after `to`"),
                        ));
                    };
                    if other.command(&proof.command).is_none() {
                        return Err(syn::Error::new(
                            proof.command.span(),
                            format!("`{}` is not a command of `{context}`", proof.command),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether each command of the left reaches a row of the tie: its own event has one, or a
    /// command it issues at once reaches one.
    fn crossings(&self) -> BTreeMap<String, bool> {
        fn reaches(
            command: &Ident,
            context: &BoundedContext,
            rows: &[Row<'_>],
            done: &mut BTreeMap<String, bool>,
            on_the_way: &mut Vec<String>,
        ) -> bool {
            if let Some(found) = done.get(&command.to_string()) {
                return *found;
            }
            if on_the_way.contains(&command.to_string()) {
                return false;
            }
            on_the_way.push(command.to_string());
            let mut found = rows.iter().any(|r| *r.command == *command);
            for group in &context.policies {
                for (by, _, _, thens) in &group.rows {
                    if by != command {
                        continue;
                    }
                    for then in thens {
                        if let Then::Now(issued, ..) | Then::Attempt(issued, ..) = then.inner() {
                            found |= reaches(issued, context, rows, done, on_the_way);
                        }
                    }
                }
            }
            on_the_way.pop();
            done.insert(command.to_string(), found);
            found
        }
        let mut done = BTreeMap::new();
        for routed in &self.left.context.commands {
            reaches(
                &routed.name,
                &self.left.context,
                &self.rows,
                &mut done,
                &mut Vec::new(),
            );
        }
        done
    }

    fn crosses(&self, command: &Ident) -> bool {
        self.crossing
            .get(&command.to_string())
            .copied()
            .unwrap_or(false)
    }

    /// Refuses an entry of the left whose chain reaches a row of the tie.
    fn entries_stay(&self) -> syn::Result<()> {
        if let Some(opens) = self.left.opens() {
            for entry in &opens.entries {
                if self.crosses(&entry.name) {
                    let row = self
                        .rows
                        .iter()
                        .find(|r| self.crosses(r.command))
                        .map_or_else(|| self.tie.left.span(), |r| r.event.span());
                    return Err(syn::Error::new(
                        row,
                        format!(
                            "the chain of `{}`, an entry `{}` opens, reaches this row, which \
                             issues into another context: an entry's chain stays in its context. \
                             Issue the further command from the context that issues `{}` too, or \
                             put it off inside `{}`",
                            entry.name, self.left.context.name, entry.name, self.left.context.name
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn proof_of(&self, context: Option<&Ident>, command: &Ident) -> Option<&Ident> {
        self.tie
            .proofs
            .iter()
            .find(|p| p.context.as_ref() == context && p.command == *command)
            .map(|p| &p.lemma)
    }

    /// Whether a command's rows of `policies` in its own context issue anything at once.
    fn leads_on(context: &BoundedContext, command: &Ident) -> bool {
        !crate::bounded_context::issued_at_once(context, command, true).is_empty()
    }

    fn written(&self) -> syn::Result<TokenStream> {
        let tie = self.tie;
        let left = self.left;
        let left_name = &left.context.name;
        let l = left.ty();
        let pl = &left.path;
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let tie_name = crate::fields::joined(tie.left.span(), &[&tie.left, &"Tie"]);
        let across_name = crate::fields::joined(tie.left.span(), &[&tie.left, &"Across"]);
        let module = crate::apart::named(&tie.left, "tie");
        let left_snake = snake(left_name);
        let t = Ident::new("T", Span::mixed_site());
        let locators: Vec<Ident> = (1..=self.to.len())
            .map(|at| Ident::new(&format!("F{at}"), Span::mixed_site()))
            .collect();
        let others: Vec<TokenStream> = self.to.iter().map(Context::ty).collect();
        let generics = quote! {
            #t: #both_frame::Open, #(#locators: #both_frame::Finds<#others, #t>),*
        };
        let tie_ty = quote! { #tie_name<#(#locators),*> };
        let both_ty = quote! { #both_frame::Both<#l, #t, #tie_ty> };
        let as_tie = quote! { <#tie_ty as #both_frame::Tie<#l, #t>> };
        let as_left = quote! { <#l as #frame::BoundedContext> };
        let external = left.fixed("External");
        let internal = left.fixed("Internal");
        let domain_event = left.fixed("DomainEvent");
        let group = left.fixed("group_context");
        let (the_left, the_other, the_right, the_command, the_happened, the_index, the_routed) = (
            crate::fields::own("left"),
            crate::fields::own("other"),
            crate::fields::own("right"),
            crate::fields::own("command"),
            crate::fields::own("happened"),
            crate::fields::own("index"),
            crate::fields::own("routed"),
        );
        let the_invariant = crate::fields::own("invariant");
        let the_context = crate::fields::own("context");
        let the_both = crate::fields::own("both");

        // The invariants across, each a formula of the left and the one context it reads.
        let mut invariant_fns = Vec::new();
        let mut variants = Vec::new();
        for (invariant, at) in tie.invariants.iter().zip(&self.reads) {
            let other = &self.to[*at];
            let mut tables: Vec<Table> = left.context.tables.clone();
            tables.extend(other.context.tables.iter().cloned());
            let body = crate::bounded_context::invariant_read(&invariant.formula, &tables)?;
            // Each aggregate the formula names, by the name its context gives it out under: a
            // context in parts holds it in a part's module, which the tie cannot name.
            let mut given: Vec<(String, TokenStream)> = Vec::new();
            for context in [left, other] {
                for table in &context.context.tables {
                    given.push((
                        table.aggregate.to_string(),
                        context.aliased(&table.aggregate),
                    ));
                }
            }
            let left_names: Vec<Ident> = left
                .context
                .tables
                .iter()
                .flat_map(|t| std::iter::once(t.name.clone()).chain(t.list.clone()))
                .collect();
            let other_names: Vec<Ident> = other
                .context
                .tables
                .iter()
                .flat_map(|t| std::iter::once(t.name.clone()).chain(t.list.clone()))
                .collect();
            let mut names = left_names.clone();
            names.extend(other_names.iter().cloned());
            let base = |table: &Ident| -> Vec<TokenTree> {
                let owner = if left_names.contains(table) {
                    &the_left
                } else {
                    &the_other
                };
                let mut owner = owner.clone();
                owner.set_span(owner.span().located_at(table.span()));
                quote! { #owner.#table }.into_iter().collect()
            };
            let over = given_out(
                &formula(&crate::formula::tables_read_as(&body, &base, &names)),
                &given,
            );
            let (docs, function) = (&invariant.docs, &invariant.name);
            let o = other.ty();
            invariant_fns.push(quote_spanned! {function.span()=>
                #(#docs)*
                pub open spec fn #function(#the_left: #l, #the_other: #o) -> bool {
                    #over
                }
            });
            let variant = crate::bounded_context::camel(function);
            let doc = format!(" The invariant across `{function}`.");
            variants.push(quote_spanned! {function.span()=> #[doc = #doc] #variant });
        }
        let has_invariants = !tie.invariants.is_empty();
        let (invariant_type, across_enum) = if has_invariants {
            let doc = format!(
                " The invariants across `{left_name}` and the contexts it is tied to: one for each \
                 of the tie's `invariants`, of its name in upper camel case."
            );
            (
                quote! { #across_name },
                quote! { #[doc = #doc] pub enum #across_name { #(#variants),* } },
            )
        } else {
            (
                quote! { ::trustbelt_domain::aggregate::NoInvariant },
                quote! {},
            )
        };
        // For each context after the left, the invariants across it as one condition of it.
        let mut across_fns = Vec::new();
        let mut across_of = Vec::new();
        for (at, other) in self.to.iter().enumerate() {
            let function = Ident::new(
                &format!("{left_snake}_across_{}", snake(&other.context.name)),
                tie.left.span(),
            );
            let o = other.ty();
            let held: Vec<TokenStream> = tie
                .invariants
                .iter()
                .zip(&self.reads)
                .filter(|(_, read)| **read == at)
                .map(|(invariant, _)| {
                    let name = &invariant.name;
                    quote! { #name(#the_left, #the_other) }
                })
                .collect();
            let body = if held.is_empty() {
                quote! { true }
            } else {
                quote! { #(#held)&&* }
            };
            let doc = format!(
                " The invariants across `{left_name}` and `{}`, as what `{}` keeps of a left as it \
                 stands.",
                other.context.name, other.context.name
            );
            across_fns.push(quote! {
                #[doc = #doc]
                pub open spec fn #function(#the_left: #l) -> spec_fn(#o) -> bool {
                    |#the_other: #o| #body
                }
            });
            across_of.push((function, !held.is_empty()));
        }
        let holds = {
            let parts: Vec<TokenStream> = tie
                .invariants
                .iter()
                .zip(&self.reads)
                .map(|(invariant, at)| {
                    let (name, locator, o) = (&invariant.name, &locators[*at], &others[*at]);
                    quote! { #name(#the_left, <#locator as #both_frame::Finds<#o, #t>>::part(#the_right)) }
                })
                .collect();
            if parts.is_empty() {
                quote! { true }
            } else {
                quote! { #(#parts)&&* }
            }
        };
        let keeps = if has_invariants {
            let arms = tie.invariants.iter().zip(&self.reads).map(|(invariant, at)| {
                let (name, locator, o) = (&invariant.name, &locators[*at], &others[*at]);
                let variant = crate::bounded_context::camel(name);
                quote! { #across_name::#variant => #name(#the_left, <#locator as #both_frame::Finds<#o, #t>>::part(#the_right)) }
            });
            quote! { match #the_invariant { #(#arms,)* } }
        } else {
            quote! { true }
        };

        // The examples each invariant refuses, the left's and the other's apart.
        let mut broken_arms = Vec::new();
        let mut broken_proofs = Vec::new();
        for (invariant, at) in tie.invariants.iter().zip(&self.reads) {
            let other = &self.to[*at];
            let function = &invariant.name;
            let variant = crate::bounded_context::camel(function);
            let broken = &invariant.broken;
            let split = |context: &Context| {
                let mut value: ContextValue = broken.clone();
                value.tables.retain(|(table, _)| {
                    context
                        .context
                        .tables
                        .iter()
                        .any(|t| t.name == *table || t.list.as_ref() == Some(table))
                });
                value.name = Ident::new(&context.context.name.to_string(), broken.name.span());
                value
            };
            for (table, _) in &broken.tables {
                let known = left
                    .context
                    .tables
                    .iter()
                    .chain(other.context.tables.iter())
                    .any(|t| t.name == *table || t.list.as_ref() == Some(table));
                if !known {
                    return Err(syn::Error::new(
                        table.span(),
                        format!(
                            "`{table}` is no table of `{left_name}` or of `{}`, the contexts \
                             `{function}` reads",
                            other.context.name
                        ),
                    ));
                }
            }
            let (left_value, other_value) = (split(left), split(other));
            // What the example leaves unnamed is the context before anything happened: an
            // aggregate alone of a context in parts stands in a module a tie cannot name.
            let left_written = left_value.value(&Unnamed::Initial)?;
            let other_written = other_value.value(&Unnamed::Initial)?;
            let (locator, o) = (&locators[*at], &others[*at]);
            broken_arms.push(quote_spanned! {function.span()=>
                #across_name::#variant => Some((#left_written, <#locator as #both_frame::Finds<#o, #t>>::with(<#t as #frame::BoundedContext>::initial(), #other_written)))
            });
            let known = |context: &Context| -> Vec<(Ident, String)> {
                context
                    .context
                    .tables
                    .iter()
                    .filter_map(|t| {
                        let key = t.key.as_ref()?;
                        Some((t.name.clone(), quote! { #key }.to_string()))
                    })
                    .collect()
            };
            let (left_example, other_example) = (
                crate::fields::own("left_example"),
                crate::fields::own("other_example"),
            );
            let whose = format!("the context `{function}` refuses");
            let why = "the contexts written after `refuses` are steady, each aggregate as the \
                       invariant of its state allows, and break the invariant across them alone";
            let mut facts = Vec::new();
            for (value, example, context) in [
                (&left_value, &left_example, left),
                (&other_value, &other_example, other),
            ] {
                facts.extend(value.distinct(&whose));
                facts.extend(value.holds(&quote! { #example }, &known(context)));
                facts.extend(value.listed(&quote! { #example }, &context.context.tables, &whose));
                facts.extend(value.consistent(&whose, why)?);
            }
            let word = invariant.word.span();
            let refuses = crate::told::assert(
                word,
                &format!(
                    "the contexts written after `refuses` keep `{function}`: write a steady left \
                     and a steady `{}` that `{function}` refuses together; if none can be written, \
                     `{function}` says nothing the invariants of the states do not, and is \
                     deleted",
                    other.context.name
                ),
                &quote_spanned! {word=> !#function(#left_example, #other_example) },
            );
            let o_ty = other.ty();
            broken_proofs.push(quote_spanned! {function.span()=>
                #across_name::#variant => {
                    <#t as #frame::Sound>::initial_is_sound();
                    <#t as #frame::Sound>::sound_is_every_invariant_kept(<#t as #frame::BoundedContext>::initial());
                    let #left_example = #left_written;
                    let #other_example = #other_written;
                    #(#facts)*
                    assert(<#o_ty as #frame::BoundedContext>::steady(&#other_example));
                    <#locator as #both_frame::Finds<#o, #t>>::with_steady(<#t as #frame::BoundedContext>::initial(), #other_example);
                    <#locator as #both_frame::Finds<#o, #t>>::part_of_with(<#t as #frame::BoundedContext>::initial(), #other_example);
                    #refuses
                }
            });
        }
        let broken_body = if has_invariants {
            quote! { match #the_invariant { #(#broken_arms,)* } }
        } else {
            quote! { None }
        };
        let broken_proof = if has_invariants {
            quote! { match #the_invariant { #(#broken_proofs)* } }
        } else {
            quote! {}
        };
        let every_kept = if has_invariants {
            let instances = tie.invariants.iter().map(|invariant| {
                let variant = crate::bounded_context::camel(&invariant.name);
                quote! { assert(#as_tie::keeps(#the_left, #the_right, #across_name::#variant)); }
            });
            quote! {
                if forall|#the_invariant: #across_name| #[trigger] #as_tie::keeps(#the_left, #the_right, #the_invariant) {
                    #(#instances)*
                }
            }
        } else {
            quote! {}
        };
        let initially = tie
            .invariants
            .iter()
            .zip(&self.reads)
            .map(|(invariant, at)| {
                let function = &invariant.name;
                let o = &others[*at];
                crate::told::assert(
                    function.span(),
                    &format!(
                        "`{left_name}` and `{}` before anything happened, each table empty, break \
                     `{function}`: an invariant across holds from the start; write it so that the \
                     initial contexts keep it",
                        self.to[*at].context.name
                    ),
                    &quote_spanned! {function.span()=>
                        #function(#as_left::initial(), <#o as #frame::BoundedContext>::initial())
                    },
                )
            });
        let parts_of_initial = locators.iter().zip(&others).map(|(locator, o)| {
            quote! { <#locator as #both_frame::Finds<#o, #t>>::part_of_initial(); }
        });

        // What a fact of the tie reads: the tables the contexts after the left open, each read
        // through the locator that finds its context.
        let right_ident = quote! { #the_right };
        let mut acrosses: Vec<crate::fact::Across> = Vec::new();
        let questions: Vec<TokenStream> = Vec::new();
        for (at, other) in self.to.iter().enumerate() {
            let locator = &locators[at];
            let o = &others[at];
            let path = &other.path;
            let opened: Vec<crate::fact::OpenedQuestion> = other
                .opens()
                .map(|opens| {
                    opens
                        .questions
                        .iter()
                        .map(|asked| {
                            let question = crate::open::asked_question(&asked.code());
                            crate::fact::OpenedQuestion {
                                formula: asked.name.clone(),
                                tables: asked.tables.clone(),
                                values: asked.values.iter().map(|(v, _)| v.clone()).collect(),
                                question: quote! { #path::#question },
                            }
                        })
                        .collect()
                })
                .unwrap_or_default();
            acrosses.push(crate::fact::Across {
                part: quote! { <#locator as #both_frame::Finds<#o, #t>>::part(#right_ident) },
                ask: quote! { <#locator as ::trustbelt_domain::pair::Reaches<_, _>> },
                right: right_ident.clone(),
                question: quote! {},
                opened,
            });
        }
        // The question of each table read by key, which the context that opens it writes, and of
        // each question it opens.
        let mut table_acrosses: Vec<(usize, Ident, crate::fact::Across)> = Vec::new();
        for (at, other) in self.to.iter().enumerate() {
            for table in &other.context.tables {
                if !other.opened_tables().contains(&table.name) || table.key.is_none() {
                    continue;
                }
                let path = &other.path;
                let question = crate::open::read_question(&table.name);
                table_acrosses.push((
                    at,
                    table.name.clone(),
                    crate::fact::Across {
                        part: acrosses[at].part.clone(),
                        ask: locators[at].to_token_stream(),
                        right: right_ident.clone(),
                        question: quote! { #path::#question },
                        opened: acrosses[at].opened.clone(),
                    },
                ));
            }
        }
        for (at, across) in acrosses.iter_mut().enumerate() {
            across.ask = locators[at].to_token_stream();
        }
        let mut readable_owned: Vec<(Ident, Ident, Option<syn::Type>, Ident, String, usize)> =
            Vec::new();
        for (at, other) in self.to.iter().enumerate() {
            let named = crate::port::names(&other.context.tables);
            for (table, names) in other.context.tables.iter().zip(named) {
                readable_owned.push((
                    table.name.clone(),
                    table.aggregate.clone(),
                    table.key.clone(),
                    names.read,
                    names.singular,
                    at,
                ));
            }
        }
        let readable: Vec<crate::fact::Readable<'_>> = readable_owned
            .iter()
            .map(|(name, aggregate, key, read, singular, at)| {
                let across = table_acrosses
                    .iter()
                    .find(|(_, table, _)| table == name)
                    .map(|(_, _, across)| across)
                    .unwrap_or(&acrosses[*at]);
                crate::fact::Readable {
                    name,
                    aggregate,
                    key: key.as_ref(),
                    read: read.clone(),
                    singular: singular.clone(),
                    across: Some(across),
                }
            })
            .collect();

        // Each fact: as the formula `Tie::fact`, as the code of `Knit::checks`, and its reading
        // in `Knit::completes`.
        let mut fact_arms = Vec::new();
        let mut check_arms = Vec::new();
        let mut complete_arms = Vec::new();
        let reading = Ident::new("reading", Span::mixed_site());
        for routed in left
            .context
            .commands
            .iter()
            .filter(|c| c.kind == Kind::External)
        {
            let fact = tie.facts.iter().find(|f| f.name == routed.name);
            let Some(fact) = fact else {
                let any = command_pattern(left, routed, None, None);
                fact_arms.push(quote! { #any => true });
                check_arms.push(quote! { #any => true });
                let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
                let held =
                    command_pattern(left, routed, Some(&quote! { #k }), Some(&quote! { #c }));
                complete_arms.push(quote! { #held => #held });
                continue;
            };
            let expr = &fact.fact;
            let mut seen = vec![Ident::new("command", fact.name.span())];
            seen.extend(fact.key.clone());
            crate::fact::bindings(expr, &readable, &seen)?;
            let walks = crate::fact::questions(&fact.name, None, expr, &readable)?;
            if !walks.is_empty() {
                return Err(syn::Error::new(
                    fact.name.span(),
                    format!(
                        "the fact of `{}` walks a whole table of another context, or a list that \
                         reads one: a tie reads another context's tables by key, and anything \
                         wider is a question that context opens, written by hand, `questions {{ \
                         spec_..(<tables>, <value>: <type>); }}` in its `open`",
                        fact.name
                    ),
                ));
            }
            crate::fact::determined(expr).map_err(|(at, message)| syn::Error::new(at, message))?;
            // Each aggregate the fact names, by the name its context gives it out under, as in
            // the invariants across.
            let mut given: Vec<(String, TokenStream)> = Vec::new();
            for context in std::iter::once(left).chain(self.to.iter()) {
                for table in &context.context.tables {
                    given.push((
                        table.aggregate.to_string(),
                        context.aliased(&table.aggregate),
                    ));
                }
            }
            let formula = given_out(
                &crate::fact::written(expr, &readable, Mode::Formula)?,
                &given,
            );
            let (code, _) = crate::fact::through_port(expr, &readable, &[])?;
            let code = given_out(&code, &given);
            let (read, _) = crate::fact::reading(expr, &readable, &[], &reading)?;
            let read = given_out(&read, &given);
            let all = quote! { #expr };
            let command_bound =
                if crate::fields::uses(&all, &Ident::new("command", Span::call_site())) {
                    quote! { command }
                } else {
                    quote! { _ }
                };
            let key_bound = match &fact.key {
                Some(key) if crate::fields::uses(&all, key) => quote! { #key },
                Some(_) | None => quote! { _ },
            };
            let held = command_pattern(left, routed, Some(&key_bound), Some(&command_bound));
            fact_arms.push(quote_spanned! {fact.name.span()=> #held => #formula });
            check_arms.push(quote_spanned! {fact.name.span()=> #held => #code });
            let k = crate::fields::own("key");
            let pattern = command_pattern(
                left,
                routed,
                Some(&quote! { #k }),
                Some(&quote! { command }),
            );
            let rebuilt = command_pattern(
                left,
                routed,
                Some(&quote! { #k }),
                Some(&quote! { #reading }),
            );
            let bind_key = match &fact.key {
                Some(key) if crate::fields::uses(&all, key) => quote! { let #key = #k; },
                Some(_) | None => quote! {},
            };
            complete_arms.push(quote_spanned! {fact.name.span()=>
                #pattern => {
                    #bind_key
                    let mut #reading = command;
                    #read
                    #rebuilt
                }
            });
        }

        // What each row of the tie issues, as the formula `then_left`, its code, and the entries.
        let mut then_arms = Vec::new();
        let mut issue_arms = Vec::new();
        let mut weigh_arms = Vec::new();
        for row in &self.rows {
            let pattern = self.row_pattern(row, true);
            let mut formulas = Vec::new();
            let mut codes = Vec::new();
            let mut weighs = Vec::new();
            for (at, routed, key, value) in &row.issued {
                let (entry_formula, entry_code) = self.entry_value(*at, routed, *key, value);
                let (locator, o) = (&locators[*at], &others[*at]);
                formulas.push(quote_spanned! {routed.span()=>
                    trustbelt_domain::policy::Then::Now(<#locator as #both_frame::Finds<#o, #t>>::internal(#entry_formula))
                });
                codes.push(quote_spanned! {routed.span()=>
                    ::trustbelt_domain::policy::Then::Now(#locator::lifted(#entry_code))
                });
                weighs.push(quote_spanned! {routed.span()=>
                    <#locator as #both_frame::Finds<#o, #t>>::entry_lifts(<#t as #frame::BoundedContext>::initial(), #entry_formula);
                    <#o as #both_frame::Open>::entries_weigh_less(#entry_formula);
                });
            }
            then_arms.push((
                pattern.clone(),
                quote! { ::vstd::prelude::seq![#(#formulas),*] },
            ));
            issue_arms.push((pattern.clone(), quote! { vec![#(#codes),*] }));
            weigh_arms.push((pattern, quote! { #(#weighs)* }));
        }
        let heaviest: Vec<TokenStream> = locators
            .iter()
            .zip(&others)
            .map(|(locator, o)| {
                quote! { <#locator as #both_frame::Finds<#o, #t>>::above() + <#o as #both_frame::Open>::deepest() }
            })
            .collect();

        // The commands of the left whose chains never reach a row of the tie.
        let calm_fn = Ident::new(&format!("{left_snake}_calm"), tie.left.span());
        let routed_of_left = quote! { #frame::Routed<#external, #internal> };
        let mut calm_arms = Vec::new();
        for routed in &left.context.commands {
            let any = command_pattern(left, routed, None, None);
            let calm = !self.crosses(&routed.name);
            let wrapped = match routed.kind {
                Kind::External => quote! { #frame::Routed::External(#any) },
                Kind::Internal => quote! { #frame::Routed::Internal(#any) },
            };
            calm_arms.push(quote! { #wrapped => #calm });
        }
        let no_internal = !left
            .context
            .commands
            .iter()
            .any(|c| c.kind == Kind::Internal);
        if no_internal {
            calm_arms.push(quote! { #frame::Routed::Internal(_) => true });
        }

        // The proof that the calm commands never reach a row: a lemma for each piece of them.
        let calm_commands: Vec<&CommandDecl> = left
            .context
            .commands
            .iter()
            .filter(|c| !self.crosses(&c.name))
            .collect();
        let mut calm_lemmas = Vec::new();
        let mut calm_calls = Vec::new();
        let calm_ensures = quote! {
            match #the_context.step(#the_routed) {
                Ok((_, Some(event))) => #as_tie::then_left(event).len() == 0
                    && #both_frame::all_calm::<#l>(#as_left::reaction(event), #calm_fn()),
                Ok((_, None)) | Err(_) => true,
            }
        };
        for (piece, commands) in calm_commands.chunks(10).enumerate() {
            let lemma = Ident::new(
                &format!("lemma_{left_snake}_calm_{}", piece + 1),
                tie.left.span(),
            );
            let mut within = Vec::new();
            let mut steps = Vec::new();
            for routed in commands {
                let any = command_pattern(left, routed, None, None);
                let wrap = |inner: TokenStream| match routed.kind {
                    Kind::External => quote! { #frame::Routed::External(#inner) },
                    Kind::Internal => quote! { #frame::Routed::Internal(#inner) },
                };
                within.push(wrap(any));
                let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
                let held = wrap(command_pattern(
                    left,
                    routed,
                    Some(&quote! { #k }),
                    Some(&quote! { #c }),
                ));
                let step = Ident::new(&format!("step_{}", snake(&routed.name)), routed.name.span());
                let arguments = match routed.key {
                    Some(_) => quote! { #k, #c },
                    None => quote! { #c },
                };
                steps.push(quote! {
                    if let #held = #the_routed {
                        assert(#the_context.step(#the_routed) == #the_context.#step(#arguments));
                    }
                });
            }
            let within: Vec<TokenStream> = within
                .iter()
                .map(|p| quote! { (#the_routed matches #p) })
                .collect();
            let doc = format!(
                " `Link::calm_is_closed` for a piece of the commands of `{left_name}` whose chains \
                 stay in it: the step of each issues nothing into the contexts after it, and its \
                 policy only commands that stay too."
            );
            calm_lemmas.push(quote! {
                #[doc = #doc]
                pub proof fn #lemma<#generics>(#the_context: #l, #the_routed: #routed_of_left)
                    requires
                        #calm_fn()(#the_routed),
                        #(#within)||*,
                    ensures
                        #calm_ensures,
                {
                    hide(<#l as #frame::BoundedContext>::step);
                    broadcast use #group;
                    #(#steps)*
                }
            });
            calm_calls.push(quote! {
                if #(#within)||* { #lemma::<#t, #(#locators),*>(#the_context, #the_routed); }
            });
        }
        if no_internal {
            calm_calls.push(quote! {
                if #the_routed is Internal { #the_context.lemma_no_internal_command_is_carried_out(#the_routed); }
            });
        }

        // Each external command of the left in the pair: a calm command through the frame's
        // lemma, with the block's proof that its step keeps the invariants across; a direct
        // crossing through the block's crossing proof; any other through `proofs`.
        let mut runs_arms = Vec::new();
        let mut run_lemmas = Vec::new();
        let mut left_steps: Option<(Ident, TokenStream)> = None;
        for routed in left
            .context
            .commands
            .iter()
            .filter(|c| c.kind == Kind::External)
        {
            let command_name = &routed.name;
            let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
            let held = command_pattern(left, routed, Some(&quote! { #k }), Some(&quote! { #c }));
            let arguments = match routed.key {
                Some(_) => quote! { #k, #c },
                None => quote! { #c },
            };
            let call = if let Some(lemma) = self.proof_of(None, command_name) {
                let ensured = crate::told::assert(
                    lemma.span(),
                    &format!(
                        "`{lemma}` does not ensure what `proofs` names it for: a lemma of \
                         `{command_name}` of `{left_name}` takes the pair, the key and the command, \
                         requires `both.sound()` and its facts true, and ensures the frame's \
                         `faithful(both, External::{command_name}(..))`; write its `ensures` as the \
                         template of `trustbelt docs blocks tie proofs` does"
                    ),
                    &quote! { #both_frame::faithful(#the_both, #the_command) },
                );
                quote_spanned! {lemma.span()=> #lemma(#the_both, #arguments); #ensured }
            } else if !self.crosses(command_name) {
                if !has_invariants {
                    quote! {}
                } else if Self::leads_on(&left.context, command_name)
                    && let Some(chain) = self.line_of(command_name, true)
                {
                    // A line of commands that stays in the left: walked as a crossing is, so
                    // that what each step carries to the next is known.
                    let lemma = Ident::new(
                        &format!("lemma_{}_keeps_the_invariants_across", snake(command_name)),
                        command_name.span(),
                    );
                    run_lemmas.push(self.crosses_directly(
                        routed, &chain, &lemma, &generics, &locators, &others, &across_of,
                    )?);
                    quote! { #lemma::<#t, #(#locators),*>(#the_both, #arguments); }
                } else if Self::leads_on(&left.context, command_name) {
                    let steps = left_steps.get_or_insert_with(|| {
                        self.left_steps_keep(&calm_fn, &generics, &locators, &others)
                    });
                    let steps = &steps.0;
                    quote! {
                        #steps::<#t, #(#locators),*>(#the_both.right);
                        <Self as #both_frame::Link<#l, #t>>::calm_is_closed();
                        #both_frame::lemma_left_runs_calm_kept::<#l, #t, Self>(#the_both, #the_command, #calm_fn());
                    }
                } else {
                    let lemma = Ident::new(
                        &format!("lemma_{}_keeps_the_invariants_across", snake(command_name)),
                        command_name.span(),
                    );
                    run_lemmas.push(
                        self.keeps_across(routed, &lemma, &calm_fn, &generics, &locators, &others)?,
                    );
                    quote! { #lemma::<#t, #(#locators),*>(#the_both, #arguments); }
                }
            } else if self.chain_of(command_name).is_none() {
                // At the first row of the tie the command's chain reaches.
                let row = self
                    .first_row_reached(command_name)
                    .map_or_else(|| tie.left.span(), |row| row.event.span());
                return Err(syn::Error::new(
                    row,
                    format!(
                        "the chain of `{command_name}` of `{left_name}` reaches this row, and the \
                         block proves two kinds of command alone: one whose chain stays in \
                         `{left_name}`, and one whose chain is a line to one crossing, each event \
                         issuing one command at once, the last one entry for each row of the tie, \
                         through at most {MOST_LINKS} commands. This chain crosses more than once, \
                         or issues several commands at once, or is longer: write a lemma by hand \
                         with the `ensures` of the frame's `faithful` and name it in `proofs`, \
                         `{command_name} proved by lemma_..;`, from the template of `trustbelt \
                         docs blocks tie proofs`"
                    ),
                ));
            } else {
                let lemma = Ident::new(
                    &format!("lemma_{}_crosses", snake(command_name)),
                    command_name.span(),
                );
                let chain = self.chain_of(command_name).unwrap_or_default();
                run_lemmas.push(self.crosses_directly(
                    routed, &chain, &lemma, &generics, &locators, &others, &across_of,
                )?);
                quote! { #lemma::<#t, #(#locators),*>(#the_both, #arguments); }
            };
            let calm_run = if self.crosses(command_name)
                || self.proof_of(None, command_name).is_some()
                || (has_invariants && Self::leads_on(&left.context, command_name))
            {
                quote! {}
            } else {
                quote! {
                    <Self as #both_frame::Link<#l, #t>>::calm_is_closed();
                    #both_frame::lemma_left_runs_calm::<#l, #t, Self>(#the_both, #the_command, #calm_fn());
                }
            };
            runs_arms.push(quote! { #held => { #call #calm_run } });
        }
        if let Some((_, lemmas)) = left_steps {
            run_lemmas.push(lemmas);
        }

        // The entries of the left keep the invariants across.
        let mut enters_arms = Vec::new();
        if let Some(opens) = left.opens() {
            for routed in left
                .context
                .commands
                .iter()
                .filter(|c| c.kind == Kind::Internal)
            {
                let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
                let held =
                    command_pattern(left, routed, Some(&quote! { #k }), Some(&quote! { #c }));
                if !opens.entries.iter().any(|e| e.name == routed.name) || !has_invariants {
                    enters_arms.push(quote! { #held => {} });
                    continue;
                }
                let lemma = Ident::new(
                    &format!(
                        "lemma_{}_enters_keeping_the_invariants_across",
                        snake(&routed.name)
                    ),
                    routed.name.span(),
                );
                let arguments = match routed.key {
                    Some(_) => quote! { #k, #c },
                    None => quote! { #c },
                };
                run_lemmas
                    .push(self.enters_keeping(routed, &lemma, &generics, &locators, &others)?);
                enters_arms.push(quote! { #held => { #lemma::<#t, #(#locators),*>(#the_left, #the_right, #arguments); } });
            }
        }
        let enters_body = if enters_arms.is_empty() || no_internal {
            quote! {}
        } else {
            quote! { match #the_command { #(#enters_arms)* } }
        };

        // What each context after the left keeps of the invariants across, every command and
        // entry of its own.
        let mut keep_lemmas = Vec::new();
        let mut right_keeps = Vec::new();
        let mut right_enters = Vec::new();
        for (at, other) in self.to.iter().enumerate() {
            let (across_fn, any) = &across_of[at];
            if !any {
                continue;
            }
            let lemma = Ident::new(
                &format!(
                    "lemma_{}_keeps_{left_snake}_across",
                    snake(&other.context.name)
                ),
                tie.left.span(),
            );
            keep_lemmas.push(self.other_keeps(at, &lemma, across_fn)?);
            let (locator, o) = (&locators[at], &others[at]);
            right_keeps.push(quote! {
                #lemma(#the_left);
                assert(#across_fn(#the_left)(<#locator as #both_frame::Finds<#o, #t>>::part(#the_right)));
                <#locator as #both_frame::Finds<#o, #t>>::kept_by_command(#the_right, #the_routed, #across_fn(#the_left));
            });
            right_enters.push(quote! {
                #lemma(#the_left);
                assert(#across_fn(#the_left)(<#locator as #both_frame::Finds<#o, #t>>::part(#the_right)));
                <#locator as #both_frame::Finds<#o, #t>>::kept_by_entry(#the_right, #the_command, #across_fn(#the_left));
            });
        }

        // What the examples of the left suppose of the contexts after it.
        let stands: Vec<TokenStream> = locators
            .iter()
            .zip(&others)
            .map(|(locator, o)| {
                quote! {
                    <#locator as #both_frame::Finds<#o, #t>>::part_stands(#the_right);
                    <#locator as #both_frame::Finds<#o, #t>>::part_sound(#the_right);
                }
            })
            .collect();
        let others_named: Vec<String> = self
            .to
            .iter()
            .map(|c| format!("`{}`", c.context.name))
            .collect();
        let fits_message = format!(
            "a fact of the tie is not true of a command of the examples of `{left_name}` wherever \
             {} stand as their `stands` says: an example of `{left_name}` is carried out after \
             their stage in the joined context, so each command it sends states a true fact there. \
             Make `stands` say what the facts read, where every entry keeps it, or change the \
             example's command",
            crate::document::text::listed(&others_named, "and")
        );
        let kind = Ident::new("kind", Span::mixed_site());
        // Each fact asserted at its own row of `facts`, of the command it is the fact of.
        let fits_at = |sent: &TokenStream| -> TokenStream {
            let the_sent = crate::fields::own("sent");
            let each: Vec<TokenStream> = tie
                .facts
                .iter()
                .map(|fact| {
                    let command = Ident::new(&fact.name.to_string(), Span::call_site());
                    let message = format!(
                        "the fact of `{}` is not true of a command `{}` of the examples of \
                         `{left_name}` wherever {} stand as their `stands` says: an example of \
                         `{left_name}` is carried out after their stage in the joined context, so \
                         each command it sends states a true fact there. Make `stands` say what \
                         this fact reads, where every entry keeps it, or change the example's \
                         command",
                        fact.name,
                        fact.name,
                        crate::document::text::listed(&others_named, "and")
                    );
                    let assert = crate::told::assert(
                        fact.name.span(),
                        &message,
                        &quote! { #as_tie::fact(#the_right, #the_sent) },
                    );
                    quote! { if #the_sent is #command { #assert } }
                })
                .collect();
            quote! {
                let #the_sent = #sent;
                #(#each)*
            }
        };
        let _ = &fits_message;
        let stage_fits = fits_at(&quote! { <#l as #both_frame::Open>::stage()[#the_index] });
        let example_fits = fits_at(&quote! {
            if #the_index < <#l as #frame::Sound>::carried_example(#kind).0.len() {
                <#l as #frame::Sound>::carried_example(#kind).0[#the_index]
            } else {
                <#l as #frame::Sound>::carried_example(#kind).2
            }
        });

        // The code: `Knit`, over the working set of the left and of what follows it.
        let left_working = left.named(&crate::names::working_of(left_name));
        let left_port = left.named(&crate::names::port_of(left_name));
        let wt = Ident::new("WT", Span::mixed_site());
        let rl = Ident::new("RL", Span::mixed_site());
        let mut knit_generics = vec![
            quote! { #rl: #left_port },
            quote! { #wt: ::trustbelt_domain::work::Working },
        ];
        for (at, other) in self.to.iter().enumerate() {
            let r = Ident::new(&format!("R{}", at + 1), Span::mixed_site());
            let working = other.named(&crate::names::working_of(&other.context.name));
            let port = other.named(&crate::names::port_of(&other.context.name));
            let locator = &locators[at];
            knit_generics.push(quote! { #r: #port });
            knit_generics.push(quote! {
                #locator: ::trustbelt_domain::pair::Locates<#wt, Found = #working<#r>>
                    + ::trustbelt_domain::pair::Reaches<#working<#r>, #wt>
            });
        }
        let the_working_left = crate::fields::own("left_working");
        let docs = &tie.docs;
        let tie_doc = format!(
            " What ties `{left_name}` to {}, wherever each stands in what follows `{left_name}` \
             (`F1`, ..): the facts its commands state of them, what its events issue into them at \
             once, and the invariants across.",
            crate::document::text::listed(&others_named, "and")
        );
        let phantom = quote! { core::marker::PhantomData<(#(#locators,)*)> };
        let fixed_uses = [
            "External",
            "Internal",
            "ExternalKind",
            "DomainEvent",
            "Request",
            "Rejection",
            "Actor",
            "Awaited",
        ]
        .iter()
        .map(|f| {
            let f = Ident::new(f, Span::call_site());
            quote! { #f }
        });
        let other_paths = self.to.iter().map(|c| &c.path);
        let traits = crate::names::spec_traits();
        let tie_text = &tie.text;
        let carrier_name = Ident::new(&tie_name.to_string(), Span::call_site());
        let module_doc = format!(
            " What `bounded_context!` writes for the tie of `{left_name}` to {}: its type, its \
             formulas, the proofs of `Joint` and `Link`, and its code.",
            crate::document::text::listed(&others_named, "and")
        );
        let then_type = quote! { ::trustbelt_domain::both::ThenOf<#t> };
        let then_working = quote! { ::trustbelt_domain::pair::ThenOfWorking<#wt> };
        let then_body = if_lets(
            &quote! { #the_happened },
            &then_arms,
            &quote! { ::vstd::prelude::Seq::empty() },
        );
        let issue_body = if_lets(
            &quote! { *#the_happened },
            &issue_arms,
            &quote! { Vec::new() },
        );
        let weigh_body = if_lets(&quote! { #the_happened }, &weigh_arms, &quote! {});
        let calm_body =
            quote! { |#the_routed: #routed_of_left| match #the_routed { #(#calm_arms,)* } };
        let fact_body = quote! { match #the_command { #(#fact_arms,)* } };
        let check_body = quote! { match *#the_routed { #(#check_arms,)* } };
        let complete_body = quote! {
            match <#left_working<#rl> as ::trustbelt_domain::work::Completes>::complete(#the_working_left, #the_routed) {
                #(#complete_arms,)*
            }
        };
        let in_one = crate::names::spec_traits();
        let _ = in_one;
        Ok(quote! {
            ::vstd::prelude::verus! {
            #[doc = #module_doc]
            mod #module {
                use super::*;
                use #pl::*;
                #(use #other_paths::*;)*
                use #pl::{#(#fixed_uses),*};
                #[cfg(verus_only)]
                use ::trustbelt_domain::context::{BoundedContext as _, Chained as _, Sound as _};
                #[cfg(verus_only)]
                use ::trustbelt_domain::both::Open as _;
                #traits

                #(#docs)*
                #[doc = #tie_doc]
                pub struct #tie_name<#(#locators),*> {
                    pub at: #phantom,
                }

                #across_enum

                #(#invariant_fns)*

                #(#across_fns)*

                /// The commands of the left whose chains never reach a row of the tie.
                pub open spec fn #calm_fn() -> spec_fn(#routed_of_left) -> bool {
                    #calm_body
                }

                impl<#generics> #both_frame::Tie<#l, #t> for #tie_ty {
                    type Invariant = #invariant_type;

                    open spec fn keeps(#the_left: #l, #the_right: #t, #the_invariant: #invariant_type) -> bool {
                        #keeps
                    }

                    open spec fn holds(#the_left: #l, #the_right: #t) -> bool {
                        #holds
                    }

                    open spec fn broken(#the_invariant: #invariant_type) -> Option<(#l, #t)> {
                        #broken_body
                    }

                    open spec fn fact(#the_right: #t, #the_command: #external) -> bool {
                        #fact_body
                    }

                    open spec fn then_left(#the_happened: #domain_event) -> ::vstd::prelude::Seq<#then_type> {
                        #then_body
                    }

                    open spec fn heaviest() -> ::vstd::prelude::nat {
                        #(#heaviest)+*
                    }

                    open spec fn calm() -> spec_fn(#routed_of_left) -> bool {
                        #calm_fn()
                    }
                }

                impl<#generics> #both_frame::Joint<#l, #t> for #tie_ty {
                    proof fn issued_weigh_less(#the_happened: #domain_event, #the_index: ::vstd::prelude::int) {
                        #weigh_body
                    }

                    proof fn put_off_left(#the_right: #t, #the_happened: #domain_event, #the_index: ::vstd::prelude::int) {
                        broadcast use #group;
                    }

                    proof fn put_off_into_right(#the_right: #t, #the_happened: #domain_event, #the_index: ::vstd::prelude::int) {
                    }
                }

                #(#calm_lemmas)*

                #(#run_lemmas)*

                #(#keep_lemmas)*

                impl<#generics> #both_frame::Link<#l, #t> for #tie_ty {
                    proof fn holds_is_every_kept(#the_left: #l, #the_right: #t) {
                        #every_kept
                    }

                    proof fn broken_is_broken(#the_invariant: #invariant_type) {
                        #broken_proof
                    }

                    proof fn initial_holds() {
                        #(#parts_of_initial)*
                        #(#initially)*
                    }

                    proof fn calm_is_closed() {
                        assert forall|#the_context: #l, #the_routed: #routed_of_left| #![trigger #the_context.step(#the_routed)] #calm_fn()(#the_routed) implies #calm_ensures by {
                            #(#calm_calls)*
                        }
                    }

                    proof fn entries_stay(#the_command: #internal) {
                    }

                    proof fn left_runs(#the_both: #both_ty, #the_command: #external) {
                        match #the_command { #(#runs_arms)* }
                    }

                    proof fn left_enters(#the_left: #l, #the_right: #t, #the_command: #internal) {
                        #enters_body
                    }

                    proof fn right_keeps(#the_left: #l, #the_right: #t, #the_routed: <#t as #frame::BoundedContext>::External) {
                        #(#right_keeps)*
                    }

                    proof fn right_enters(#the_left: #l, #the_right: #t, #the_command: <#t as #frame::BoundedContext>::Internal) {
                        #(#right_enters)*
                    }

                    proof fn stage_fits(#the_right: #t, #the_index: ::vstd::prelude::int) {
                        #(#stands)*
                        #stage_fits
                    }

                    proof fn example_fits(#the_right: #t, #kind: <#l as #frame::BoundedContext>::ExternalKind, #the_index: ::vstd::prelude::int) {
                        #(#stands)*
                        #example_fits
                    }
                }

                #(#questions)*

                impl<#(#knit_generics),*> ::trustbelt_domain::pair::Knit<#left_working<#rl>, #wt> for #tie_ty
                where
                    <#wt as ::trustbelt_domain::work::Working>::Context: #both_frame::Open,
                {
                    fn issues(#the_happened: &#domain_event) -> (then: Vec<#then_working>) {
                        #issue_body
                    }

                    fn checks(#the_right: &mut #wt, #the_routed: &#external) -> (truthful: bool) {
                        #check_body
                    }

                    fn completes(#the_working_left: &mut #left_working<#rl>, #the_right: &mut #wt, #the_routed: #external) -> (read: #external) {
                        #complete_body
                    }
                }
            }
            pub use #module::*;
            }

            #[doc(hidden)]
            #[macro_export]
            macro_rules! #carrier_name {
                (@shown [$next:path $(, $rest:path)*] $($gathered:tt)*) => {
                    $next! { @shown [$($rest),*] $($gathered)* { $crate { #tie_text } } }
                };
                (@shown [] $($gathered:tt)*) => {
                    ::trustbelt_macros::bounded_context! { @shown [] $($gathered)* { $crate { #tie_text } } }
                };
            }
        })
    }

    /// Whether a command's events issue several entries at once in a row of the tie.
    fn issues_several(&self, command: &Ident) -> bool {
        self.rows
            .iter()
            .any(|r| *r.command == *command && r.issued.len() > 1)
    }

    /// The pattern of the event of a row, with the key bound where `bind` and the row reads it,
    /// and the fields it names bound.
    fn row_pattern(&self, row: &Row<'_>, bind: bool) -> TokenStream {
        let left = self.left;
        let aggregate = &row.group.aggregate;
        let aggregate_path = left.aliased(aggregate);
        let _ = aggregate_path;
        let domain_event = left.fixed("DomainEvent");
        let aggregate_event = left.aliased(&crate::names::event_of(aggregate));
        let command_event = left.aliased(&crate::names::event_of(row.command));
        let (command, event) = (row.command, row.event);
        let fields = crate::bounded_context::row_fields(row.fields);
        let fields = if row.fields.is_empty() {
            quote! { { .. } }
        } else {
            fields
        };
        let aggregate_variant = Ident::new(&aggregate.to_string(), aggregate.span());
        let issued: TokenStream = row
            .issued
            .iter()
            .map(|(_, _, key, value)| quote! { #key #value })
            .collect();
        match (
            &row.group.key,
            self.left
                .context
                .tables
                .iter()
                .find(|t| t.aggregate == *aggregate)
                .and_then(|t| t.key.as_ref()),
        ) {
            (Some(key), Some(_)) => {
                let key = if bind && crate::fields::uses(&issued, key) {
                    quote! { #key }
                } else {
                    quote! { _ }
                };
                quote_spanned! {event.span()=>
                    #domain_event::#aggregate_variant(#key, #aggregate_event::#command(#command_event::#event #fields))
                }
            }
            _ => quote_spanned! {event.span()=>
                #domain_event::#aggregate_variant(#aggregate_event::#command(#command_event::#event #fields))
            },
        }
    }

    /// An entry a row issues, as a formula and as code: `members::Internal::Reward(member,
    /// members::Reward)`.
    fn entry_value(
        &self,
        at: usize,
        routed: &Ident,
        key: Option<&Expr>,
        value: &TokenStream,
    ) -> (TokenStream, TokenStream) {
        let other = &self.to[at];
        let internal = other.fixed("Internal");
        let value = other.command_value(value);
        let name = Ident::new(&routed.to_string(), routed.span());
        let written = |mode: Mode| {
            let value = twin(&value, mode);
            match key {
                Some(key) => {
                    let key = twin(&quote! { #key }, mode);
                    quote! { #internal::#name(#key, #value) }
                }
                None => quote! { #internal::#name(#value) },
            }
        };
        (written(Mode::Formula), written(Mode::Code))
    }

    /// The step of a command of a context, by the frame's lemma of its table.
    fn of_step(
        context: &Context,
        routed: &CommandDecl,
        at: &TokenStream,
        key: &TokenStream,
        command: &TokenStream,
    ) -> TokenStream {
        let table = context
            .table(&routed.table)
            .expect("a command's table is a table of its context");
        let (table_name, name) = (
            &table.name,
            Ident::new(&routed.name.to_string(), routed.name.span()),
        );
        let decider = context.aliased(&name);
        let domain_event = context.fixed("DomainEvent");
        match &table.key {
            Some(key_type) => {
                let lemma = if routed.creates {
                    quote! { ::trustbelt_domain::context::lemma_created_in }
                } else {
                    quote! { ::trustbelt_domain::context::lemma_handled_in }
                };
                quote! { #lemma::<#key_type, #decider, #domain_event>(#at.#table_name, #key, #command); }
            }
            None => quote! {
                ::trustbelt_domain::context::lemma_handled_alone::<#decider, #domain_event>(#at.#table_name, #command);
            },
        }
    }

    /// The parameters of a command of a context, its key and the command.
    fn parameters(
        context: &Context,
        routed: &CommandDecl,
        key: &Ident,
        command: &Ident,
    ) -> TokenStream {
        let decider = context.aliased(&routed.name);
        match context.table(&routed.table).and_then(|t| t.key.as_ref()) {
            Some(key_type) => quote! { #key: #key_type, #command: #decider },
            None => quote! { #command: #decider },
        }
    }

    /// The invariants across, of the left as `left` gives it beside each context after it as
    /// `part` gives it, asserted at each invariant's name with `message`.
    fn invariants_held(
        &self,
        left: &TokenStream,
        part: &dyn Fn(usize) -> TokenStream,
        message: &dyn Fn(&Invariant) -> String,
        only: Option<usize>,
    ) -> Vec<TokenStream> {
        self.tie
            .invariants
            .iter()
            .zip(&self.reads)
            .filter(|(_, read)| only.is_none_or(|only| **read == only))
            .map(|(invariant, at)| {
                let function = &invariant.name;
                let part = part(*at);
                crate::told::assert(
                    function.span(),
                    &message(invariant),
                    &quote_spanned! {function.span()=> #function(#left, #part) },
                )
            })
            .collect()
    }

    /// The block's proof that every step of a command of the left whose chain stays in it keeps
    /// the invariants across with the contexts after it as they stand: a lemma for each piece of
    /// ten commands, and the lemma that gathers them into the frame's `steps_keep_calm`, which
    /// the frame carries along any chain of them (`lemma_left_runs_calm_kept`). Its name, and the
    /// lemmas.
    fn left_steps_keep(
        &self,
        calm_fn: &Ident,
        generics: &TokenStream,
        locators: &[Ident],
        others: &[TokenStream],
    ) -> (Ident, TokenStream) {
        let left = self.left;
        let l = left.ty();
        let left_name = &left.context.name;
        let left_snake = snake(left_name);
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let t = Ident::new("T", Span::mixed_site());
        let tie_name = crate::fields::joined(self.tie.left.span(), &[&self.tie.left, &"Tie"]);
        let tie_ty = quote! { #tie_name<#(#locators),*> };
        let (external, internal, group) = (
            left.fixed("External"),
            left.fixed("Internal"),
            left.fixed("group_context"),
        );
        let routed_of_left = quote! { #frame::Routed<#external, #internal> };
        let (the_context, the_right, the_routed, the_after) = (
            crate::fields::own("context"),
            crate::fields::own("right"),
            crate::fields::own("routed"),
            crate::fields::own("after"),
        );
        let calm: Vec<&CommandDecl> = left
            .context
            .commands
            .iter()
            .filter(|c| !self.crosses(&c.name))
            .collect();
        let name = Ident::new(
            &format!("lemma_{left_snake}_steps_keep_the_invariants_across"),
            self.tie.left.span(),
        );
        let implies = crate::formula::implies();
        let mut lemmas = Vec::new();
        let mut calls = Vec::new();
        for (piece, commands) in calm.chunks(10).enumerate() {
            let lemma = Ident::new(
                &format!("lemma_{left_snake}_steps_keep_across_{}", piece + 1),
                self.tie.left.span(),
            );
            let mut within = Vec::new();
            let mut steps = Vec::new();
            for routed in commands {
                let command_name = &routed.name;
                let wrap = |inner: TokenStream| match routed.kind {
                    Kind::External => quote! { #frame::Routed::External(#inner) },
                    Kind::Internal => quote! { #frame::Routed::Internal(#inner) },
                };
                within.push(wrap(command_pattern(left, routed, None, None)));
                let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
                let held = wrap(command_pattern(
                    left,
                    routed,
                    Some(&quote! { #k }),
                    Some(&quote! { #c }),
                ));
                let of_step = Self::of_step(
                    left,
                    routed,
                    &quote! { #the_context },
                    &quote! { #k },
                    &quote! { #c },
                );
                let step = Ident::new(
                    &format!("step_{}", snake(command_name)),
                    command_name.span(),
                );
                let arguments = match routed.key {
                    Some(_) => quote! { #k, #c },
                    None => quote! { #c },
                };
                let held_after = self.invariants_held(
                    &quote! { #the_after },
                    &|k| {
                        let (locator, o) = (&locators[k], &others[k]);
                        quote! { <#locator as #both_frame::Finds<#o, #t>>::part(#the_right) }
                    },
                    &|invariant| {
                        format!(
                            "the invariant across `{}` is not kept by a step of `{command_name}` \
                             of `{left_name}`, with the contexts after it as they stand: the block \
                             proves each step of a command whose chain stays in `{left_name}` with \
                             what Verus finds alone, and the frame carries it along the chain. \
                             Where the step can break it, the command lacks a fact (`facts: \
                             tied` and a fact in the tie) or its decision is wrong; where it \
                             cannot, write a lemma by hand for the command that leads to it, and \
                             name it in `proofs` (`trustbelt docs blocks tie proofs`)",
                            invariant.name
                        )
                    },
                    None,
                );
                steps.push(quote! {
                    if let #held = #the_routed {
                        #of_step
                        assert(#the_context.step(#the_routed) == #the_context.#step(#arguments));
                        if #the_context.step(#the_routed) is Ok {
                            let #the_after = #the_context.step(#the_routed)->Ok_0.0;
                            #(#held_after)*
                        }
                    }
                });
            }
            let within: Vec<TokenStream> = within
                .iter()
                .map(|p| quote! { (#the_routed matches #p) })
                .collect();
            let doc = format!(
                " A piece of the commands of `{left_name}` whose chains stay in it: each step of \
                 one keeps the invariants across with the contexts after it as they stand."
            );
            lemmas.push(quote! {
                #[doc = #doc]
                pub proof fn #lemma<#generics>(#the_context: #l, #the_right: #t, #the_routed: #routed_of_left)
                    requires
                        <#tie_ty as #both_frame::Tie<#l, #t>>::holds(#the_context, #the_right),
                        #(#within)||*,
                    ensures
                        match #the_context.step(#the_routed) {
                            Ok((after, _)) => <#tie_ty as #both_frame::Tie<#l, #t>>::holds(after, #the_right),
                            Err(_) => true,
                        },
                {
                    hide(<#l as #frame::BoundedContext>::step);
                    broadcast use #group;
                    #(#steps)*
                }
            });
            calls.push(quote! {
                if #(#within)||* { #lemma::<#t, #(#locators),*>(#the_context, #the_right, #the_routed); }
            });
        }
        let doc = format!(
            " Every step of a command of `{left_name}` whose chain stays in it keeps the \
             invariants across with the contexts after it as they stand, and its policy issues at \
             once only commands that stay too: what the frame carries along a chain."
        );
        let kept = quote! { #both_frame::kept_with::<#l, #t, #tie_ty>(#the_right) };
        lemmas.push(quote! {
            #[doc = #doc]
            pub proof fn #name<#generics>(#the_right: #t)
                ensures
                    #both_frame::steps_keep_calm::<#l>(#kept, #calm_fn()),
            {
                <#tie_ty as #both_frame::Link<#l, #t>>::calm_is_closed();
                assert forall|#the_context: #l, #the_routed: #routed_of_left|
                    #![trigger #the_context.step(#the_routed)]
                    #kept(#the_context) && #calm_fn()(#the_routed)
                    implies match #the_context.step(#the_routed) {
                        Ok((after, happened)) => #kept(after) && (happened matches Some(event)
                            #implies #both_frame::all_calm::<#l>(<#l as #frame::BoundedContext>::reaction(event), #calm_fn())),
                        Err(_) => true,
                    } by {
                    #(#calls)*
                }
            }
        });
        (name, quote! { #(#lemmas)* })
    }

    /// The block's proof that every step of every command of a context after the left keeps the
    /// invariants across with the left as it stands: a lemma for each piece of ten commands, and
    /// the lemma that gathers them into the frame's `steps_keep_calm` over every command, which
    /// the frame carries along any chain of the context (`lemma_chain_keeps`). Its name, and the
    /// lemmas.
    fn other_steps_keep(&self, at: usize, across_fn: &Ident) -> (Ident, TokenStream) {
        let other = &self.to[at];
        let left = self.left;
        let l = left.ty();
        let o = other.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let (other_name, left_name) = (&other.context.name, &left.context.name);
        let (other_snake, left_snake) = (snake(other_name), snake(left_name));
        let (external, internal, group) = (
            other.fixed("External"),
            other.fixed("Internal"),
            other.fixed("group_context"),
        );
        let routed_of = quote! { #frame::Routed<#external, #internal> };
        let (the_left, the_context, the_routed, the_after) = (
            crate::fields::own("left"),
            crate::fields::own("context"),
            crate::fields::own("routed"),
            crate::fields::own("after"),
        );
        let kept = quote! { #across_fn(#the_left) };
        let name = Ident::new(
            &format!("lemma_{other_snake}_steps_keep_{left_snake}_across"),
            self.tie.left.span(),
        );
        let implies = crate::formula::implies();
        let mut lemmas = Vec::new();
        let mut calls = Vec::new();
        let commands: Vec<&CommandDecl> = other.context.commands.iter().collect();
        for (piece, commands) in commands.chunks(10).enumerate() {
            let lemma = Ident::new(
                &format!(
                    "lemma_{other_snake}_steps_keep_{left_snake}_across_{}",
                    piece + 1
                ),
                self.tie.left.span(),
            );
            let mut within = Vec::new();
            let mut steps = Vec::new();
            for routed in commands {
                let command_name = &routed.name;
                let wrap = |inner: TokenStream| match routed.kind {
                    Kind::External => quote! { #frame::Routed::External(#inner) },
                    Kind::Internal => quote! { #frame::Routed::Internal(#inner) },
                };
                within.push(wrap(command_pattern(other, routed, None, None)));
                let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
                let held = wrap(command_pattern(
                    other,
                    routed,
                    Some(&quote! { #k }),
                    Some(&quote! { #c }),
                ));
                let of_step = Self::of_step(
                    other,
                    routed,
                    &quote! { #the_context },
                    &quote! { #k },
                    &quote! { #c },
                );
                let step = Ident::new(
                    &format!("step_{}", snake(command_name)),
                    command_name.span(),
                );
                let arguments = match routed.key {
                    Some(_) => quote! { #k, #c },
                    None => quote! { #c },
                };
                let held_after: Vec<TokenStream> = self
                    .tie
                    .invariants
                    .iter()
                    .zip(&self.reads)
                    .filter(|(_, read)| **read == at)
                    .map(|(invariant, _)| {
                        let function = &invariant.name;
                        crate::told::assert(
                            function.span(),
                            &format!(
                                "the invariant across `{function}` is not kept by a step of \
                                 `{other_name}::{command_name}`, with `{left_name}` as it stands: \
                                 the block proves each step of a command of `{other_name}` with \
                                 what Verus finds alone, and the frame carries it along the chain. \
                                 Where the step can break the invariant, state the rule in the \
                                 context that owns the table it changes; where it cannot, write a \
                                 lemma by hand for the command that leads to it, and name it in \
                                 `proofs`, `{other_name}::<Command> proved by lemma_..;`"
                            ),
                            &quote_spanned! {function.span()=> #function(#the_left, #the_after) },
                        )
                    })
                    .collect();
                steps.push(quote! {
                    if let #held = #the_routed {
                        #of_step
                        assert(#the_context.step(#the_routed) == #the_context.#step(#arguments));
                        if #the_context.step(#the_routed) is Ok {
                            let #the_after = #the_context.step(#the_routed)->Ok_0.0;
                            #(#held_after)*
                        }
                    }
                });
            }
            let within: Vec<TokenStream> = within
                .iter()
                .map(|p| quote! { (#the_routed matches #p) })
                .collect();
            let doc = format!(
                " A piece of the commands of `{other_name}`: each step of one keeps the invariants \
                 across with `{left_name}` as it stands."
            );
            lemmas.push(quote! {
                #[doc = #doc]
                pub proof fn #lemma(#the_left: #l, #the_context: #o, #the_routed: #routed_of)
                    requires
                        #kept(#the_context),
                        #(#within)||*,
                    ensures
                        match #the_context.step(#the_routed) {
                            Ok((after, _)) => #kept(after),
                            Err(_) => true,
                        },
                {
                    hide(<#o as #frame::BoundedContext>::step);
                    broadcast use #group;
                    #(#steps)*
                }
            });
            calls.push(quote! {
                if #(#within)||* { #lemma(#the_left, #the_context, #the_routed); }
            });
        }
        let every = quote! { #both_frame::every::<#o>() };
        let doc = format!(
            " Every step of every command of `{other_name}` keeps the invariants across with \
             `{left_name}` as it stands: what the frame carries along a chain of `{other_name}`."
        );
        lemmas.push(quote! {
            #[doc = #doc]
            pub proof fn #name(#the_left: #l)
                ensures
                    #both_frame::steps_keep_calm::<#o>(#kept, #every),
            {
                assert forall|#the_context: #o, #the_routed: #routed_of|
                    #![trigger #the_context.step(#the_routed)]
                    #kept(#the_context) && #every(#the_routed)
                    implies match #the_context.step(#the_routed) {
                        Ok((after, happened)) => #kept(after) && (happened matches Some(event)
                            #implies #both_frame::all_calm::<#o>(<#o as #frame::BoundedContext>::reaction(event), #every)),
                        Err(_) => true,
                    } by {
                    #(#calls)*
                }
            }
        });
        (name, quote! { #(#lemmas)* })
    }

    /// The block's proof that a calm command of the left, which is its one step, keeps the
    /// invariants across with the contexts after it as they stand, its fact true.
    fn keeps_across(
        &self,
        routed: &CommandDecl,
        lemma: &Ident,
        _calm: &Ident,
        generics: &TokenStream,
        locators: &[Ident],
        others: &[TokenStream],
    ) -> syn::Result<TokenStream> {
        let left = self.left;
        let l = left.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let t = Ident::new("T", Span::mixed_site());
        let tie_name = crate::fields::joined(self.tie.left.span(), &[&self.tie.left, &"Tie"]);
        let tie_ty = quote! { #tie_name<#(#locators),*> };
        let both_ty = quote! { #both_frame::Both<#l, #t, #tie_ty> };
        let command_name = &routed.name;
        let at = command_name.span();
        let (the_both, the_id, the_command, the_routed, the_after) = (
            crate::fields::own_at("both", at),
            crate::fields::own_at("id", at),
            crate::fields::own_at("command", at),
            crate::fields::own_at("routed", at),
            crate::fields::own_at("after", at),
        );
        let parameters = Self::parameters(left, routed, &the_id, &the_command);
        let sent = command_pattern(
            left,
            routed,
            Some(&quote! { #the_id }),
            Some(&quote! { #the_command }),
        );
        let (external, internal, group) = (
            left.fixed("External"),
            left.fixed("Internal"),
            left.fixed("group_context"),
        );
        let of_step = Self::of_step(
            left,
            routed,
            &quote! { #the_both.left },
            &quote! { #the_id },
            &quote! { #the_command },
        );
        let step = Ident::new(&format!("step_{}", snake(command_name)), at);
        let arguments = match routed.key {
            Some(_) => quote! { #the_id, #the_command },
            None => quote! { #the_command },
        };
        let left_name = &left.context.name;
        let held = self.invariants_held(
            &quote! { #the_after },
            &|k| {
                let (locator, o) = (&locators[k], &others[k]);
                quote! { <#locator as #both_frame::Finds<#o, #t>>::part(#the_both.right) }
            },
            &|invariant| {
                format!(
                    "the invariant across `{}` is not kept by `{command_name}` of `{left_name}`, \
                     with the contexts after it as they stand: the block proves the command's one \
                     step with what Verus finds alone. Where the step can break it, the command \
                     lacks a fact (`facts: tied` and a fact in the tie) or its decision is wrong; \
                     where it cannot, write a lemma by hand and name it in `proofs`, \
                     `{command_name} proved by lemma_..;`",
                    invariant.name
                )
            },
            None,
        );
        let implies = crate::formula::implies();
        let generics = generics.clone();
        let doc = format!(
            " Carrying `{command_name}` out in `{left_name}` keeps the invariants across with the \
             contexts after it as they stand: its chain stays in `{left_name}`, and is its one step."
        );
        Ok(quote_spanned! {at=>
            #[doc = #doc]
            pub proof fn #lemma<#generics>(#the_both: #both_ty, #parameters)
                requires
                    #frame::BoundedContext::sound(&#the_both),
                    #frame::BoundedContext::truthful(&#the_both, &#both_frame::Either::Left(#sent)),
                ensures
                    #frame::carried::<#l>(#the_both.left, #frame::Routed::External(#sent)) matches Ok(alone)
                        #implies <#tie_ty as #both_frame::Tie<#l, #t>>::holds(alone.context, #the_both.right),
            {
                hide(<#l as #frame::BoundedContext>::step);
                broadcast use #group;
                let #the_routed = #frame::Routed::<#external, #internal>::External(#sent);
                #of_step
                #frame::lemma_quiet_command::<#l>(#the_both.left, #the_routed);
                assert(#the_both.left.step(#the_routed) == #the_both.left.#step(#arguments));
                if #the_both.left.step(#the_routed) is Ok {
                    let #the_after = #the_both.left.step(#the_routed)->Ok_0.0;
                    #(#held)*
                }
            }
        })
    }

    /// The block's proof that an entry of the left keeps the invariants across.
    fn enters_keeping(
        &self,
        routed: &CommandDecl,
        lemma: &Ident,
        generics: &TokenStream,
        locators: &[Ident],
        others: &[TokenStream],
    ) -> syn::Result<TokenStream> {
        let left = self.left;
        let l = left.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let t = Ident::new("T", Span::mixed_site());
        let tie_name = crate::fields::joined(self.tie.left.span(), &[&self.tie.left, &"Tie"]);
        let tie_ty = quote! { #tie_name<#(#locators),*> };
        let command_name = &routed.name;
        let at = command_name.span();
        let (the_left, the_right, the_id, the_command, the_routed, the_after) = (
            crate::fields::own_at("left", at),
            crate::fields::own_at("right", at),
            crate::fields::own_at("id", at),
            crate::fields::own_at("command", at),
            crate::fields::own_at("routed", at),
            crate::fields::own_at("after", at),
        );
        let parameters = Self::parameters(left, routed, &the_id, &the_command);
        let sent = command_pattern(
            left,
            routed,
            Some(&quote! { #the_id }),
            Some(&quote! { #the_command }),
        );
        let (external, internal, group) = (
            left.fixed("External"),
            left.fixed("Internal"),
            left.fixed("group_context"),
        );
        let of_step = Self::of_step(
            left,
            routed,
            &quote! { #the_left },
            &quote! { #the_id },
            &quote! { #the_command },
        );
        let left_name = &left.context.name;
        let held = self.invariants_held(
            &quote! { #the_after },
            &|k| {
                let (locator, o) = (&locators[k], &others[k]);
                quote! { <#locator as #both_frame::Finds<#o, #t>>::part(#the_right) }
            },
            &|invariant| {
                format!(
                    "the invariant across `{}` is not kept by `{command_name}`, an entry of \
                     `{left_name}`: admit it only where it keeps it, or write a lemma by hand",
                    invariant.name
                )
            },
            None,
        );
        let implies = crate::formula::implies();
        Ok(quote_spanned! {at=>
            /// The block's proof that an entry of the left keeps the invariants across.
            pub proof fn #lemma<#generics>(#the_left: #l, #the_right: #t, #parameters)
                requires
                    #frame::BoundedContext::sound(&#the_left),
                    <#tie_ty as #both_frame::Tie<#l, #t>>::holds(#the_left, #the_right),
                    <#l as #both_frame::Open>::admits(&#the_left, #sent),
                ensures
                    #frame::carried(#the_left, #frame::Routed::Internal(#sent)) matches Ok(done)
                        #implies <#tie_ty as #both_frame::Tie<#l, #t>>::holds(done.context, #the_right),
            {
                hide(<#l as #frame::BoundedContext>::step);
                broadcast use #group;
                let #the_routed = #frame::Routed::<#external, #internal>::Internal(#sent);
                #of_step
                #frame::lemma_quiet_command::<#l>(#the_left, #the_routed);
                if #the_left.step(#the_routed) is Ok {
                    let #the_after = #the_left.step(#the_routed)->Ok_0.0;
                    #(#held)*
                }
            }
        })
    }

    /// The first row of the tie the chain of `command` reaches, issued at once along the way.
    fn first_row_reached(&self, command: &Ident) -> Option<&Row<'_>> {
        let mut seen: Vec<String> = Vec::new();
        let mut next = vec![command.clone()];
        while !next.is_empty() {
            let at = next.remove(0);
            if seen.contains(&at.to_string()) {
                continue;
            }
            seen.push(at.to_string());
            if let Some(row) = self.rows.iter().find(|r| *r.command == at) {
                return Some(row);
            }
            for group in &self.left.context.policies {
                for (by, _, _, thens) in &group.rows {
                    if *by != at {
                        continue;
                    }
                    for then in thens {
                        if let Then::Now(issued, ..) | Then::Attempt(issued, ..) = then.inner() {
                            next.push(issued.clone());
                        }
                    }
                }
            }
        }
        None
    }

    /// The links of a linear chain of the left from `command` to the command whose event crosses:
    /// each event of each command before it issues one command of the left at once, the same
    /// for every event and first in its row, and nothing else at once; the last issues nothing at
    /// once in the left and one entry for each row of the tie. Empty where `command` crosses
    /// itself; `None` where the chain is no such line.
    fn chain_of(&self, command: &Ident) -> Option<Vec<HomeLink<'_>>> {
        self.line_of(command, false)
    }

    /// `chain_of` for a chain that stays in the left (`home`): it ends at a command whose events
    /// issue nothing at once, and reaches no row of the tie.
    fn line_of(&self, command: &Ident, home: bool) -> Option<Vec<HomeLink<'_>>> {
        let left = &self.left.context;
        let mut links: Vec<HomeLink<'_>> = Vec::new();
        let mut at = command;
        loop {
            if self.rows.iter().any(|r| r.command == at) {
                if home || Self::leads_on(left, at) || self.issues_several(at) {
                    return None;
                }
                return Some(links);
            }
            if home && !Self::leads_on(left, at) {
                return Some(links);
            }
            if links.len() >= MOST_LINKS {
                return None;
            }
            let mut rows = Vec::new();
            let mut next: Option<&Ident> = None;
            for group in &left.policies {
                for (issuing, event, fields, thens) in &group.rows {
                    if issuing != at {
                        continue;
                    }
                    // An event that issues nothing at once ends the chain there.
                    let at_once = thens.iter().any(|then| match then {
                        Then::Now(..) | Then::Attempt(..) | Then::Each(_) => true,
                        Then::Outside(..) | Then::Later(..) => false,
                    });
                    if !at_once {
                        continue;
                    }
                    let Some(Then::Now(issued, key, value)) = thens.first() else {
                        return None;
                    };
                    let more_at_once = thens[1..].iter().any(|then| match then {
                        Then::Now(..) | Then::Attempt(..) | Then::Each(_) => true,
                        Then::Outside(..) | Then::Later(..) => false,
                    });
                    if more_at_once || next.is_some_and(|n| n != issued) {
                        return None;
                    }
                    next = Some(issued);
                    rows.push(HomeRow {
                        group,
                        command: issuing,
                        event,
                        fields,
                        key: key.as_ref(),
                        value,
                    });
                }
            }
            let next = next?;
            let decl = left
                .commands
                .iter()
                .find(|c| c.name == *next && c.kind == Kind::Internal)?;
            if *next == *command || links.iter().any(|link| link.next.name == *next) {
                return None;
            }
            links.push(HomeLink { next: decl, rows });
            at = &decl.name;
        }
    }

    /// The pattern of the event of a row of the left's own `policies`, binding the key and the
    /// fields its command reads.
    fn home_pattern(&self, row: &HomeRow<'_>) -> TokenStream {
        let key = row.key;
        let value = row.value;
        let issued = vec![(0usize, row.command, key, value)];
        let tied = Row {
            group: row.group,
            command: row.command,
            event: row.event,
            fields: row.fields,
            issued,
        };
        self.row_pattern(&tied, true)
    }

    /// The block's proof of a crossing: the command's own event issues one entry into a context
    /// after the left and nothing at once in the left, or its chain in the left is a line of
    /// commands, each issued at once by the one before, to one whose event does (`chain_of`).
    #[allow(clippy::too_many_arguments)]
    fn crosses_directly(
        &self,
        routed: &CommandDecl,
        chain: &[HomeLink<'_>],
        lemma: &Ident,
        generics: &TokenStream,
        locators: &[Ident],
        others: &[TokenStream],
        across_of: &[(Ident, bool)],
    ) -> syn::Result<TokenStream> {
        let left = self.left;
        let l = left.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let t = Ident::new("T", Span::mixed_site());
        let tie_name = crate::fields::joined(self.tie.left.span(), &[&self.tie.left, &"Tie"]);
        let tie_ty = quote! { #tie_name<#(#locators),*> };
        let both_ty = quote! { #both_frame::Both<#l, #t, #tie_ty> };
        let command_name = &routed.name;
        let at = command_name.span();
        let (the_both, the_id, the_command, the_routed, the_after, the_before, the_entered) = (
            crate::fields::own_at("both", at),
            crate::fields::own_at("id", at),
            crate::fields::own_at("command", at),
            crate::fields::own_at("routed", at),
            crate::fields::own_at("after", at),
            crate::fields::own_at("before", at),
            crate::fields::own_at("entered", at),
        );
        let parameters = Self::parameters(left, routed, &the_id, &the_command);
        let sent = command_pattern(
            left,
            routed,
            Some(&quote! { #the_id }),
            Some(&quote! { #the_command }),
        );
        let (external, internal, group) = (
            left.fixed("External"),
            left.fixed("Internal"),
            left.fixed("group_context"),
        );
        // Each level of the chain: the left and the pair it starts from, the command, and what
        // its step is read as. Level 0 is the command sent.
        let level_names = |n: usize| {
            (
                crate::fields::own_at(&format!("left{n}"), at),
                crate::fields::own_at(&format!("both{n}"), at),
                crate::fields::own_at(&format!("routed{n}"), at),
                crate::fields::own_at(&format!("next{n}"), at),
            )
        };
        let left_name = &left.context.name;
        let last_decl = chain.last().map_or(routed, |link| link.next);
        let last_name = &last_decl.name;
        let not_kept = |invariant: &Invariant| {
            format!(
                "the invariant across `{}` is not kept by `{command_name}` of `{left_name}` with \
                 what it issues into the contexts after it: the block proves a crossing with what \
                 Verus finds alone. Where it can break the invariant, issue the entry that keeps \
                 it, or admit it where it does; where it cannot, the block's crossing proof does \
                 not go through: write a lemma by hand and name it in `proofs`, `{command_name} \
                 proved by lemma_..;` (`trustbelt docs blocks tie proofs`)",
                invariant.name
            )
        };
        let part = |k: usize| {
            let (locator, o) = (&locators[k], &others[k]);
            quote! { <#locator as #both_frame::Finds<#o, #t>>::part(#the_both.right) }
        };
        let n = chain.len();
        let (left_n, both_n, routed_n, _) = level_names(n);
        let mut arms = Vec::new();
        for row in self.rows.iter().filter(|r| *r.command == *last_name) {
            let pattern = self.row_pattern(row, true);
            let (k, routed_entry, key, value) = row.issued[0];
            let other = &self.to[k];
            let (locator, o) = (&locators[k], &others[k]);
            let (entry, _) = self.entry_value(k, routed_entry, key, value);
            let entry_decl = other
                .command(routed_entry)
                .expect("an entry is a command of its context");
            let entry_key = quote! { #key };
            let entry_value = twin(&other.command_value(value), Mode::Formula);
            let entry_step = Self::of_step(
                other,
                entry_decl,
                &quote! { #the_before },
                &twin(&entry_key, Mode::Formula),
                &entry_value,
            );
            let admitted = crate::told::assert(
                routed_entry.span(),
                &format!(
                    "the entry `{routed_entry}` is not shown admitted where `{}::{}` issues it: \
                     wherever `{left_name}` and the contexts after it are sound and the command's \
                     fact true, the condition `{}` writes after `where` for `{routed_entry}` must \
                     hold of it before it is issued. State in an invariant across what makes it \
                     hold, or give the command the fact that says so",
                    row.command, row.event, other.context.name
                ),
                &quote! { <#o as #both_frame::Open>::admits(&#the_before, #entry) },
            );
            let own = self.invariants_held(
                &quote! { #the_after },
                &|_| quote! { #the_entered },
                &not_kept,
                Some(k),
            );
            let mut elsewhere = Vec::new();
            for (j, (across_fn, any)) in across_of.iter().enumerate() {
                if j == k || !any {
                    continue;
                }
                let keeps = Ident::new(
                    &format!(
                        "lemma_{}_keeps_{}_across",
                        snake(&self.to[j].context.name),
                        snake(left_name)
                    ),
                    self.tie.left.span(),
                );
                let (lj, oj) = (&locators[j], &others[j]);
                let held = self.invariants_held(&quote! { #the_after }, &part, &not_kept, Some(j));
                elsewhere.push(quote! {
                    #keeps(#the_after);
                    #(#held)*
                    <#lj as #both_frame::Finds<#oj, #t>>::kept_by_entry(#the_both.right, <#locator as #both_frame::Finds<#o, #t>>::internal(#entry), #across_fn(#the_after));
                });
            }
            arms.push((pattern, quote! {
                    let #the_before = <#locator as #both_frame::Finds<#o, #t>>::part(#the_both.right);
                    <#locator as #both_frame::Finds<#o, #t>>::part_sound(#the_both.right);
                    <#locator as #both_frame::Finds<#o, #t>>::entry_lifts(#the_both.right, #entry);
                    <#locator as #both_frame::Finds<#o, #t>>::enters(#the_both.right, #entry);
                    #admitted
                    <#o as #both_frame::Open>::entered(#the_before, #entry);
                    #both_frame::lemma_issued_one::<#t>(#the_both.right, <#locator as #both_frame::Finds<#o, #t>>::internal(#entry));
                    #entry_step
                    #frame::lemma_quiet_command::<#o>(#the_before, #frame::Routed::Internal(#entry));
                    let #the_entered = #frame::carried::<#o>(#the_before, #frame::Routed::Internal(#entry))->Ok_0.context;
                    <#locator as #both_frame::Finds<#o, #t>>::part_of_with(#the_both.right, #the_entered);
                    reveal_with_fuel(#frame::linked, 2);
                    #(#own)*
                    #(#elsewhere)*
            }));
        }
        let quiet = self.invariants_held(&quote! { #the_after }, &part, &not_kept, None);
        let crossed = if_lets(
            &quote! { #left_n.step(#routed_n)->Ok_0.1->Some_0 },
            &arms,
            &quote! {
                reveal_with_fuel(#frame::linked, 1);
                #(#quiet)*
            },
        );
        // A command of the chain whose step issues nothing: the chain ends there, in the left
        // and in the pair alike, and the left as it stands keeps the invariants across.
        let ended = |level: usize| -> TokenStream {
            let (left_i, both_i, routed_i, _) = level_names(level);
            let held = if level == 0 {
                Vec::new()
            } else {
                self.invariants_held(&quote! { #left_i }, &part, &not_kept, None)
            };
            quote! {
                <#l as #frame::Chained>::step_is_what_happened(#left_i, #routed_i);
                #frame::lemma_quiet_command::<#l>(#left_i, #routed_i);
                #frame::lemma_quiet_command::<#both_ty>(#both_i, #both_frame::routed_left::<#l, #t>(#routed_i));
                #(#held)*
            }
        };
        // How the step of the command at a level is read: its table changed as its decision
        // says, and the step as the step of that command.
        let read_step = |level: usize,
                         decl: &CommandDecl,
                         key: &TokenStream,
                         value: &TokenStream| {
            let (left_i, both_i, routed_i, _) = level_names(level);
            let of_step = Self::of_step(left, decl, &quote! { #left_i }, key, value);
            let step = Ident::new(&format!("step_{}", snake(&decl.name)), decl.name.span());
            let arguments = match decl.key {
                Some(_) => quote! { #key, #value },
                None => quote! { #value },
            };
            let pair_routed = match decl.kind {
                Kind::External => quote! {
                    #frame::Routed::<#both_frame::ExternalOfBoth<#l, #t>, #both_frame::InternalOfBoth<#l, #t>>::External(#both_frame::Either::Left(#sent))
                },
                Kind::Internal => {
                    let (_, _, _, next) = level_names(level);
                    quote! {
                        #frame::Routed::<#both_frame::ExternalOfBoth<#l, #t>, #both_frame::InternalOfBoth<#l, #t>>::Internal(#both_frame::Either::Left(#next))
                    }
                }
            };
            quote! {
                #of_step
                assert(#left_i.step(#routed_i) == #left_i.#step(#arguments));
                assert(#both_frame::routed_left::<#l, #t>(#routed_i) == #pair_routed);
                assert(#frame::BoundedContext::step(#both_i, #both_frame::routed_left::<#l, #t>(#routed_i)) == #both_frame::step_left(#both_i, #routed_i));
            }
        };
        // The last level: the crossing.
        let (last_key, last_value) = if n == 0 {
            (quote! { #the_id }, quote! { #the_command })
        } else {
            let link = &chain[n - 1];
            let row = &link.rows[0];
            let _ = row;
            (
                crate::fields::own_at(&format!("key{n}"), at).to_token_stream(),
                crate::fields::own_at(&format!("sent{n}"), at).to_token_stream(),
            )
        };
        let ended_n = ended(n);
        let read_n = read_step(n, last_decl, &last_key, &last_value);
        let mut body = quote! {
            #read_n
            #frame::lemma_quiet_command::<#l>(#left_n, #routed_n);
            if #left_n.step(#routed_n) matches Ok((_, None)) {
                #ended_n
            } else if #left_n.step(#routed_n) is Ok {
                #both_frame::lemma_left_crosses_all::<#l, #t, #tie_ty>(#both_n, #routed_n);
                let #the_after = #left_n.step(#routed_n)->Ok_0.0;
                #crossed
            }
        };
        // Each level before it, from the one before the last to the command sent: its step, and
        // the one command its event issues at once, whose chain is the rest.
        for level in (0..n).rev() {
            let (left_i, both_i, routed_i, _) = level_names(level);
            let (left_next, both_next, routed_next, next) = level_names(level + 1);
            let link = &chain[level];
            let decl = if level == 0 {
                routed
            } else {
                chain[level - 1].next
            };
            let (key_i, value_i) = if level == 0 {
                (quote! { #the_id }, quote! { #the_command })
            } else {
                (
                    crate::fields::own_at(&format!("key{level}"), at).to_token_stream(),
                    crate::fields::own_at(&format!("sent{level}"), at).to_token_stream(),
                )
            };
            let key_next = crate::fields::own_at(&format!("key{}", level + 1), at);
            let sent_next = crate::fields::own_at(&format!("sent{}", level + 1), at);
            let next_decl = link.next;
            let next_name = Ident::new(&next_decl.name.to_string(), next_decl.name.span());
            let mut rows = Vec::new();
            for row in &link.rows {
                let pattern = self.home_pattern(row);
                let value = twin(&left.command_value(row.value), Mode::Formula);
                let (bind_key, built) = match row.key {
                    Some(key) => {
                        let key = twin(&quote! { #key }, Mode::Formula);
                        (
                            quote! { let #key_next = #key; },
                            quote! { #internal::#next_name(#key_next, #sent_next) },
                        )
                    }
                    None => (quote! {}, quote! { #internal::#next_name(#sent_next) }),
                };
                rows.push((
                    pattern,
                    quote! {
                        #bind_key
                        let #sent_next = #value;
                        let #next = #built;
                        #frame::lemma_one_command_follows::<#l>(#left_i, #routed_i, #next);
                        #both_frame::lemma_left_command_follows::<#l, #t, #tie_ty>(#both_i, #routed_i, #next);
                        let #routed_next = #frame::Routed::<#external, #internal>::Internal(#next);
                        #body
                    },
                ));
            }
            // An event of this command that issues nothing at once: the chain ends there, quiet in
            // the left and in the pair, and the left it leaves keeps the invariants across.
            let quiet_here = self.invariants_held(&quote! { #left_next }, &part, &not_kept, None);
            let walked = if_lets(
                &quote! { #left_i.step(#routed_i)->Ok_0.1->Some_0 },
                &rows,
                &quote! {
                    #frame::lemma_quiet_command::<#l>(#left_i, #routed_i);
                    #frame::lemma_quiet_command::<#both_ty>(#both_i, #both_frame::routed_left::<#l, #t>(#routed_i));
                    #(#quiet_here)*
                },
            );
            let read_i = read_step(level, decl, &key_i, &value_i);
            let ended_i = ended(level);
            body = quote! {
                #read_i
                if #left_i.step(#routed_i) matches Ok((_, None)) {
                    #ended_i
                } else if #left_i.step(#routed_i) is Ok {
                    let #left_next = #left_i.step(#routed_i)->Ok_0.0;
                    let #both_next = #both_frame::put_left(#both_i, #left_next);
                    #walked
                }
            };
        }
        let (left_0, both_0, routed_0, _) = level_names(0);
        // The step of each context an entry of this command goes into, read as its own arm.
        let mut entered: Vec<usize> = self
            .rows
            .iter()
            .filter(|r| *r.command == *last_name)
            .map(|r| r.issued[0].0)
            .collect();
        entered.sort_unstable();
        entered.dedup();
        let hidden_others: Vec<TokenStream> = entered
            .iter()
            .map(|k| {
                let o = &others[*k];
                quote! { hide(<#o as #frame::BoundedContext>::step); }
            })
            .collect();
        let used_others: Vec<TokenStream> = entered
            .iter()
            .map(|k| {
                let group = self.to[*k].fixed("group_context");
                quote! { broadcast use #group; }
            })
            .collect();
        let doc = if chain.is_empty() {
            format!(
                " `{command_name}` in the pair: its step in `{left_name}`, then what its event \
                 issues into the contexts after it, in one unit of work, each entry admitted, and \
                 the invariants across kept."
            )
        } else {
            format!(
                " `{command_name}` in the pair: its chain in `{left_name}`, each command issued at \
                 once by the one before, to `{last_name}`, whose event issues into the contexts \
                 after it, in one unit of work, each entry admitted, and the invariants across \
                 kept."
            )
        };
        Ok(quote_spanned! {at=>
            #[doc = #doc]
            pub proof fn #lemma<#generics>(#the_both: #both_ty, #parameters)
                requires
                    #frame::BoundedContext::sound(&#the_both),
                    #frame::BoundedContext::truthful(&#the_both, &#both_frame::Either::Left(#sent)),
                ensures
                    #both_frame::faithful(#the_both, #sent),
            {
                hide(<#l as #frame::BoundedContext>::step);
                #(#hidden_others)*
                broadcast use #group;
                #(#used_others)*
                let #the_routed = #frame::Routed::<#external, #internal>::External(#sent);
                let #left_0 = #the_both.left;
                let #both_0 = #the_both;
                let #routed_0 = #the_routed;
                #body
            }
        })
    }

    /// The block's proof that what a context after the left does alone, each of its commands and
    /// entries, keeps the invariants across with the left as it stands.
    fn other_keeps(&self, at: usize, lemma: &Ident, across_fn: &Ident) -> syn::Result<TokenStream> {
        let other = &self.to[at];
        let left = self.left;
        let l = left.ty();
        let o = other.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let other_name = &other.context.name;
        let left_name = &left.context.name;
        let (the_left, the_context, the_command) = (
            crate::fields::own("left"),
            crate::fields::own("context"),
            crate::fields::own("command"),
        );
        let implies = crate::formula::implies();
        let kept = quote! { #across_fn(#the_left) };
        let entries: Vec<Ident> = other
            .opens()
            .map(|o| o.entries.iter().map(|e| e.name.clone()).collect())
            .unwrap_or_default();
        let mut lemmas = Vec::new();
        let mut entry_arms = Vec::new();
        let mut command_arms = Vec::new();
        let mut other_steps: Option<(Ident, TokenStream)> = None;
        for routed in &other.context.commands {
            let is_entry = entries.contains(&routed.name);
            if routed.kind == Kind::Internal && !is_entry {
                let any = command_pattern(other, routed, None, None);
                entry_arms.push(quote! { #any => {} });
                continue;
            }
            let (k, c) = (crate::fields::own("key"), crate::fields::own("sent"));
            let held = command_pattern(other, routed, Some(&quote! { #k }), Some(&quote! { #c }));
            let arguments = match routed.key {
                Some(_) => quote! { #k, #c },
                None => quote! { #c },
            };
            let call = match self.proof_of(Some(other_name), &routed.name) {
                Some(lemma) => {
                    quote_spanned! {lemma.span()=> #lemma(#the_left, #the_context, #arguments); }
                }
                None if Self::leads_on(&other.context, &routed.name) => {
                    let steps = &other_steps
                        .get_or_insert_with(|| self.other_steps_keep(at, across_fn))
                        .0;
                    let sent =
                        command_pattern(other, routed, Some(&quote! { #k }), Some(&quote! { #c }));
                    let wrapped = match routed.kind {
                        Kind::External => quote! { #frame::Routed::External(#sent) },
                        Kind::Internal => quote! { #frame::Routed::Internal(#sent) },
                    };
                    quote! {
                        #steps(#the_left);
                        #both_frame::lemma_chain_keeps::<#o>(#kept, #the_context, #wrapped);
                    }
                }
                None => {
                    let lemma = Ident::new(
                        &format!(
                            "lemma_{}_{}_keeps_{}_across",
                            snake(other_name),
                            snake(&routed.name),
                            snake(left_name)
                        ),
                        routed.name.span(),
                    );
                    lemmas.push(self.other_command_keeps(at, routed, &lemma, across_fn, is_entry)?);
                    quote_spanned! {lemma.span()=> #lemma(#the_left, #the_context, #arguments); }
                }
            };
            if routed.kind == Kind::Internal {
                entry_arms.push(quote! { #held => { #call } });
            } else {
                command_arms.push(quote! { #held => { #call } });
            }
        }
        if let Some((_, steps)) = other_steps {
            lemmas.push(steps);
        }
        let entry_body = if other
            .context
            .commands
            .iter()
            .any(|c| c.kind == Kind::Internal)
        {
            quote! { match #the_command { #(#entry_arms)* } }
        } else {
            quote! {}
        };
        let doc = format!(
            " What `{other_name}` does alone keeps the invariants across with `{left_name}` as it \
             stands: every command of its own, and every entry, taken where admitted."
        );
        Ok(quote! {
            #(#lemmas)*

            #[doc = #doc]
            pub proof fn #lemma(#the_left: #l)
                ensures
                    #both_frame::kept_by_moves::<#o>(#kept),
            {
                assert forall|#the_context: #o, #the_command: <#o as #frame::BoundedContext>::Internal|
                    #![trigger <#o as #both_frame::Open>::admits(&#the_context, #the_command), #kept(#the_context)]
                    #frame::BoundedContext::sound(&#the_context) && #kept(#the_context)
                        && <#o as #both_frame::Open>::entry(#the_command)
                        && <#o as #both_frame::Open>::admits(&#the_context, #the_command)
                    implies (#frame::carried(#the_context, #frame::Routed::Internal(#the_command)) matches Ok(done)
                        #implies #kept(done.context)) by {
                    #entry_body
                }
                assert forall|#the_context: #o, #the_command: <#o as #frame::BoundedContext>::External|
                    #![trigger #the_context.truthful(&#the_command), #kept(#the_context)]
                    #frame::BoundedContext::sound(&#the_context) && #kept(#the_context)
                        && #frame::BoundedContext::truthful(&#the_context, &#the_command)
                    implies (#frame::carried(#the_context, #frame::Routed::External(#the_command)) matches Ok(done)
                        #implies #kept(done.context)) by {
                    match #the_command { #(#command_arms)* }
                }
            }
        })
    }

    /// The block's proof that one command or entry of a context after the left, which is its one
    /// step, keeps the invariants across with the left as it stands.
    fn other_command_keeps(
        &self,
        at: usize,
        routed: &CommandDecl,
        lemma: &Ident,
        across_fn: &Ident,
        is_entry: bool,
    ) -> syn::Result<TokenStream> {
        let other = &self.to[at];
        let left = self.left;
        let l = left.ty();
        let o = other.ty();
        let frame = quote! { ::trustbelt_domain::context };
        let both_frame = quote! { ::trustbelt_domain::both };
        let command_name = &routed.name;
        let span = command_name.span();
        let (the_left, the_right, the_id, the_command, the_routed, the_after) = (
            crate::fields::own("left"),
            crate::fields::own("right"),
            crate::fields::own("id"),
            crate::fields::own("command"),
            crate::fields::own("routed"),
            crate::fields::own("after"),
        );
        let parameters = Self::parameters(other, routed, &the_id, &the_command);
        let sent = command_pattern(
            other,
            routed,
            Some(&quote! { #the_id }),
            Some(&quote! { #the_command }),
        );
        let (external, internal, group) = (
            other.fixed("External"),
            other.fixed("Internal"),
            other.fixed("group_context"),
        );
        let of_step = Self::of_step(
            other,
            routed,
            &quote! { #the_right },
            &quote! { #the_id },
            &quote! { #the_command },
        );
        let (wrapped, taken) = if is_entry {
            (
                quote! { #frame::Routed::<#external, #internal>::Internal(#sent) },
                quote! { <#o as #both_frame::Open>::admits(&#the_right, #sent) },
            )
        } else {
            (
                quote! { #frame::Routed::<#external, #internal>::External(#sent) },
                quote! { #frame::BoundedContext::truthful(&#the_right, &#sent) },
            )
        };
        let (other_name, left_name) = (&other.context.name, &left.context.name);
        let tie_to = self.tie.to[at].span();
        let held: Vec<TokenStream> = self
            .tie
            .invariants
            .iter()
            .zip(&self.reads)
            .filter(|(_, read)| **read == at)
            .map(|(invariant, _)| {
                let function = &invariant.name;
                crate::told::assert(
                    function.span(),
                    &format!(
                        "the invariant across `{function}` is not kept by `{other_name}::{command_name}`, \
                         {} of `{other_name}`, with `{left_name}` as it stands: the block proves \
                         its one step with what Verus finds alone. Where it can break the \
                         invariant, state the rule in the context that owns the table it changes; \
                         where it cannot, write a lemma by hand and name it in `proofs`, \
                         `{other_name}::{command_name} proved by lemma_..;`",
                        if is_entry { "an entry" } else { "a command" }
                    ),
                    &quote_spanned! {function.span()=> #function(#the_left, #the_after) },
                )
            })
            .collect();
        let implies = crate::formula::implies();
        let _ = tie_to;
        Ok(quote_spanned! {span=>
            /// The block's proof that this command of a context after the left keeps the
            /// invariants across.
            pub proof fn #lemma(#the_left: #l, #the_right: #o, #parameters)
                requires
                    #frame::BoundedContext::sound(&#the_right),
                    #across_fn(#the_left)(#the_right),
                    #taken,
                ensures
                    #frame::carried(#the_right, #wrapped) matches Ok(done)
                        #implies #across_fn(#the_left)(done.context),
            {
                hide(<#o as #frame::BoundedContext>::step);
                broadcast use #group;
                let #the_routed = #wrapped;
                #of_step
                #frame::lemma_quiet_command::<#o>(#the_right, #the_routed);
                if #the_right.step(#the_routed) is Ok {
                    let #the_after = #the_right.step(#the_routed)->Ok_0.0;
                    #(#held)*
                }
            }
        })
    }
}

/// `if let` for each pattern in turn, each with its body, and `otherwise` where none matches: what
/// a row of the tie issues, of the one event it follows, with no arm that catches every other.
fn if_lets(
    scrutinee: &TokenStream,
    arms: &[(TokenStream, TokenStream)],
    otherwise: &TokenStream,
) -> TokenStream {
    if arms.is_empty() {
        return otherwise.clone();
    }
    let tests = arms
        .iter()
        .map(|(pattern, body)| quote! { if let #pattern = #scrutinee { #body } });
    quote! { #(#tests)else* else { #otherwise } }
}

/// Where a text first names `name`, out of a field or a method.
fn first_use(tokens: &TokenStream, name: &Ident) -> Option<Span> {
    let trees: Vec<TokenTree> = tokens.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(found) if found == name => {
                let after_dot =
                    at > 0 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == '.');
                if !after_dot {
                    return Some(found.span());
                }
            }
            TokenTree::Group(group) => {
                if let Some(span) = first_use(&group.stream(), name) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

/// `body` with each aggregate of `given` that starts a path, `Inbox::Open`, written by the name
/// its context gives it out under: `given` holds each by its name, a name two contexts both give
/// out left as written.
fn given_out(body: &TokenStream, given: &[(String, TokenStream)]) -> TokenStream {
    let trees: Vec<TokenTree> = body.clone().into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Group(group) => {
                let mut inner =
                    proc_macro2::Group::new(group.delimiter(), given_out(&group.stream(), given));
                inner.set_span(group.span());
                out.push(TokenTree::Group(inner));
            }
            TokenTree::Ident(word) => {
                let starts_a_path = matches!(
                    (trees.get(at + 1), trees.get(at + 2)),
                    (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b)))
                        if a.as_char() == ':' && b.as_char() == ':'
                );
                let after_a_path =
                    at >= 1 && matches!(&trees[at - 1], TokenTree::Punct(p) if p.as_char() == ':');
                let name = word.to_string();
                let mut found = given.iter().filter(|(given, _)| *given == name);
                match (found.next(), found.next()) {
                    (Some((_, path)), None) if starts_a_path && !after_a_path => {
                        out.extend(path.clone().into_iter().map(|mut t| {
                            t.set_span(t.span().located_at(word.span()));
                            t
                        }));
                    }
                    _ => out.push(tree.clone()),
                }
            }
            other => out.push(other.clone()),
        }
    }
    out.into_iter().collect()
}
