//! What a bounded context opens to the contexts tied to it, `open`, the last field of the block
//! that declares a context of a domain of several, each in its own crate:
//!
//! ```text
//! open {
//!     tables: members,
//!     questions {
//!         /// Whether a member joined, rewarded or not.
//!         spec_has_joined(members, member: MemberId);
//!     }
//!     entries {
//!         /// Rewards a member who joined.
//!         Reward(id) where match members.get(id) {
//!             Some(Joined) | Some(Rewarded) => true,
//!             Some(NotJoined) | None => false,
//!         };
//!     }
//!     stage: after a_member_joins,
//!     stands: match members.get(MemberId(1)) {
//!         Some(Joined) | Some(Rewarded) => true,
//!         Some(NotJoined) | None => false,
//!     },
//! }
//! ```
//!
//! `tables` are the tables a tie may read, in a fact or an invariant across; `questions` the
//! questions written by hand a fact of a tie may ask of the context's store (a helper formula
//! `spec_<name>` over the tables named and the values typed, and its code `<name>`), each a method
//! of the context's port; `entries` the internal commands a tie issues into the context at once,
//! each with where it is taken (`where`, a condition in the language of a fact over the tables,
//! the key and `command`) and, where the block does not prove it, the lemma written by hand that
//! does (`proved by`); `stage` the scenario after which what the examples of the contexts tied to
//! this one suppose holds, and `stands` what that is, a condition over the tables that every
//! entry keeps. Each is written, as `none`, or `stands: nothing`. A context joined that opens
//! nothing writes `open: nothing,`; a context without `open` is written as it was, and cannot be
//! joined.
//!
//! The block writes from it the frame's `both::Open` for the context, with the proof of each
//! entry (that, taken where admitted, it is carried out whole, leaves the context sound and keeps
//! what stands), `work::Joinable` and `work::Completes` for its working set, a method of the port
//! for each question, and a `#[macro_export]` macro of the context's name that carries the block's
//! text, so that a tie and a `joins` in another crate read it: the `use` that brings the context's
//! type brings it too.

use proc_macro2::{Delimiter, Span, TokenStream};
use quote::{quote, quote_spanned};
use syn::parse::ParseStream;
use syn::{Attribute, Expr, Ident, Token, Type};

use crate::bounded_context::{BoundedContext, CommandDecl, Kind, Table};
use crate::fields::{Block, Ends, Field, Place, docs, end_of_entry, is_word, word};
use crate::formula::Mode;

/// What `open` holds: nothing, or what the context opens.
#[derive(Clone)]
pub(crate) enum Opened {
    /// `open: nothing,`.
    Nothing,
    Opens(Box<Opens>),
}

/// What a context opens to the contexts tied to it.
#[derive(Clone)]
pub(crate) struct Opens {
    pub(crate) tables: Vec<Ident>,
    pub(crate) questions: Vec<Asked>,
    pub(crate) entries: Vec<Entry>,
    /// The word `stage`, and the scenario after `after`, or none.
    pub(crate) stage: (Ident, Option<Ident>),
    /// The word `stands`, and the condition, or none for `nothing`.
    pub(crate) stands: (Ident, Option<Expr>),
}

/// A question written by hand a tie may ask of the context's store: `spec_has_joined(members,
/// member: MemberId)`, the helper formula, the tables it reads, and each value with its type.
#[derive(Clone)]
pub(crate) struct Asked {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) tables: Vec<Ident>,
    pub(crate) values: Vec<(Ident, Type)>,
}

impl Asked {
    /// The name of its code and of the port's method: `has_joined`.
    pub(crate) fn code(&self) -> Ident {
        let written = self.name.to_string();
        Ident::new(
            written.strip_prefix("spec_").unwrap_or(&written),
            self.name.span(),
        )
    }
}

/// An entry: an internal command another context issues into this one at once, with where it is
/// taken, and the lemma written by hand that proves it where the block does not.
#[derive(Clone)]
pub(crate) struct Entry {
    pub(crate) docs: Vec<Attribute>,
    pub(crate) name: Ident,
    pub(crate) key: Option<Ident>,
    pub(crate) admits: Expr,
    pub(crate) proved: Option<Ident>,
}

const TABLES: Field = Field {
    key: "tables",
    decides: "the tables of the context a tie may read, in a fact or an invariant across, joined by `,`; or `none`",
    example: "tables: members,",
};
const QUESTIONS: Field = Field {
    key: "questions",
    decides: "each question written by hand a fact of a tie may ask of the context's store: the helper formula `spec_<name>`, the tables it reads and each value with its type, beside its code `<name>` written in `verus!`; or `none`",
    example: "questions {\n        /// Whether a member joined, rewarded or not.\n        spec_has_joined(members, member: MemberId);\n    }",
};
const ENTRIES: Field = Field {
    key: "entries",
    decides: "each internal command another context issues into this one at once, with a doc comment, its key by name, `where` and the condition that admits it, and `proved by` the lemma written by hand where the block does not prove it; or `none`",
    example: "entries {\n        /// Rewards a member who joined.\n        Reward(id) where match members.get(id) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        };\n    }",
};
const STAGE: Field = Field {
    key: "stage",
    decides: "the scenario after which what the examples of the contexts tied to this one suppose holds, `after <scenario>`; or `none` where they suppose nothing",
    example: "stage: after a_member_joins,",
};
const STANDS: Field = Field {
    key: "stands",
    decides: "what the examples of the contexts tied to this one suppose of it, a condition over its tables that holds after `stage` and that every entry keeps; or `nothing`",
    example: "stands: match members.get(MemberId(1)) { Some(Joined) | Some(Rewarded) => true, Some(NotJoined) | None => false },",
};

/// The fields of `open`, in their order.
const OPEN_FIELDS: &[Field] = &[TABLES, QUESTIONS, ENTRIES, STAGE, STANDS];

/// `open` as an author writes it, for the messages.
pub(crate) const OPEN_EXAMPLE: &str = "open {\n        tables: members,\n        questions: none,\n        entries {\n            /// Rewards a member who joined.\n            Reward(id) where match members.get(id) {\n                Some(Joined) | Some(Rewarded) => true,\n                Some(NotJoined) | None => false,\n            };\n        }\n        stage: after a_member_joins,\n        stands: match members.get(MemberId(1)) {\n            Some(Joined) | Some(Rewarded) => true,\n            Some(NotJoined) | None => false,\n        },\n    }";

/// `open`, where the block writes it after `invariants`: none where it is not written.
pub(crate) fn read(input: ParseStream<'_>, context: &Ident) -> syn::Result<Option<Opened>> {
    if !is_word(input, "open") {
        return Ok(None);
    }
    let begin = input.cursor();
    let _open: Ident = input.parse()?;
    let place = Place::new("bounded_context", "in `open`", OPEN_EXAMPLE);
    if input.peek(Token![:]) {
        let _colon: Token![:] = input.parse()?;
        let _nothing = place.word(
            input,
            "nothing",
            "`nothing` after `open:`, or `open` followed by what the context opens in braces",
        )?;
        end_of_entry(input, begin, Ends::Comma)?;
        return Ok(Some(Opened::Nothing));
    }
    place.group(
        input,
        Delimiter::Brace,
        "`: nothing,` after `open`, or what the context opens in braces",
    )?;
    let inside;
    syn::braced!(inside in input);
    let block = Block {
        macro_name: "bounded_context",
        name: context.to_string(),
        fields: OPEN_FIELDS,
    };
    let tables = tables_of(&block, &inside)?;
    let questions = listed(&block, &inside, "questions", question_of)?;
    let entries = listed(&block, &inside, "entries", entry_of)?;
    let stage = stage_of(&block, &inside)?;
    let stands = stands_of(&block, &inside)?;
    block.end(&inside)?;
    Ok(Some(Opened::Opens(Box::new(Opens {
        tables,
        questions,
        entries,
        stage,
        stands,
    }))))
}

/// `tables:` and the tables named, or `none`.
fn tables_of(block: &Block, input: ParseStream<'_>) -> syn::Result<Vec<Ident>> {
    let begin = input.cursor();
    block.key_colon(input, "tables")?;
    let place = block.place("tables");
    if is_word(input, "none") {
        let _none: Ident = input.parse()?;
        end_of_entry(input, begin, Ends::Comma)?;
        return Ok(Vec::new());
    }
    let mut tables = Vec::new();
    loop {
        tables.push(place.name(input, "a table of the context, or `none`")?);
        let _comma: Token![,] = place.token(input, "`,` after the table")?;
        if !input.peek(Ident) || OPEN_FIELDS.iter().any(|f| is_word(input, f.key)) {
            break;
        }
    }
    Ok(tables)
}

/// A field of rows in braces, each read by `row` and ended by `;`, or `<key>: none,`.
fn listed<T>(
    block: &Block,
    input: ParseStream<'_>,
    key: &str,
    row: fn(ParseStream<'_>, &Place) -> syn::Result<T>,
) -> syn::Result<Vec<T>> {
    let begin = input.cursor();
    block.key(input, key)?;
    let place = block.place(key);
    if input.peek(Token![:]) {
        let _colon: Token![:] = input.parse()?;
        word(
            input,
            "none",
            &format!("`{key}:` is followed by `none`, or `{key}` by its rows in braces"),
        )?;
        end_of_entry(input, begin, Ends::Comma)?;
        return Ok(Vec::new());
    }
    place.group(
        input,
        Delimiter::Brace,
        &format!("the rows of `{key}` in braces, or `: none,`"),
    )?;
    let inside;
    syn::braced!(inside in input);
    let mut rows = Vec::new();
    while !inside.is_empty() {
        let begin = inside.cursor();
        rows.push(row(&inside, &place)?);
        end_of_entry(&inside, begin, Ends::Semicolon)?;
    }
    Ok(rows)
}

/// A row of `questions`: `spec_has_joined(members, member: MemberId)`.
fn question_of(input: ParseStream<'_>, place: &Place) -> syn::Result<Asked> {
    let docs = docs(input)?;
    let name = place.name(input, "the helper formula of the question, `spec_<name>`")?;
    if !name.to_string().starts_with("spec_") {
        return Err(syn::Error::new(
            name.span(),
            format!(
                "a question is named by its helper formula, whose name begins with `spec_`, \
                 beside its code of the same name without it: write `spec_{name}`, with `spec fn \
                 spec_{name}(..) -> bool` and `fn {name}(..) -> (out: bool) ensures out == \
                 spec_{name}(..)` written by hand in `verus!`"
            ),
        ));
    }
    place.group(
        input,
        Delimiter::Parenthesis,
        "the tables the question reads and each value it takes with its type, in parentheses",
    )?;
    let arguments;
    syn::parenthesized!(arguments in input);
    let mut tables = Vec::new();
    let mut values = Vec::new();
    while !arguments.is_empty() {
        let argument = place.name(
            &arguments,
            "a table the question reads, or a value it takes with its type, `member: MemberId`",
        )?;
        if arguments.peek(Token![:]) {
            let _colon: Token![:] = arguments.parse()?;
            values.push((argument, place.ty(&arguments)?));
        } else if !values.is_empty() {
            return Err(syn::Error::new(
                argument.span(),
                "a question takes the tables it reads first, then each value with its type, as \
                 in `spec_has_joined(members, member: MemberId)`",
            ));
        } else {
            tables.push(argument);
        }
        if arguments.is_empty() {
            break;
        }
        let _comma: Token![,] = place.token(&arguments, "`,` between the arguments")?;
    }
    Ok(Asked {
        docs,
        name,
        tables,
        values,
    })
}

/// A row of `entries`: `Reward(id) where <condition>`, then `, proved by <lemma>` where the lemma
/// is written by hand.
fn entry_of(input: ParseStream<'_>, place: &Place) -> syn::Result<Entry> {
    let docs = docs(input)?;
    let name = place.name(input, "the internal command the entry is")?;
    let key = if input.peek(syn::token::Paren) {
        let key;
        syn::parenthesized!(key in input);
        let bound = place.name(
            &key,
            &format!("the name `{name}` binds its key to, as in `{name}(id)`"),
        )?;
        place.ended(&key, "nothing after the name of the key")?;
        Some(bound)
    } else {
        None
    };
    let _where: Token![where] = place.token(
        input,
        &format!(
            "`where` and the condition under which another context may issue `{name}`, in the \
             language of a fact"
        ),
    )?;
    let admits = place
        .at(
            format!("in the condition of the entry `{name}`"),
            ENTRIES.example,
        )
        .expr(input)?;
    let proved = if input.peek(Token![,]) {
        let _comma: Token![,] = input.parse()?;
        place.word(input, "proved", "`proved by` and the lemma written by hand")?;
        place.word(input, "by", "`proved by` and the lemma written by hand")?;
        Some(place.name(input, "the lemma after `proved by`")?)
    } else {
        None
    };
    Ok(Entry {
        docs,
        name,
        key,
        admits,
        proved,
    })
}

/// `stage: after <scenario>,` or `stage: none,`.
fn stage_of(block: &Block, input: ParseStream<'_>) -> syn::Result<(Ident, Option<Ident>)> {
    let begin = input.cursor();
    let at = block.key_colon(input, "stage")?;
    let place = block.place("stage");
    if is_word(input, "none") {
        let _none: Ident = input.parse()?;
        end_of_entry(input, begin, Ends::Comma)?;
        return Ok((at, None));
    }
    place.word(
        input,
        "after",
        "`after` and a scenario of the context, or `none`",
    )?;
    let scenario = place.name(input, "the scenario after `after`")?;
    end_of_entry(input, begin, Ends::Comma)?;
    Ok((at, Some(scenario)))
}

/// `stands: <condition>,` or `stands: nothing,`.
fn stands_of(block: &Block, input: ParseStream<'_>) -> syn::Result<(Ident, Option<Expr>)> {
    let begin = input.cursor();
    let at = block.key_colon(input, "stands")?;
    if is_word(input, "nothing") && input.peek2(Token![,]) {
        let _nothing: Ident = input.parse()?;
        end_of_entry(input, begin, Ends::Comma)?;
        return Ok((at, None));
    }
    let condition = block.place("stands").expr(input)?;
    end_of_entry(input, begin, Ends::Comma)?;
    Ok((at, Some(condition)))
}

/// What the block writes beside the context for `open`.
pub(crate) struct Written {
    /// The lemmas of the context's own `impl`: the proof of each entry.
    pub(crate) lemmas: Vec<TokenStream>,
    /// `Open` for the context, `Joinable` and `Completes` for its working set.
    pub(crate) impls: TokenStream,
    /// The body of `Working::apply`, which goes through `Joinable`.
    pub(crate) apply: TokenStream,
    /// The questions the port answers, as methods.
    pub(crate) questions: Vec<crate::fact::Question>,
}

/// What the block knows of the context that `open` needs.
pub(crate) struct Inputs<'a> {
    pub(crate) context: &'a BoundedContext,
    pub(crate) opened: &'a Opened,
    pub(crate) weights: &'a std::collections::BTreeMap<String, u64>,
    pub(crate) readable: &'a [crate::fact::Readable<'a>],
    pub(crate) working: &'a Ident,
    pub(crate) port: &'a Ident,
}

/// The commands of `table_of`'s table that `apply` dispatches by table, and how one reads the
/// table where the command changes or creates an aggregate.
fn table<'a>(context: &'a BoundedContext, routed: &CommandDecl) -> &'a Table {
    context
        .tables
        .iter()
        .find(|t| t.name == routed.table)
        .expect("every command's table is a table of the context")
}

/// Refuses what `open` names that the context does not hold.
fn opens_what_it_holds(context: &BoundedContext, opens: &Opens) -> syn::Result<()> {
    let name = &context.name;
    let tables: Vec<String> = context
        .tables
        .iter()
        .map(|t| format!("`{}`", t.name))
        .collect();
    for table in &opens.tables {
        if !context.tables.iter().any(|t| t.name == *table) {
            return Err(syn::Error::new(
                table.span(),
                format!(
                    "`{table}` is not a table of `{name}`: `open` names the tables of the context \
                     a tie may read, among {}",
                    tables.join(", ")
                ),
            ));
        }
    }
    crate::fields::once(opens.tables.iter(), "`tables` of `open`")?;
    crate::fields::once(opens.entries.iter().map(|e| &e.name), "`entries` of `open`")?;
    crate::fields::once(
        opens.questions.iter().map(|q| &q.name),
        "`questions` of `open`",
    )?;
    for asked in &opens.questions {
        crate::fields::documented(
            &asked.docs,
            &asked.name,
            "bounded_context",
            "the question",
            "/// Whether a member joined, rewarded or not.\n    spec_has_joined(members, member: MemberId);",
        )?;
        for table in &asked.tables {
            if !context.tables.iter().any(|t| t.name == *table) {
                return Err(syn::Error::new(
                    table.span(),
                    format!(
                        "`{table}` is not a table of `{name}`: a question reads tables of the \
                         context, among {}, then takes each value with its type",
                        tables.join(", ")
                    ),
                ));
            }
        }
        if asked.tables.is_empty() {
            return Err(syn::Error::new(
                asked.name.span(),
                format!(
                    "`{}` reads no table: a question asks the store of `{name}` something of its \
                     tables, named first, as in `spec_has_joined(members, member: MemberId)`",
                    asked.name
                ),
            ));
        }
    }
    let internals: Vec<String> = context
        .commands
        .iter()
        .filter(|c| c.kind == Kind::Internal)
        .map(|c| format!("`{}`", c.name))
        .collect();
    for entry in &opens.entries {
        crate::fields::documented(
            &entry.docs,
            &entry.name,
            "bounded_context",
            "the entry",
            "/// Rewards a member who joined.\n    Reward(id) where match members.get(id) { .. };",
        )?;
        let Some(routed) = context
            .commands
            .iter()
            .find(|c| c.name == entry.name && c.kind == Kind::Internal)
        else {
            let declared = if internals.is_empty() {
                "it declares none".to_string()
            } else {
                internals.join(", ")
            };
            return Err(syn::Error::new(
                entry.name.span(),
                format!(
                    "`{}` is not an internal command of `{name}`: an entry is an internal command \
                     another context issues into this one at once ({declared}); declare it in \
                     `commands`, `internal {}(id) on <table>;`",
                    entry.name, entry.name
                ),
            ));
        };
        match (&routed.key, &entry.key) {
            (Some(_), Some(_)) | (None, None) => {}
            (Some(_), None) => {
                return Err(syn::Error::new(
                    entry.name.span(),
                    format!(
                        "name the key of the aggregate `{0}` changes, as its row in `commands` \
                         does: `{0}(id) where ..`",
                        entry.name
                    ),
                ));
            }
            (None, Some(key)) => {
                return Err(syn::Error::new(
                    key.span(),
                    format!(
                        "`{0}` changes an aggregate alone, named by no key: write `{0} where ..`",
                        entry.name
                    ),
                ));
            }
        }
        if entry.proved.is_none() {
            let at_once = crate::bounded_context::issued_at_once(context, &entry.name, true);
            if !at_once.is_empty() {
                let suggested = format!(
                    "lemma_{}_is_entered",
                    crate::bounded_context::snake(&entry.name)
                );
                return Err(syn::Error::new(
                    entry.name.span(),
                    format!(
                        "the entry `{}` names no lemma that proves it, and the block proves only \
                         an entry whose events issue nothing at once: in `policies`, {} at once. \
                         An entry whose chain leads on is proved by a lemma written by hand that \
                         walks it, with the `ensures` of the frame's `Open::entered`: name it in \
                         the entry's row, `, proved by {suggested}`",
                        entry.name,
                        at_once.join("; ")
                    ),
                ));
            }
        }
    }
    if let (_, Some(stands)) = &opens.stands
        && crate::fields::uses(
            &quote! { #stands },
            &Ident::new("command", Span::call_site()),
        )
    {
        return Err(syn::Error::new_spanned(
            stands,
            "what stands is a condition over the tables of the context alone, and reads no \
             command: write it as an invariant reads a state, `match members.get(MemberId(1)) { \
             Some(Joined) | Some(Rewarded) => true, Some(NotJoined) | None => false }`",
        ));
    }
    Ok(())
}

/// What the block writes for `open`.
pub(crate) fn written(inputs: &Inputs<'_>) -> syn::Result<Written> {
    let Inputs {
        context,
        opened,
        weights,
        readable,
        working,
        port,
    } = inputs;
    let name = &context.name;
    let frame = quote! { ::trustbelt_domain::context };
    let as_context = quote! { <#name as #frame::BoundedContext> };
    let implies = crate::formula::implies();
    let the_command = crate::fields::own("command");
    let internals: Vec<&CommandDecl> = context
        .commands
        .iter()
        .filter(|c| c.kind == Kind::Internal)
        .collect();
    let externals: Vec<&CommandDecl> = context
        .commands
        .iter()
        .filter(|c| c.kind == Kind::External)
        .collect();
    let empty = Opens {
        tables: Vec::new(),
        questions: Vec::new(),
        entries: Vec::new(),
        stage: (Ident::new("stage", Span::call_site()), None),
        stands: (Ident::new("stands", Span::call_site()), None),
    };
    let opens: &Opens = match opened {
        Opened::Nothing => &empty,
        Opened::Opens(opens) => opens,
    };
    opens_what_it_holds(context, opens)?;
    let entry_of = |routed: &CommandDecl| opens.entries.iter().find(|e| e.name == routed.name);

    // `entry`, `admits`, and `entered`, an arm for each internal command.
    let mut entry_arms = Vec::new();
    let mut admits_arms = Vec::new();
    let mut entered_arms = Vec::new();
    let mut lemmas = Vec::new();
    for routed in &internals {
        let command_name = &routed.name;
        let any = quote_spanned! {command_name.span()=> Internal::#command_name(..) };
        let Some(entry) = entry_of(routed) else {
            entry_arms.push(quote! { #any => false });
            admits_arms.push(quote! { #any => false });
            entered_arms.push(quote! { #any => {} });
            continue;
        };
        entry_arms.push(quote! { #any => true });
        let admits = &entry.admits;
        let mut seen = vec![Ident::new("command", command_name.span())];
        seen.extend(entry.key.clone());
        crate::fact::bindings(admits, readable, &seen)?;
        let formula = crate::fact::written(admits, readable, Mode::Formula)?;
        let all = quote! { #admits };
        let bound_command = if crate::fields::uses(&all, &Ident::new("command", Span::call_site()))
        {
            quote! { command }
        } else {
            quote! { _ }
        };
        let (held, parameters, arguments) = match (&entry.key, &routed.key_type) {
            (Some(key), Some(key_type)) => {
                let bound_key = if crate::fields::uses(&all, key) {
                    quote! { #key }
                } else {
                    quote! { _ }
                };
                let the_id = crate::fields::own_at("id", command_name.span());
                let at_command = crate::fields::own_at("command", command_name.span());
                (
                    quote! { (#bound_key, #bound_command) },
                    quote! { #the_id: #key_type, #at_command: #command_name },
                    quote! { #the_id, #at_command },
                )
            }
            _ => {
                let at_command = crate::fields::own_at("command", command_name.span());
                (
                    quote! { (#bound_command) },
                    quote! { #at_command: #command_name },
                    quote! { #at_command },
                )
            }
        };
        admits_arms.push(quote_spanned! {command_name.span()=>
            Internal::#command_name #held => #formula
        });
        let sent = quote_spanned! {command_name.span()=> Internal::#command_name(#arguments) };
        let call = match &entry.proved {
            Some(lemma) => {
                let ensured = crate::told::assert(
                    lemma.span(),
                    &format!(
                        "`{lemma}`, which the entry `{command_name}` names after `proved by`, does \
                         not say what the frame's `Open::entered` needs of it: that, in a sound \
                         context where the entry is admitted, it is carried out whole, leaves the \
                         context sound and keeps what stands. Its `ensures` is `carried({ctx}, \
                         Routed::Internal(Internal::{command_name}(..))) matches Ok(done) && \
                         done.context.sound() && ({ctx}.stands() ==> done.context.stands())`, \
                         over its parameters, the context and each of the command's",
                        ctx = crate::bounded_context::snake(name),
                    ),
                    &quote_spanned! {lemma.span()=>
                        #frame::carried(self, #frame::Routed::Internal(#sent)) matches Ok(done)
                            && #as_context::sound(&done.context)
                            && (<#name as ::trustbelt_domain::both::Open>::stands(&self)
                                #implies <#name as ::trustbelt_domain::both::Open>::stands(&done.context))
                    },
                );
                quote_spanned! {lemma.span()=> #lemma(self, #arguments); #ensured }
            }
            None => {
                let lemma = Ident::new(
                    &format!(
                        "lemma_{}_is_entered",
                        crate::bounded_context::snake(command_name)
                    ),
                    command_name.span(),
                );
                lemmas.push(entered_in_one_step(
                    context,
                    routed,
                    entry,
                    opens,
                    &lemma,
                    &parameters,
                    &sent,
                )?);
                quote_spanned! {command_name.span()=> self.#lemma(#arguments); }
            }
        };
        entered_arms.push(quote_spanned! {command_name.span()=>
            Internal::#command_name(#arguments) => { #call }
        });
    }
    let (entry_body, admits_body, entered_body) = if internals.is_empty() {
        (quote! { false }, quote! { false }, quote! {})
    } else {
        (
            quote! { match #the_command { #(#entry_arms,)* } },
            quote! { match #the_command { #(#admits_arms,)* } },
            quote! { match #the_command { #(#entered_arms)* } },
        )
    };
    // A weight above that of every entry.
    let deepest = opens
        .entries
        .iter()
        .map(|entry| weights[&entry.name.to_string()] + 1)
        .max()
        .unwrap_or(0);
    let deepest = proc_macro2::Literal::u64_unsuffixed(deepest);
    let stands = match &opens.stands.1 {
        Some(stands) => crate::fact::written(stands, readable, Mode::Formula)?,
        None => quote! { true },
    };
    let stands_at = opens.stands.0.span();
    let (stage, staged) = match &opens.stage.1 {
        Some(scenario) => {
            let history = crate::names::of_scenario(scenario, crate::names::HISTORY);
            let command = crate::names::of_scenario(scenario, crate::names::COMMAND_FN);
            let reached = crate::names::of_scenario(scenario, crate::names::IS_REACHED);
            let then = crate::names::of_scenario(scenario, crate::names::THEN_FN);
            let read = crate::names::of_scenario(scenario, crate::names::THEN_IS_READ);
            let stands_after = crate::told::assert(
                stands_at,
                &format!(
                    "what `stands` says of `{name}` does not hold where `{scenario}` ends, the \
                     stage the examples of the contexts tied to it start from: write in `stands` \
                     what that scenario's `then` holds, or name in `stage` the scenario after \
                     which it holds"
                ),
                &quote! { <#name as ::trustbelt_domain::both::Open>::stands(&#then()) },
            );
            (
                quote_spanned! {scenario.span()=> #history().push(#command()) },
                quote_spanned! {scenario.span()=>
                    #reached();
                    #scenario();
                    #read();
                    #frame::lemma_reached_one_more::<#name>(#history(), #command());
                    #stands_after
                },
            )
        }
        None => {
            let stands_first = crate::told::assert(
                stands_at,
                &format!(
                    "what `stands` says of `{name}` does not hold of the context before anything \
                     happened, and `stage: none` builds nothing: name the scenario after which it \
                     holds, `stage: after <scenario>`"
                ),
                &quote! { <#name as ::trustbelt_domain::both::Open>::stands(&#as_context::initial()) },
            );
            (
                quote! { ::vstd::prelude::Seq::empty() },
                quote! {
                    assert(#frame::reached::<#name>(::vstd::prelude::Seq::<External>::empty()) == Some(#as_context::initial()));
                    #stands_first
                },
            )
        }
    };
    let impl_open = quote! {
        impl ::trustbelt_domain::both::Open for #name {
            open spec fn entry(#the_command: Internal) -> bool {
                #entry_body
            }

            open spec fn admits(&self, #the_command: Internal) -> bool {
                #admits_body
            }

            open spec fn deepest() -> ::vstd::prelude::nat {
                #deepest
            }

            open spec fn stands(&self) -> bool {
                #stands
            }

            open spec fn stage() -> ::vstd::prelude::Seq<External> {
                #stage
            }

            proof fn entries_weigh_less(#the_command: Internal) {
            }

            proof fn staged() {
                #staged
            }

            proof fn entered(self, #the_command: Internal) {
                #entered_body
            }
        }
    };

    // `Joinable`: an external command through the function of its table, as `apply` takes it, and
    // an internal command through the function of its own.
    let the_routed = crate::fields::own("routed");
    let mut by_table: Vec<(&Ident, Vec<&Ident>)> = Vec::new();
    for routed in &externals {
        match by_table.iter_mut().find(|(t, _)| **t == routed.table) {
            Some((_, commands)) => commands.push(&routed.name),
            None => by_table.push((&routed.table, vec![&routed.name])),
        }
    }
    let sent_arms = by_table.iter().map(|(table, commands)| {
        let function = Ident::new(&format!("apply_in_{table}"), table.span());
        let patterns = commands.iter().map(|c| quote! { External::#c(..) });
        quote! {
            #(#patterns)|* => self.#function(&#frame::Routed::External(*#the_routed))
        }
    });
    let issued_body = if internals.is_empty() {
        quote! { Err(Rejection::ChainRejected) }
    } else {
        let arms = internals.iter().map(|routed| {
            let command_name = &routed.name;
            let function = Ident::new(
                &format!("apply_{}", crate::bounded_context::snake(command_name)),
                command_name.span(),
            );
            let (the_id, at_command) = (crate::fields::own("id"), crate::fields::own("command"));
            match table(context, routed).key {
                Some(_) => quote! {
                    Internal::#command_name(#the_id, #at_command) => self.#function(#the_id, #at_command)
                },
                None => quote! {
                    Internal::#command_name(#at_command) => self.#function(#at_command)
                },
            }
        });
        quote! { match *#the_routed { #(#arms,)* } }
    };
    let joinable = quote! {
        impl<R: #port> ::trustbelt_domain::work::Joinable for #working<R> {
            fn apply_sent(&mut self, #the_routed: &External) -> (applied: Result<Option<DomainEvent>, Rejection>) {
                match *#the_routed { #(#sent_arms,)* }
            }

            fn apply_issued(&mut self, #the_routed: &Internal) -> (applied: Result<Option<DomainEvent>, Rejection>) {
                #issued_body
            }
        }
    };
    let apply = quote! {
        match #the_routed {
            #frame::Routed::External(#the_command) => <Self as ::trustbelt_domain::work::Joinable>::apply_sent(self, #the_command),
            #frame::Routed::Internal(#the_command) => <Self as ::trustbelt_domain::work::Joinable>::apply_issued(self, #the_command),
        }
    };

    // `Completes`: each command sent alike another of its kind with the same key where they hold
    // the same in every field but those a fact says, and its own facts read.
    let (first, second) = (crate::fields::own("first"), crate::fields::own("second"));
    let (key_one, key_two, one, two) = (
        crate::fields::own("key_one"),
        crate::fields::own("key_two"),
        crate::fields::own("one"),
        crate::fields::own("two"),
    );
    let alike_arms = externals.iter().map(|routed| {
        let command_name = &routed.name;
        let said = routed.facts.is_some() || routed.tied.is_some();
        let same = if said {
            quote! { ::trustbelt_domain::decider::FieldsFromFacts::sent_alike(#one, #two) }
        } else {
            quote! { #one == #two }
        };
        let (first_field, second_field) = (
            Ident::new(&format!("{command_name}_0"), command_name.span()),
            Ident::new(&format!("{command_name}_1"), command_name.span()),
        );
        let same_second = if said {
            match routed.key {
                Some(_) => quote! { ::trustbelt_domain::decider::FieldsFromFacts::sent_alike(#one, #second->#second_field) },
                None => quote! { ::trustbelt_domain::decider::FieldsFromFacts::sent_alike(#one, #second->#first_field) },
            }
        } else {
            match routed.key {
                Some(_) => quote! { #one == #second->#second_field },
                None => quote! { #one == #second->#first_field },
            }
        };
        let _ = (&same, &key_two, &two);
        match routed.key {
            Some(_) => quote! {
                External::#command_name(#key_one, #one) =>
                    (#second is #command_name) && #key_one == #second->#first_field && #same_second
            },
            None => quote! {
                External::#command_name(#one) => (#second is #command_name) && #same_second
            },
        }
    });
    let complete_arms = externals.iter().map(|routed| {
        let command_name = &routed.name;
        let read = match &routed.facts {
            Some(_) => {
                let key = match routed.key {
                    Some(_) => quote! { &#key_one },
                    None => quote! { &() },
                };
                quote! {
                    <Self as ::trustbelt_domain::work::ReadsFacts<#command_name>>::read_facts(self, #key, #one)
                }
            }
            None => quote! { #one },
        };
        match routed.key {
            Some(_) => quote! { External::#command_name(#key_one, #one) => External::#command_name(#key_one, #read) },
            None => quote! { External::#command_name(#one) => External::#command_name(#read) },
        }
    });
    let completes = quote! {
        impl<R: #port> ::trustbelt_domain::work::Completes for #working<R> {
            open spec fn sent_alike(#first: External, #second: External) -> bool {
                match #first { #(#alike_arms,)* }
            }

            fn complete(&mut self, #the_routed: External) -> (read: External) {
                match #the_routed { #(#complete_arms,)* }
            }
        }
    };

    // Each question, a method of the port, which the port that holds the context in memory answers
    // with its code.
    let shown = quote! { ::vstd::prelude::old(self).shows() };
    let found = crate::fact::answer();
    let questions = opens
        .questions
        .iter()
        .map(|asked| {
            let formula = &asked.name;
            let code = asked.code();
            let values = asked
                .values
                .iter()
                .map(|(value, ty)| quote! { #value: #ty });
            let parameters = quote! { #(#values),* };
            let names: Vec<&Ident> = asked.values.iter().map(|(value, _)| value).collect();
            let arguments = quote! { #(#names),* };
            let formula_tables = asked.tables.iter().map(|t| quote! { #shown.#t });
            let held_tables = asked.tables.iter().map(|table| {
                let alone = context
                    .tables
                    .iter()
                    .any(|t| t.name == *table && t.key.is_none());
                if alone {
                    quote! { self.#table }
                } else {
                    quote! { &self.#table }
                }
            });
            let doc = format!(
                " The question `{formula}` a tie asks of what the store shows: what the formula \
                 written by hand says, which the port that holds the context in memory answers \
                 with its code `{code}`."
            );
            crate::fact::Question::opened(
                code.clone(),
                doc,
                parameters,
                arguments.clone(),
                quote! { #found == #formula(#(#formula_tables,)* #arguments) },
                quote! { #code(#(#held_tables,)* #arguments) },
            )
        })
        .collect();
    // What a tie asks of the context's working set: each table it opens by key, and each
    // question it opens, each answered through the port as the store showed it.
    let frame_pair = quote! { ::trustbelt_domain::pair::Asks };
    let the_working = crate::fields::own("working");
    let named = crate::port::names(&context.tables);
    let mut asked = Vec::new();
    for (table, names) in context.tables.iter().zip(named.iter()) {
        let Some(key) = &table.key else {
            continue;
        };
        if !opens.tables.contains(&table.name) {
            continue;
        }
        let question = read_question(&table.name);
        let (table_name, aggregate, read) = (&table.name, &table.aggregate, &names.read);
        let doc = format!(
            " The question a tie asks of `{table_name}`: the `{aggregate}` under a key, as the \
             store showed it when the unit of work was opened."
        );
        asked.push(quote! {
            #[doc = #doc]
            pub struct #question {
                pub key: #key,
            }

            impl<R: #port> #frame_pair<#working<R>> for #question {
                type Answer = Option<#aggregate>;

                open spec fn answer(self, shown: #name) -> Option<#aggregate> {
                    #frame::held_in(shown.#table_name, self.key)
                }

                fn ask(self, #the_working: &mut #working<R>) -> (answer: Option<#aggregate>) {
                    #the_working.port.#read(self.key)
                }
            }
        });
    }
    for question_of in &opens.questions {
        let code = question_of.code();
        let question = asked_question(&code);
        let formula = &question_of.name;
        let fields = question_of
            .values
            .iter()
            .map(|(v, ty)| quote! { pub #v: #ty });
        let values: Vec<&Ident> = question_of.values.iter().map(|(v, _)| v).collect();
        let tables = question_of
            .tables
            .iter()
            .map(|table| quote! { shown.#table });
        let doc = format!(" The question `{formula}` a tie asks of `{name}`, which it opens.");
        asked.push(quote! {
            #[doc = #doc]
            pub struct #question {
                #(#fields),*
            }

            impl<R: #port> #frame_pair<#working<R>> for #question {
                type Answer = bool;

                open spec fn answer(self, shown: #name) -> bool {
                    #formula(#(#tables,)* #(self.#values),*)
                }

                fn ask(self, #the_working: &mut #working<R>) -> (answer: bool) {
                    #the_working.port.#code(#(self.#values),*)
                }
            }
        });
    }
    let impls = quote! {
        #impl_open

        #joinable

        #completes

        #(#asked)*
    };
    Ok(Written {
        lemmas,
        impls,
        apply,
        questions,
    })
}

/// The block's proof of one entry: the frame's lemma of its step on its table, then that the step
/// is not rejected where the entry is admitted, that each invariant of the context holds of the
/// context it leaves, and that what stands still does, each asserted at the entry's name. Its
/// events issue nothing at once, so the entry is its one step.
fn entered_in_one_step(
    context: &BoundedContext,
    routed: &CommandDecl,
    entry: &Entry,
    opens: &Opens,
    lemma: &Ident,
    parameters: &TokenStream,
    sent: &TokenStream,
) -> syn::Result<TokenStream> {
    let name = &context.name;
    let command_name = &routed.name;
    let at = command_name.span();
    let implies = crate::formula::implies();
    let frame = quote! { ::trustbelt_domain::context };
    let as_context = quote! { <#name as #frame::BoundedContext> };
    let the_table = table(context, routed);
    let table_name = &the_table.name;
    let (the_id, at_command, the_routed, the_after) = (
        crate::fields::own_at("id", at),
        crate::fields::own_at("command", at),
        crate::fields::own_at("routed", at),
        crate::fields::own_at("after", at),
    );
    let of_step = match &the_table.key {
        Some(key) => {
            if routed.creates {
                quote_spanned! {at=> #frame::lemma_created_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #at_command); }
            } else {
                quote_spanned! {at=> #frame::lemma_handled_in::<#key, #command_name, DomainEvent>(self.#table_name, #the_id, #at_command); }
            }
        }
        None => {
            quote_spanned! {at=> #frame::lemma_handled_alone::<#command_name, DomainEvent>(self.#table_name, #at_command); }
        }
    };
    let taken = crate::told::assert(
        entry.name.span(),
        &format!(
            "the entry `{command_name}` is rejected in a context where its condition after `where` \
             admits it: a tie issues it at once, so where it is admitted its step is carried out. \
             Admit it only where its decision takes it, in the states its arrows leave from, or \
             name a lemma written by hand that proves it, `, proved by lemma_..`"
        ),
        &quote_spanned! {at=> #as_context::step(self, #the_routed) is Ok },
    );
    let kept = context.invariants.iter().map(|invariant| {
        let function = &invariant.name;
        crate::told::assert(
            entry.name.span(),
            &format!(
                "the invariant `{function}` is not kept by the entry `{command_name}` without a \
                 proof: the block proves the entry's one step with what Verus finds alone, and \
                 Verus does not find that the context the step leaves keeps `{function}`. Where \
                 the step can break it, admit the entry only where it does not; where it cannot, \
                 write a lemma by hand that gives the argument, and name it in the entry's row, \
                 `, proved by lemma_..`"
            ),
            &quote_spanned! {at=> #function(#the_after) },
        )
    });
    let stands = crate::told::assert(
        opens.stands.0.span(),
        &format!(
            "the entry `{command_name}` does not keep what `stands` says of `{name}`: the examples \
             of the contexts tied to it suppose it wherever the entry was taken before. Say in \
             `stands` only what every entry keeps, or admit the entry only where it keeps it"
        ),
        &quote_spanned! {at=>
            <#name as ::trustbelt_domain::both::Open>::stands(&self)
                #implies <#name as ::trustbelt_domain::both::Open>::stands(&#the_after)
        },
    );
    let only = crate::bounded_context::only_arm(name);
    let doc = format!(
        " `Open::entered` for `{command_name}`: its events issue nothing at once, so the entry is \
         its one step, which is carried out where it is admitted, keeps each invariant and what \
         stands."
    );
    let _ = &entry.admits;
    Ok(quote_spanned! {at=>
        #[doc = #doc]
        proof fn #lemma(self, #parameters)
            requires
                #as_context::sound(&self),
                <#name as ::trustbelt_domain::both::Open>::admits(&self, #sent),
            ensures
                #frame::carried(self, #frame::Routed::Internal(#sent)) matches Ok(done)
                    && #as_context::sound(&done.context)
                    && (<#name as ::trustbelt_domain::both::Open>::stands(&self)
                        #implies <#name as ::trustbelt_domain::both::Open>::stands(&done.context)),
        {
            #only
            let #the_routed = #frame::Routed::<External, Internal>::Internal(#sent);
            #of_step
            #frame::lemma_quiet_command::<#name>(self, #the_routed);
            <#name as #frame::Chained>::step_keeps_steady(self, #the_routed);
            <#name as #frame::Sound>::sound_is_every_invariant_kept(self);
            #taken
            let #the_after = #as_context::step(self, #the_routed)->Ok_0.0;
            <#name as #frame::Sound>::sound_is_every_invariant_kept(#the_after);
            #(#kept)*
            #stands
        }
    })
}

/// The module a block stands in, from the crate's root, for the carrier: what the file the span
/// names is under the crate's `src`, `crate::loan::context` for `src/loan/context.rs`; none at the
/// root, and where the file is not known.
fn module_of(at: Span) -> Vec<Ident> {
    let Some(file) = at.local_file() else {
        return Vec::new();
    };
    let Some(root) = std::env::var_os("CARGO_MANIFEST_DIR") else {
        return Vec::new();
    };
    let source = std::path::Path::new(&root).join("src");
    // rustc names a file from the directory it runs in, the workspace's, or from the crate's.
    let file = if file.is_absolute() {
        file
    } else {
        match std::env::current_dir() {
            Ok(dir) if dir.join(&file).exists() => dir.join(file),
            _ => std::path::Path::new(&root).join(file),
        }
    };
    let Ok(within) = file.strip_prefix(&source) else {
        return Vec::new();
    };
    let mut parts: Vec<String> = within
        .iter()
        .map(|part| part.to_string_lossy().to_string())
        .collect();
    if let Some(last) = parts.pop() {
        let stem = last.trim_end_matches(".rs").to_string();
        if stem != "lib" && stem != "main" && stem != "mod" {
            parts.push(stem);
        }
    }
    parts
        .iter()
        .map(|part| Ident::new(part, Span::call_site()))
        .collect()
}

/// The module of the names a tie and a `joins` read of a context joined, beside the context:
/// `members_names` of `Members`.
pub(crate) fn names_of(context: &Ident) -> Ident {
    Ident::new(
        &format!("{}_names", crate::bounded_context::snake(context)),
        Span::call_site(),
    )
}

/// The names a tie and a `joins` in another crate read of a context joined, each under the name
/// it has here: every aggregate of its tables, every command, and the events of each. A context
/// in parts holds its aggregates and commands in modules a tie cannot name, each where its part
/// stands; the context names them all, so it gives each out, by a type of its own name.
pub(crate) fn names_module(context: &BoundedContext) -> TokenStream {
    let module = names_of(&context.name);
    let mut names: Vec<Ident> = Vec::new();
    for table in &context.tables {
        names.push(table.aggregate.clone());
        names.push(crate::names::event_of(&table.aggregate));
    }
    for routed in &context.commands {
        names.push(routed.name.clone());
        names.push(crate::names::event_of(&routed.name));
    }
    let names: Vec<Ident> = names
        .into_iter()
        .map(|name| Ident::new(&name.to_string(), Span::call_site()))
        .collect();
    let docs: Vec<String> = names
        .iter()
        .map(|name| format!("`{name}` of `{}`, as a tie reads it.", context.name))
        .collect();
    let doc = format!(
        "The aggregates, the commands and their events of `{}`, under their names: what a tie \
         and a `joins` in another crate read of it, wherever each is written.",
        context.name
    );
    quote! {
        #[doc = #doc]
        #[doc(hidden)]
        pub mod #module {
            #(
                #[doc = #docs]
                pub type #names = super::#names;
            )*
        }
    }
}

/// The text a carrier hands on, with `crate` written `self`: a path in `parts` names the module of
/// a part from the crate that declares the context, and the tie reads only its last segment, while
/// `crate` in the body of an exported macro would name the crate it is called from.
fn without_crate(text: TokenStream) -> TokenStream {
    swapped(text, "crate", "self")
}

/// The text a carrier handed on, read again as its author wrote it: `self` written back `crate`.
/// No block's text holds `self` of its own, which every block refuses.
pub(crate) fn with_crate(text: TokenStream) -> TokenStream {
    swapped(text, "self", "crate")
}

fn swapped(text: TokenStream, from: &str, to: &str) -> TokenStream {
    text.into_iter()
        .map(|tree| match tree {
            proc_macro2::TokenTree::Group(group) => {
                let mut inner =
                    proc_macro2::Group::new(group.delimiter(), swapped(group.stream(), from, to));
                inner.set_span(group.span());
                proc_macro2::TokenTree::Group(inner)
            }
            proc_macro2::TokenTree::Ident(word) if word == from => {
                proc_macro2::TokenTree::Ident(Ident::new(to, word.span()))
            }
            other => other,
        })
        .collect()
}

/// The macro that carries the text of a context's block to a tie and a `joins` in another crate:
/// of the context's name, exported from the crate's root, it adds the block's text, after the path
/// of the module it stands in from the crate's root, to the blocks gathered so far, and hands them
/// to the next it names, or to `bounded_context!` with none left. A `use` of the context's type
/// brings it, as it lives in the namespace of macros.
pub(crate) fn carrier(name: &Ident, text: &TokenStream) -> TokenStream {
    let module = module_of(name.span());
    let text = &without_crate(text.clone());
    let path = if module.is_empty() {
        quote! { $crate }
    } else {
        quote! { $crate #(:: #module)* }
    };
    let carrier = Ident::new(&name.to_string(), Span::call_site());
    quote! {
        #[doc(hidden)]
        #[macro_export]
        macro_rules! #carrier {
            (@shown [$next:path $(, $rest:path)*] $($gathered:tt)*) => {
                $next! { @shown [$($rest),*] $($gathered)* { #path { #text } } }
            };
            (@shown [] $($gathered:tt)*) => {
                ::trustbelt_macros::bounded_context! { @shown [] $($gathered)* { #path { #text } } }
            };
        }
    }
}

/// The `tied` of a row of `commands`, after `facts:`: `tied` alone, or after a condition, `and
/// tied`. The word, where it is written.
pub(crate) fn tied(input: ParseStream<'_>) -> syn::Result<Option<Ident>> {
    if is_word(input, "and") {
        let _and: Ident = input.parse()?;
        let tied = word(
            input,
            "tied",
            "`and tied` after a fact says that a tie states another fact of the command, of \
             another context: write `facts: <condition> and tied,`",
        )?;
        return Ok(Some(tied));
    }
    Ok(None)
}

/// Whether the fact of a row is `tied` alone, which a tie states.
pub(crate) fn tied_alone(input: ParseStream<'_>) -> bool {
    is_word(input, "tied") && (input.peek2(Token![,]) || input.peek2(Token![;]))
}

/// The question a tie asks of a table a context opens, by key: `MembersRead` of `members`.
pub(crate) fn read_question(table: &Ident) -> Ident {
    crate::fields::joined(
        table.span(),
        &[&crate::bounded_context::camel(table), &"Read"],
    )
}

/// The question a tie asks of a question a context opens: `HasJoinedAsked` of `has_joined`.
pub(crate) fn asked_question(code: &Ident) -> Ident {
    crate::fields::joined(
        code.span(),
        &[&crate::bounded_context::camel(code), &"Asked"],
    )
}

/// The entries a context opens, which a tie issues into it from another crate.
pub(crate) fn entries(opened: Option<&Opened>) -> Vec<Ident> {
    match opened {
        Some(Opened::Opens(opens)) => opens.entries.iter().map(|e| e.name.clone()).collect(),
        Some(Opened::Nothing) | None => Vec::new(),
    }
}
