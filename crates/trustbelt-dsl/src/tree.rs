//! A decision, as the author writes it in `decide`: a tree of `if` and `match` whose leaves are an
//! event, `nothing` or `reject` with an error, each event and error with the value of each field
//! it carries. It is written once and becomes both
//! `decided`, the formula, and `decide`, the code: the two cannot differ but by the names of the
//! operations of values, each proved equal to its formula.

use proc_macro2::TokenStream;
use quote::{quote, quote_spanned};
use syn::parse::ParseStream;
use syn::{Expr, Ident, Pat, Token};

use crate::fields::{Place, is_word};
use crate::formula::{Mode, twin};

pub enum Tree {
    If {
        condition: Expr,
        then: Box<Tree>,
        otherwise: Box<Tree>,
    },
    Match {
        on: Expr,
        arms: Vec<(Pat, Tree)>,
    },
    /// An event, with the value of each field it carries.
    Event(Ident, Vec<(Ident, Expr)>),
    Nothing(Ident),
    /// An error, with the value of each field it carries.
    Reject(Ident, Vec<(Ident, Expr)>),
}

const LEAVES: &str = "a decision ends in an event (`Paid`), in `nothing`, or in `reject` with \
                      an error (`reject NothingOrdered`, `reject MoreThanOwed { owed: \
                      loan.outstanding }`); it branches with `if .. else ..` and \
                      `match`";

impl Tree {
    /// Reads a decision at `place`, a row of `decide`: its conditions, the values it matches on
    /// and the patterns of a `match` are the author's Rust, said in `syn`'s words at that place.
    pub fn parse(input: ParseStream<'_>, place: &Place) -> syn::Result<Tree> {
        if input.peek(Token![if]) {
            let keyword: Token![if] = input.parse()?;
            let condition = place.rust(input, Expr::parse_without_eager_brace)?;
            let then = braced_tree(
                input,
                place,
                "the decision when the condition holds, in braces",
            )?;
            if !input.peek(Token![else]) {
                return Err(syn::Error::new(
                    keyword.span,
                    "this `if` has no `else`: nothing is decided by default, so write what \
                     happens otherwise, `else { nothing }` if nothing does",
                ));
            }
            let _else: Token![else] = input.parse()?;
            let otherwise = if input.peek(Token![if]) {
                Tree::parse(input, place)?
            } else {
                braced_tree(
                    input,
                    place,
                    "the decision otherwise in braces after `else`, or `else if`",
                )?
            };
            Ok(Tree::If {
                condition,
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            })
        } else if input.peek(Token![match]) {
            let _match: Token![match] = input.parse()?;
            let on = place.rust(input, Expr::parse_without_eager_brace)?;
            place.group(
                input,
                proc_macro2::Delimiter::Brace,
                "the arms of the `match` in braces",
            )?;
            let inside;
            syn::braced!(inside in input);
            let mut arms = Vec::new();
            while !inside.is_empty() {
                let pattern = place.rust(&inside, Pat::parse_multi)?;
                let _arrow: Token![=>] =
                    place.token(&inside, "`=>` after the pattern of an arm of the `match`")?;
                let tree = if inside.peek(syn::token::Brace) {
                    braced_tree(&inside, place, "the decision of the arm")?
                } else {
                    Tree::parse(&inside, place)?
                };
                arms.push((pattern, tree));
                if inside.peek(Token![,]) {
                    let _comma: Token![,] = inside.parse()?;
                }
            }
            Ok(Tree::Match { on, arms })
        } else if is_word(input, "nothing") {
            Ok(Tree::Nothing(input.parse()?))
        } else if is_word(input, "reject") {
            let _reject: Ident = input.parse()?;
            let error: Ident = input.parse().map_err(|e| {
                syn::Error::new(
                    e.span(),
                    "`reject` names the error: `reject NothingOrdered`, or with the value of each \
                     field it carries, `reject MoreThanOwed { owed: loan.outstanding }`",
                )
            })?;
            let fields = given_values(input, "error", place)?;
            Ok(Tree::Reject(error, fields))
        } else {
            let leaf: Ident = input
                .parse()
                .map_err(|e| syn::Error::new(e.span(), LEAVES))?;
            let fields = given_values(input, "event", place)?;
            Ok(Tree::Event(leaf, fields))
        }
    }

    /// Refuses a name a `match` of the tree binds that hides one already seen: `command`, the
    /// state, or what an enclosing `match` bound.
    pub fn bindings(&self, seen: &[Ident]) -> syn::Result<()> {
        match self {
            Tree::If {
                then, otherwise, ..
            } => {
                then.bindings(seen)?;
                otherwise.bindings(seen)
            }
            Tree::Match { arms, .. } => {
                for (pattern, tree) in arms {
                    let mut inner = seen.to_vec();
                    crate::fields::binds(&mut inner, pattern)?;
                    tree.bindings(&inner)?;
                }
                Ok(())
            }
            Tree::Event(_, _) | Tree::Nothing(_) | Tree::Reject(_, _) => Ok(()),
        }
    }

    /// Each pattern of the tree's `match`es, at any depth, in the order written.
    pub fn patterns(&self) -> Vec<&Pat> {
        match self {
            Tree::If {
                then, otherwise, ..
            } => {
                let mut out = then.patterns();
                out.extend(otherwise.patterns());
                out
            }
            Tree::Match { arms, .. } => arms
                .iter()
                .flat_map(|(pattern, tree)| std::iter::once(pattern).chain(tree.patterns()))
                .collect(),
            Tree::Event(_, _) | Tree::Nothing(_) | Tree::Reject(_, _) => Vec::new(),
        }
    }

    /// Each event the tree decides.
    pub fn events(&self) -> Vec<&Ident> {
        match self {
            Tree::If {
                then, otherwise, ..
            } => {
                let mut out = then.events();
                out.extend(otherwise.events());
                out
            }
            Tree::Match { arms, .. } => arms.iter().flat_map(|(_, tree)| tree.events()).collect(),
            Tree::Event(event, _) => vec![event],
            Tree::Nothing(_) | Tree::Reject(_, _) => Vec::new(),
        }
    }

    /// Every token the tree holds but its leaves.
    pub fn tokens(&self) -> TokenStream {
        match self {
            Tree::If {
                condition,
                then,
                otherwise,
            } => {
                let then = then.tokens();
                let otherwise = otherwise.tokens();
                quote! { #condition #then #otherwise }
            }
            Tree::Match { on, arms } => {
                let arms = arms.iter().map(|(pattern, tree)| {
                    let tree = tree.tokens();
                    quote! { #pattern #tree }
                });
                quote! { #on #(#arms)* }
            }
            Tree::Event(_, fields) | Tree::Reject(_, fields) => {
                let values = fields.iter().map(|(_, value)| value);
                quote! { #(#values)* }
            }
            Tree::Nothing(_) => quote! {},
        }
    }

    /// Checks that each leaf names an event or error there is, and that each is given exactly the
    /// fields it carries, each once.
    pub fn check(
        &self,
        events: &[(Ident, Vec<Ident>)],
        errors: &[(Ident, Vec<Ident>)],
        command: &Ident,
    ) -> syn::Result<()> {
        match self {
            Tree::If {
                then, otherwise, ..
            } => {
                then.check(events, errors, command)?;
                otherwise.check(events, errors, command)
            }
            Tree::Match { arms, .. } => {
                for (_, tree) in arms {
                    tree.check(events, errors, command)?;
                }
                Ok(())
            }
            Tree::Event(event, given) => {
                let Some((_, carried)) = events.iter().find(|(name, _)| name == event) else {
                    let names: Vec<Ident> = events.iter().map(|(name, _)| name.clone()).collect();
                    return Err(syn::Error::new(
                        event.span(),
                        format!(
                            "`{event}` is not an event of `{command}`; its events are {}. {LEAVES}",
                            listed(&names)
                        ),
                    ));
                };
                fields_given("event", "decision", event, carried, given, command)
            }
            Tree::Reject(error, given) => {
                let Some((_, carried)) = errors.iter().find(|(name, _)| name == error) else {
                    let names: Vec<Ident> = errors.iter().map(|(name, _)| name.clone()).collect();
                    return Err(syn::Error::new(
                        error.span(),
                        format!(
                            "`{error}` is not an error of `{command}`; {}",
                            if names.is_empty() {
                                "it has `errors: none`".to_string()
                            } else {
                                format!("its errors are {}", listed(&names))
                            }
                        ),
                    ));
                };
                fields_given("error", "rejection", error, carried, given, command)
            }
            Tree::Nothing(_) => Ok(()),
        }
    }

    /// The decision as a formula or as code.
    pub fn written(&self, mode: Mode, event: &Ident, error: &TokenStream) -> TokenStream {
        match self {
            Tree::If {
                condition,
                then,
                otherwise,
            } => {
                let condition = twin(&quote! { #condition }, mode);
                let then = then.written(mode, event, error);
                let otherwise = otherwise.written(mode, event, error);
                quote! { if #condition { #then } else { #otherwise } }
            }
            Tree::Match { on, arms } => {
                let on = twin(&quote! { #on }, mode);
                let arms = arms.iter().map(|(pattern, tree)| {
                    let tree = tree.written(mode, event, error);
                    quote! { #pattern => { #tree } }
                });
                quote! { match #on { #(#arms)* } }
            }
            Tree::Event(name, fields) if fields.is_empty() => {
                quote_spanned! {name.span()=> Ok(Some(#event::#name)) }
            }
            Tree::Event(name, fields) => {
                let fields = fields.iter().map(|(field, value)| {
                    let value = twin(&quote! { #value }, mode);
                    quote_spanned! {field.span()=> #field: #value }
                });
                quote_spanned! {name.span()=> Ok(Some(#event::#name { #(#fields),* })) }
            }
            Tree::Nothing(word) => quote_spanned! {word.span()=> Ok(None) },
            Tree::Reject(name, fields) if fields.is_empty() => {
                quote_spanned! {name.span()=> Err(#error::#name) }
            }
            Tree::Reject(name, fields) => {
                let fields = fields.iter().map(|(field, value)| {
                    let value = twin(&quote! { #value }, mode);
                    quote_spanned! {field.span()=> #field: #value }
                });
                quote_spanned! {name.span()=> Err(#error::#name { #(#fields),* }) }
            }
        }
    }
}

/// The value of each field an event or an error is given, `{ amount: command.amount }`, or none
/// when no brace follows its name.
pub fn given_values(
    input: ParseStream<'_>,
    what: &str,
    place: &Place,
) -> syn::Result<Vec<(Ident, Expr)>> {
    let mut fields = Vec::new();
    if input.peek(syn::token::Brace) {
        let inside;
        syn::braced!(inside in input);
        while !inside.is_empty() {
            let field = place.name(
                &inside,
                &format!("the name of a field the {what} carries, then `:` and its value"),
            )?;
            let alone = inside.is_empty() || inside.peek(Token![,]);
            let _colon: Token![:] = inside.parse().map_err(|e| {
                // A field written alone is Rust's shorthand for a name bound as the field is
                // named, which Clippy then refuses written out: say how to give it.
                let alone = if alone {
                    format!(
                        "; a value a pattern binds as `{field}` is bound under a name of its own, \
                         `{field}: found` in the pattern and `{field}: found` here, since Clippy \
                         refuses `{field}: {field}`"
                    )
                } else {
                    String::new()
                };
                syn::Error::new(
                    e.span(),
                    format!(
                        "write the value of each field the {what} carries: `{field}: <value>`{alone}"
                    ),
                )
            })?;
            let value = place.expr(&inside)?;
            fields.push((field, value));
            if inside.peek(Token![,]) {
                let _comma: Token![,] = inside.parse()?;
            }
        }
    }
    Ok(fields)
}

/// Refuses an event or an error given a field it does not carry, a field twice, or not every
/// field it carries: nothing is by default. `place` is where it is given: a decision, a
/// rejection, an example.
pub fn fields_given(
    what: &str,
    place: &str,
    name: &Ident,
    carried: &[Ident],
    given: &[(Ident, Expr)],
    command: &Ident,
) -> syn::Result<()> {
    let written = || {
        let fields: Vec<String> = carried.iter().map(|f| format!("{f}: <value>")).collect();
        format!("`{name} {{ {} }}`", fields.join(", "))
    };
    for (at, (field, _)) in given.iter().enumerate() {
        if !carried.contains(field) {
            return Err(syn::Error::new(
                field.span(),
                if carried.is_empty() {
                    format!(
                        "the {what} `{name}` of `{command}` carries no field `{field}`; it carries \
                         nothing: write `{name}`"
                    )
                } else {
                    format!(
                        "the {what} `{name}` of `{command}` carries no field `{field}`; it carries \
                         {}: write {}",
                        listed(carried),
                        written()
                    )
                },
            ));
        }
        if given[..at].iter().any(|(earlier, _)| earlier == field) {
            return Err(syn::Error::new(
                field.span(),
                format!("the field `{field}` of `{name}` is given twice"),
            ));
        }
    }
    for field in carried {
        if !given.iter().any(|(g, _)| g == field) {
            return Err(syn::Error::new(
                name.span(),
                format!(
                    "the {what} `{name}` carries `{field}`, which this {place} does not give: \
                     nothing is by default, so write {}",
                    written()
                ),
            ));
        }
    }
    Ok(())
}

fn braced_tree(input: ParseStream<'_>, place: &Place, wanted: &str) -> syn::Result<Tree> {
    place.group(input, proc_macro2::Delimiter::Brace, wanted)?;
    let inside;
    syn::braced!(inside in input);
    let tree = Tree::parse(&inside, place)?;
    if !inside.is_empty() {
        return Err(crate::fields::here(&inside, LEAVES));
    }
    Ok(tree)
}

pub fn listed(names: &[Ident]) -> String {
    let names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    names.join(", ")
}
