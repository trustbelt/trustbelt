//! The frame's blocks in a domain crate: which calls of a macro are the frame's blocks, and what
//! a domain crate may write by hand beside them.
//!
//! A domain crate is written in five blocks, `value_objects!`, `aggregate!`, `command!`,
//! `bounded_context!` and `scenario!`, the procedural macros of `trustbelt-macros`. A call is one
//! of them only when its path is really theirs: `trustbelt_macros::aggregate! { .. }`, or
//! `aggregate! { .. }` in a file that imports `aggregate` from `trustbelt_macros` by its name.
//! The rule `blocks` refuses every other spelling: a macro of the same name from elsewhere, a
//! rename with `as`, a `*` import, and any `macro_rules!` of the crate. It refuses a block called
//! inside a function written by hand, and a name two blocks of the crate declare.

use proc_macro2::{Delimiter, TokenStream, TokenTree};
use verus_syn::{Expr, FnMode, Item, ItemFn, Publish, ReturnType};

use crate::rules::Import;

/// The frame's blocks, by the name of their macro.
pub const BLOCKS: [&str; 5] = [
    "value_objects",
    "aggregate",
    "command",
    "bounded_context",
    "scenario",
];

/// The crate of the frame's blocks, as a path names it.
pub const BLOCK_CRATE: &str = "trustbelt_macros";

/// Whether a macro of this name is one of the frame's blocks, if its path is theirs.
pub fn is_block_name(name: &str) -> bool {
    BLOCKS.contains(&name)
}

/// The block a call of a macro at item level stands for, when its last segment names one: its
/// name, and whether its path is really the frame's (`Ok`), or why not (`Err`). `imports` are
/// the names the file imports.
pub fn block_call(
    path: &verus_syn::Path,
    imports: &[Import],
) -> Option<(String, Result<(), String>)> {
    let segments: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let name = segments.last()?.clone();
    if !is_block_name(&name) {
        return None;
    }
    let imported = imports.iter().any(|import| {
        import.path == [BLOCK_CRATE] && import.name.as_deref() == Some(&name) && !import.renamed
    });
    let verdict = match segments.as_slice() {
        [first, _] if first == BLOCK_CRATE => Ok(()),
        [_] if imported => Ok(()),
        [_] => Err(format!(
            "`{name}!` here is not the frame's block: this file does not import `{name}` from \
             `{BLOCK_CRATE}` by its name, so it may be another macro of that name; write `use \
             {BLOCK_CRATE}::{name};` (or `use {BLOCK_CRATE}::{{{}}};`) at the top of the file",
            BLOCKS.join(", ")
        )),
        _ => Err(format!(
            "`{}!` is not the frame's block `{name}!`; write it as `{name}! {{ .. }}` with `use \
             {BLOCK_CRATE}::{name};`, or as `{BLOCK_CRATE}::{name}! {{ .. }}`",
            segments.join("::")
        )),
    };
    Some((name, verdict))
}

/// Why an import that binds a block's name, or the blocks' crate, is refused, if it is: a block
/// is imported from `trustbelt_macros` by its name, without `as`, and nothing else is imported
/// under a block's name.
pub fn import_refusal(import: &Import) -> Option<String> {
    let written = import.written();
    let from_blocks = import
        .path
        .first()
        .is_some_and(|first| first == BLOCK_CRATE);
    match &import.name {
        None if from_blocks => Some(format!(
            "`use {written}` imports the blocks with `*`; import each block by its name, `use \
             {BLOCK_CRATE}::{{{}}};`, so that the name is the frame's block and nothing else",
            BLOCKS.join(", ")
        )),
        Some(name) if import.renamed && (from_blocks || import.path.is_empty()) => Some(format!(
            "`use {written}` gives the frame's blocks or their crate another name, under which \
             the rules would not know them; import them as they are named, `use \
             {BLOCK_CRATE}::{{{}}};`, and drop `as {name}`",
            BLOCKS.join(", ")
        )),
        Some(name) if is_block_name(name) && !(from_blocks && import.path.len() == 1) => {
            Some(format!(
                "`use {written}` binds `{name}`, the name of one of the frame's blocks, to \
                 something else; a domain crate writes its blocks with `{BLOCK_CRATE}`'s: \
                 `use {BLOCK_CRATE}::{name};`"
            ))
        }
        Some(name) if name == BLOCK_CRATE && !import.path.is_empty() => Some(format!(
            "`use {written}` binds `{BLOCK_CRATE}`, the name of the frame's blocks' crate, to \
             something else; delete it"
        )),
        Some(_) | None => None,
    }
}

/// What a domain crate may write by hand inside `verus!`, the reason an item is refused if it is.
/// It holds proofs and lemmas (`proof fn`), helpers (`spec fn` with a body), the code of a
/// formula (an executable `fn` whose one `ensures` says its result equals a call of a `spec fn`
/// on its parameters, in order, see [`paired_formula`]), and `use` lines. Everything that runs
/// or that Verus is asked to trust is written by a block: no `impl` of any trait or type, no type,
/// no constant, no trait, no module, no macro.
pub fn refused_by_hand(item: &Item) -> Option<String> {
    let only = "inside `verus!` a domain crate writes by hand proofs and lemmas (`proof fn`), \
                helpers (`spec fn`), the code of a formula (`fn f(..) -> (out: T) ensures out == \
                spec_f(..)`) and `use` lines; everything else is written by a block";
    match item {
        Item::Fn(function) => refused_function(function),
        Item::Use(_) | Item::BroadcastUse(_) => None,
        Item::Impl(implementation) => Some(match &implementation.trait_ {
            Some((_, path, _)) => format!(
                "`impl {} for ..` is written by hand; the blocks write every implementation of \
                 the frame's traits, and Verus proves what they write: write the aggregate, \
                 command or bounded context in its block, and a proof the block cannot write as \
                 a `proof fn` the command's row names (`proved by lemma_..`)",
                path.segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::")
            ),
            None => format!(
                "an `impl` written by hand gives a type functions that no block names; {only}: \
                 write a free `spec fn` or `proof fn` instead, or an operation of the value in \
                 `value_objects!`"
            ),
        }),
        Item::Struct(_) | Item::Enum(_) | Item::Type(_) | Item::Union(_) => Some(format!(
            "a type is declared by a block: a number or a choice in `value_objects!`, an \
             aggregate and its states in `aggregate!`, a command in `command!`, the bounded \
             context in `bounded_context!`; {only}"
        )),
        Item::Const(_) | Item::Static(_) => Some(format!(
            "a constant is written in `value_objects!`, as a constant of its type: \
             `Attempts(u8) {{ const THREE = 3; }}`; {only}"
        )),
        Item::Macro(macro_item) => {
            let name = macro_item
                .mac
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            Some(if is_block_name(&name) {
                format!(
                    "`{name}!` is called inside `verus!`; a block stands at the top of the file, \
                     outside `verus!`: move it out"
                )
            } else {
                format!("`{name}!` declares or calls a macro as an item; {only}")
            })
        }
        Item::Mod(_) => Some(format!(
            "a module is a file of its own, declared with `mod name;` outside `verus!`; {only}"
        )),
        Item::Trait(_) | Item::TraitAlias(_) => Some(format!(
            "a domain crate declares no trait: the frame's traits are its blocks; {only}"
        )),
        Item::AssumeSpecification(_)
        | Item::BroadcastGroup(_)
        | Item::ExternCrate(_)
        | Item::ForeignMod(_)
        | Item::Global(_)
        | Item::Verbatim(_) => Some(only.to_string()),
        // `Item` is not exhaustive: an item of a later Verus is refused until it is read here.
        _ => Some(only.to_string()),
    }
}

/// Why a function written by hand is refused, if it is.
fn refused_function(function: &ItemFn) -> Option<String> {
    let sig = &function.sig;
    let name = &sig.ident;
    let bodiless = function.semi_token.is_some();
    match &sig.mode {
        FnMode::Proof(_) if bodiless => Some(format!(
            "`proof fn {name}` has no body, so Verus takes what it ensures without a proof; \
             write the proof"
        )),
        FnMode::Proof(_) => None,
        // `escapes` refuses an axiom.
        FnMode::ProofAxiom(_) => None,
        FnMode::Spec(_) | FnMode::SpecChecked(_) => {
            if matches!(sig.publish, Publish::Uninterp(_)) || bodiless {
                Some(format!(
                    "`spec fn {name}` has no body, so it means whatever a proof needs it to \
                     mean; write what it is"
                ))
            } else {
                None
            }
        }
        FnMode::Exec(_) | FnMode::Default => paired_formula(function).err(),
    }
}

/// The formula an executable function written by hand is the code of: the `spec fn` its one
/// `ensures` names, as `out == spec_f(a, b)` with `out` its result and `a, b` its parameters in
/// order, a parameter that is a table held in memory (`accounts: &Table<AccountId, Account>`, the
/// code of a question a fact asks of the store) given as what it holds, `accounts@`. Such a
/// function is proved to give exactly what the formula says, so it decides nothing the formula
/// does not; it takes nothing by `&mut`, so it changes nothing else.
pub fn paired_formula(function: &ItemFn) -> Result<String, String> {
    let sig = &function.sig;
    let name = &sig.ident;
    let write = format!(
        "an executable `fn` written by hand stands only as the code of a formula: write it as \
         `fn {name}(a: A) -> (out: T) ensures out == spec_{name}(a), {{ .. }}` beside `spec fn \
         spec_{name}(a: A) -> T {{ .. }}`, or write the operation in `value_objects!`, which \
         writes both"
    );
    // Each parameter by its name, and whether it is a table held in memory, given to the
    // formula as what it holds.
    let held = |ty: &verus_syn::Type| -> bool {
        let verus_syn::Type::Reference(reference) = ty else {
            return false;
        };
        let verus_syn::Type::Path(path) = &*reference.elem else {
            return false;
        };
        path.path
            .segments
            .last()
            .is_some_and(|last| last.ident == "Table")
    };
    let parameters: Option<Vec<(String, bool)>> = sig
        .inputs
        .iter()
        .map(|input| match &input.kind {
            verus_syn::FnArgKind::Typed(typed) => match (&*typed.pat, &*typed.ty) {
                (_, verus_syn::Type::Reference(reference)) if reference.mutability.is_some() => {
                    None
                }
                (verus_syn::Pat::Ident(ident), ty) => Some((ident.ident.to_string(), held(ty))),
                _ => None,
            },
            verus_syn::FnArgKind::Receiver(_) => None,
        })
        .collect();
    let Some(parameters) = parameters else {
        return Err(format!(
            "`fn {name}` takes `self`, `&mut` or a pattern; {write}"
        ));
    };
    let ReturnType::Type(_, _, Some(named), _) = &sig.output else {
        return Err(format!("`fn {name}` names no result; {write}"));
    };
    let verus_syn::Pat::Ident(result) = &named.1 else {
        return Err(format!("`fn {name}` names no result; {write}"));
    };
    let clauses: Vec<&Expr> = sig
        .spec
        .ensures
        .iter()
        .flat_map(|ensures| ensures.exprs.exprs.iter())
        .collect();
    let [Expr::Binary(binary)] = clauses.as_slice() else {
        return Err(format!(
            "`fn {name}` does not ensure exactly one thing, its result as a formula; {write}"
        ));
    };
    let is_result =
        |expr: &Expr| matches!(expr, Expr::Path(path) if path.path.is_ident(&result.ident));
    let formula = |expr: &Expr| -> Option<String> {
        let Expr::Call(call) = expr else { return None };
        let Expr::Path(called) = &*call.func else {
            return None;
        };
        let called = called.path.get_ident()?.to_string();
        let arguments: Option<Vec<(String, bool)>> = call
            .args
            .iter()
            .map(|arg| match arg {
                Expr::Path(path) => path.path.get_ident().map(|name| (name.to_string(), false)),
                Expr::View(view) => match &*view.expr {
                    Expr::Path(path) => path.path.get_ident().map(|name| (name.to_string(), true)),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        (arguments? == parameters).then_some(called)
    };
    let equal = matches!(binary.op, verus_syn::BinOp::Eq(_));
    let called = if equal && is_result(&binary.left) {
        formula(&binary.right)
    } else if equal && is_result(&binary.right) {
        formula(&binary.left)
    } else {
        None
    };
    called.ok_or_else(|| {
        format!(
            "`fn {name}` ensures something other than `{} == <a spec fn>({})`; {write}",
            result.ident,
            parameters
                .iter()
                .map(|(p, held)| if *held { format!("{p}@") } else { p.clone() })
                .collect::<Vec<_>>()
                .join(", ")
        )
    })
}

/// What a block becomes, as the frame's own `trustbelt-dsl` writes it: the same function the
/// procedural macro calls, so that what the rules read is what Verus is given. Or why it does not
/// expand: the line, and the block's own message.
pub fn expand(name: &str, input: TokenStream) -> Result<TokenStream, (usize, String)> {
    let expanded = written(name, input)?;
    match refused_beside(&expanded) {
        Some(refused) => Err(refused),
        None => Ok(expanded),
    }
}

thread_local! {
    /// The blocks of the contexts and ties the crate being read depends on, by the name of the
    /// context or of the tie, each with the name of its crate: what the compiler hands a tie or a
    /// `joins` through the macro of each name (`@shown`), which the tool hands it here.
    static SHOWN: std::cell::RefCell<std::collections::BTreeMap<String, (String, TokenStream)>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

/// Forgets the blocks shown so far: before the crates of another crate are read.
pub fn unshow() {
    SHOWN.with(|shown| shown.borrow_mut().clear());
}

/// Shows the blocks of the domain crates `package` depends on, read from their files: what a tie
/// or a `joins` of it names, under the name of each context and of each tie's type, with the path
/// of the module its block stands in. A context in parts is shown gathered, as the compiler hands
/// it on: its declaring block, then each part.
pub fn show_dependencies(dependencies: &[&cargo_metadata::Package]) -> anyhow::Result<()> {
    unshow();
    for dependency in dependencies {
        let krate = dependency.name.replace('-', "_");
        let files = crate::modules::files(dependency)?;
        let mut texts = Vec::new();
        for path in &files.files {
            texts.push((path.clone(), std::fs::read_to_string(path)?));
        }
        let read: Vec<(&std::path::Path, &str)> = texts
            .iter()
            .map(|(p, t)| (p.as_path(), t.as_str()))
            .collect();
        let gatherings = crate::parts::gatherings(&read);
        for (path, text) in &texts {
            let module = files
                .modules
                .iter()
                .find(|(file, _)| file == path)
                .map(|(_, module)| module.clone())
                .unwrap_or_default();
            let at = std::iter::once(krate.clone())
                .chain(module)
                .collect::<Vec<_>>()
                .join("::");
            for (_, _, tokens) in crate::tied::blocks_of(path, text) {
                let (name, shown) = match head_of(&tokens) {
                    Head::Declaring { name, parts } if !parts.is_empty() => {
                        let gathered = gatherings
                            .iter()
                            .find(|gathering| gathering.context == name.0)
                            .map(|gathering| gathering.tokens());
                        let Some(gathered) = gathered else { continue };
                        (name.0, gathered)
                    }
                    Head::Declaring { name, .. } => (name.0, tokens.clone()),
                    Head::Tie { left, .. } => (format!("{}Tie", left.0), tokens.clone()),
                    _ => continue,
                };
                SHOWN.with(|registry| {
                    registry.borrow_mut().insert(name, (at.clone(), shown));
                });
            }
        }
    }
    Ok(())
}

/// A tie or a `joins` with what it names gathered from the blocks shown, as the compiler hands it
/// back to `bounded_context!` (`@shown [] { <block> } { <crate> { <named> } } ..`); the block as it
/// is where it is neither, and why where a name it reads was not shown.
fn gathered_for(input: &TokenStream) -> Result<TokenStream, (usize, String)> {
    let named: Vec<(String, usize)> = match head_of(input) {
        Head::Tie { left, to } => std::iter::once(left).chain(to).collect(),
        Head::Joins { rows, .. } => rows
            .into_iter()
            .flat_map(|(context, tie)| std::iter::once(context).chain(tie))
            .collect(),
        _ => return Ok(input.clone()),
    };
    let braced =
        |inner: TokenStream| TokenTree::Group(proc_macro2::Group::new(Delimiter::Brace, inner));
    let mut out: TokenStream = [
        TokenTree::Punct(proc_macro2::Punct::new('@', proc_macro2::Spacing::Alone)),
        TokenTree::Ident(proc_macro2::Ident::new(
            "shown",
            proc_macro2::Span::call_site(),
        )),
        TokenTree::Group(proc_macro2::Group::new(
            Delimiter::Bracket,
            TokenStream::new(),
        )),
        braced(input.clone()),
    ]
    .into_iter()
    .collect();
    for (name, line) in named {
        let found = SHOWN.with(|shown| shown.borrow().get(&name).cloned());
        let Some((krate, tokens)) = found else {
            return Err((
                line,
                format!(
                    "`{name}` is declared in no crate this one depends on: a tie and a `joins` read each context and tie they name in the crate that declares it; depend on that crate, and import its name (`use <crate>::{name};`)"
                ),
            ));
        };
        let mut inner: TokenStream = krate
            .parse()
            .map_err(|_| (line, format!("`{krate}` is no path of a module")))?;
        inner.extend([braced(tokens)]);
        out.extend([braced(inner)]);
    }
    Ok(out)
}

/// What a block becomes, with a refusal it writes beside what it becomes among its items (a
/// context of more commands than it holds is written all the same): what the names of the crate
/// are read in, so that `trustbelt fmt` imports them, and the compiler says the refusal alone. A
/// tie and a `joins` are read with what they name gathered (`show`).
pub fn written(name: &str, input: TokenStream) -> Result<TokenStream, (usize, String)> {
    let input = if name == "bounded_context" {
        gathered_for(&input)?
    } else {
        input
    };
    let expanded = match name {
        "value_objects" => trustbelt_dsl::expand_value_objects(input),
        "aggregate" => trustbelt_dsl::expand_aggregate(input),
        "command" => trustbelt_dsl::expand_command(input),
        "bounded_context" => trustbelt_dsl::expand_bounded_context(input),
        "scenario" => trustbelt_dsl::expand_scenario(input),
        other => return Err((0, format!("`{other}!` is not one of the frame's blocks"))),
    };
    expanded.map_err(|error| (error.span().start().line, error.to_string()))
}

/// A refusal a block writes beside what it becomes, `compile_error!` among its items (a context of
/// more commands than it holds is written all the same, so that the crate's other blocks find
/// its names): its line and its message, as the block's refusal, so that the rules print it
/// before the compiler runs.
fn refused_beside(expanded: &TokenStream) -> Option<(usize, String)> {
    let trees: Vec<TokenTree> = expanded.clone().into_iter().collect();
    trees.windows(3).find_map(|three| match three {
        [
            TokenTree::Ident(name),
            TokenTree::Punct(bang),
            TokenTree::Group(said),
        ] if name == "compile_error" && bang.as_char() == '!' => {
            let message: verus_syn::LitStr = verus_syn::parse2(said.stream()).ok()?;
            Some((message.span().start().line, message.value()))
        }
        _ => None,
    })
}

/// The leaves of a block's text on one line: identifiers, punctuation and literals as written.
fn leaves_on(tokens: &TokenStream, line: usize, out: &mut Vec<String>) {
    for tree in tokens.clone() {
        match tree {
            TokenTree::Group(group) => leaves_on(&group.stream(), line, out),
            TokenTree::Ident(ident) if ident.span().start().line == line => {
                out.push(ident.to_string());
            }
            TokenTree::Punct(punct) if punct.span().start().line == line => {
                out.push(punct.as_char().to_string());
            }
            TokenTree::Literal(literal) if literal.span().start().line == line => {
                out.push(literal.to_string());
            }
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// Whether the author's own text, on the line a finding in what a block became points at, holds
/// what the rule refuses: then the author wrote it, and the macro only passed it on. Otherwise the
/// macro wrote it, and the finding is a defect of the macro.
pub fn authored(rule: &str, input: &TokenStream, line: usize) -> bool {
    let mut leaves = Vec::new();
    leaves_on(input, line, &mut leaves);
    let has = |word: &str| leaves.iter().any(|leaf| leaf == word);
    let called = |names: &dyn Fn(&str) -> bool| {
        leaves
            .windows(2)
            .any(|pair| names(&pair[0]) && pair[1] == "!")
    };
    match rule {
        "escapes" => ["assume", "admit", "assume_specification", "axiom"]
            .iter()
            .chain(crate::rules::LOOSENING.iter())
            .any(|word| has(word)),
        "hidden" => {
            has("cfg")
                || has("cfg_attr")
                || called(&|name| crate::rules::BUILD_MACROS.contains(&name))
                || called(&|name| name.starts_with("is_") && name.ends_with("_feature_detected"))
        }
        "unverified" => {
            has("path") || called(&|name| crate::rules::INCLUSION_MACROS.contains(&name))
        }
        "conditions" => ["requires", "ensures", "recommends", "returns"]
            .iter()
            .any(|word| has(word)),
        // A match arm the author wrote on this line: `=>` is written as two punctuation marks.
        "wildcards" => leaves
            .windows(2)
            .any(|pair| pair[0] == "=" && pair[1] == ">"),
        _ => false,
    }
}

/// Whether the author's text of a block writes `name` on `line`.
pub fn writes(input: &TokenStream, line: usize, name: &str) -> bool {
    let mut leaves = Vec::new();
    leaves_on(input, line, &mut leaves);
    leaves.iter().any(|leaf| leaf == name)
}

/// Where a block stands in its file: the name of its macro, its first and last lines.
pub struct Placed<'a> {
    pub name: &'a str,
    pub first: usize,
    pub last: usize,
    pub input: &'a TokenStream,
}

impl Placed<'_> {
    /// A finding of `rule` in what the block became, at `line` of the emitted code, with the
    /// rule's message: where it is reported, and what it says. A line the macro took from the
    /// author's text is reported there; a line the macro made up, at the block's first line.
    pub fn told(&self, rule: &str, line: usize, message: &str) -> (usize, String) {
        self.told_as(authored(rule, self.input, line), line, message)
    }

    /// A finding about a name in what the block became, at `line` of the emitted code: the
    /// author's when the author's text on that line writes the name, the macro's otherwise.
    pub fn told_named(&self, name: &str, line: usize, message: &str) -> (usize, String) {
        self.told_as(writes(self.input, line, name), line, message)
    }

    fn told_as(&self, by_author: bool, line: usize, message: &str) -> (usize, String) {
        let inside = (self.first..=self.last).contains(&line);
        let at = if inside { line } else { self.first };
        let name = self.name;
        let first = self.first;
        if inside && by_author {
            (
                at,
                format!(
                    "your text in `{name}!` (line {first}), as the block passes it on to Verus: \
                     {message}"
                ),
            )
        } else {
            (
                at,
                format!(
                    "in what `{name}!` (line {first}) became, which Verus is given: {message}. \
                     Your text here does not hold it: this is a defect of the macro, not of \
                     your text; report it at {}/issues, with what `trustbelt expand` prints \
                     for the block",
                    env!("CARGO_PKG_REPOSITORY")
                ),
            )
        }
    }
}

/// The frame's own error of a decider that rejects nothing.
pub const NO_ERROR: &str = "NoError";

/// An enum of what a block became: its variants, and whether none of them carries anything.
struct Enum {
    variants: Vec<String>,
    plain: bool,
}

/// The items of an emitted file, the inside of `verus!` included, and the inside of each module
/// a block writes its items in, a module written inline that reads every name of its parent
/// (`use super::*;`), in place of the module.
pub(crate) fn items_of(items: &[Item], out: &mut Vec<Item>) {
    for item in items {
        if let Item::Mod(verus_syn::ItemMod {
            content: Some((_, inside)),
            ..
        }) = item
            && inside.iter().any(crate::erased::reads_its_parent)
        {
            items_of(inside, out);
        } else if let Item::Macro(macro_) = item
            && macro_
                .mac
                .path
                .segments
                .last()
                .is_some_and(|s| s.ident == "verus")
        {
            let tokens = verus_syn::rejoin_tokens(macro_.mac.tokens.clone());
            if let Ok(inside) = verus_syn::parse2::<verus_syn::File>(tokens) {
                items_of(&inside.items, out);
            }
        } else {
            out.push(item.clone());
        }
    }
}

/// The last segment of a type written as a path, for the tests.
#[cfg(test)]
pub(crate) fn type_name(ty: &verus_syn::Type) -> Option<String> {
    type_path(ty).map(|(name, _)| name)
}

/// The last segment of a type written as a path, and whether its first segment is the frame.
fn type_path(ty: &verus_syn::Type) -> Option<(String, bool)> {
    let verus_syn::Type::Path(path) = ty else {
        return None;
    };
    let last = path.path.segments.last()?.ident.to_string();
    let framed = path
        .path
        .segments
        .first()
        .is_some_and(|s| s.ident == "trustbelt_domain");
    Some((last, framed))
}

/// Whether an implementation is of the frame's trait of this name.
fn implements(implementation: &verus_syn::ItemImpl, name: &str) -> bool {
    implementation.trait_.as_ref().is_some_and(|(_, path, _)| {
        path.segments.last().is_some_and(|s| s.ident == name)
            && path
                .segments
                .first()
                .is_some_and(|s| s.ident == "trustbelt_domain")
    })
}

/// The associated type of this name in an implementation, with its line.
fn associated<'a>(
    implementation: &'a verus_syn::ItemImpl,
    name: &str,
) -> Option<(&'a verus_syn::Type, usize)> {
    implementation.items.iter().find_map(|item| match item {
        verus_syn::ImplItem::Type(ty) if ty.ident == name => {
            Some((&ty.ty, ty.ident.span().start().line))
        }
        _ => None,
    })
}

/// What the frame assumes of what a block became and Verus cannot state, the rule `unstated`:
/// a decider's kinds are its events by name, its arrows an enum of unit variants each of the
/// kind and from the state it is named for, and each kind the kind of an arrow
/// ([`events_and_arrows`]), so that "every arrow is walked" says that every event happens and
/// every arrow drawn is walked; a decider's error is the frame's `NoError` or an enum of the block, and its kinds of
/// error are `NoError` with it, or an enum of unit variants that are the errors by name, which
/// `error_kind` gives each error by its own name ([`errors_and_kinds`]), so that one example for
/// each kind is one for each reason to reject; and the kinds of a bounded context's external
/// commands are such an enum with one variant for each external command, of its name, and
/// `external_kind` gives each command the kind of its own name, so that one carried example for
/// each kind is one for each command; and the aggregate an external command `meets`, where a
/// scenario reads the error it names, is the aggregate `step` decides the command in
/// ([`met_aggregates`]), which the frame's `Meets` proves only as far as a decision shows it.
pub fn unstated(file: &verus_syn::File) -> Vec<(usize, String)> {
    let mut items = Vec::new();
    items_of(&file.items, &mut items);
    let enums: Vec<(String, Enum)> = items
        .iter()
        .filter_map(|item| match item {
            Item::Enum(e) => Some((
                e.ident.to_string(),
                Enum {
                    variants: e.variants.iter().map(|v| v.ident.to_string()).collect(),
                    plain: !e.variants.is_empty()
                        && e.variants
                            .iter()
                            .all(|v| matches!(v.fields, verus_syn::Fields::Unit)),
                },
            )),
            _ => None,
        })
        .collect();
    let mut found = Vec::new();
    for item in &items {
        let Item::Impl(implementation) = item else {
            continue;
        };
        let line = implementation.impl_token.span.start().line;
        if implements(implementation, "Decider") {
            found.extend(errors_and_kinds(implementation, &enums, line));
        }
        if implements(implementation, "Decider") {
            found.extend(events_and_arrows(implementation, &enums, line));
        }
        if implements(implementation, "BoundedContext") {
            found.extend(external_kinds(implementation, &enums, line));
            found.extend(met_aggregates(implementation, &items));
        }
    }
    found
}

/// How an arm of `step` hands an external command its aggregate, and how `meets` names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Met {
    /// The aggregate the table holds under the command's key (`handled_in`).
    Held,
    /// The aggregate's `initial()` under a free key (`created_in`).
    Created,
    /// The aggregate alone, named by no key (`handled`).
    Alone,
}

/// The table in which an external command's arm of `step` decides the command, and how it hands
/// the command its aggregate: `Routed::External(External::Repay(id, command)) => match
/// handled_in::<LoanId, Repay, DomainEvent>(self.loans, id, command)` is `("Repay", ("loans",
/// Met::Held))`, and `Routed::External(External::Adjust(command)) => match
/// handled_alone::<Adjust, DomainEvent>(self.book, command)` is `("Adjust", ("book",
/// Met::Alone))`.
fn stepped_tables(
    implementation: &verus_syn::ItemImpl,
    items: &[Item],
) -> Vec<(String, (String, Met))> {
    let (Some(arms), _) = match_arms(implementation, "step") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for arm in arms {
        let verus_syn::Pat::TupleStruct(outer) = &arm.pat else {
            continue;
        };
        if segments(&outer.path).last().map(String::as_str) != Some("External") {
            continue;
        }
        let [verus_syn::Pat::TupleStruct(inner)] = outer.elems.iter().collect::<Vec<_>>()[..]
        else {
            continue;
        };
        let Some(routed) = segments(&inner.path).last().cloned() else {
            continue;
        };
        let Some(body) = arm_of_step(&arm.body, implementation, items) else {
            continue;
        };
        let Expr::Call(call) = &*body.expr else {
            continue;
        };
        let Expr::Path(function) = &*call.func else {
            continue;
        };
        let Some(last) = function.path.segments.last() else {
            continue;
        };
        let created = match last.ident.to_string().as_str() {
            "created_in" => Met::Created,
            "handled_in" => Met::Held,
            "handled_alone" => Met::Alone,
            _ => continue,
        };
        let Some(Expr::Field(field)) = call.args.first() else {
            continue;
        };
        let (Expr::Path(base), verus_syn::Member::Named(table)) = (&*field.base, &field.member)
        else {
            continue;
        };
        if segments(&base.path) == ["self"] {
            found.push((routed, (table.to_string(), created)));
        }
    }
    found
}

/// The `match` an arm of `step` decides its command in: the arm's own, or, where the arm names the
/// step of its command, `self.step_repay(id, command)`, the body of that formula of the context,
/// which takes the key and the command as it is given them.
fn arm_of_step<'a>(
    arm: &'a Expr,
    implementation: &verus_syn::ItemImpl,
    items: &'a [Item],
) -> Option<&'a verus_syn::ExprMatch> {
    match arm {
        Expr::Match(body) => Some(body),
        Expr::MethodCall(call) if is_name(&call.receiver, "self") => {
            let arguments: Vec<String> = call
                .args
                .iter()
                .map(|argument| match argument {
                    Expr::Path(path) => segments(&path.path).join("::"),
                    _ => String::new(),
                })
                .collect();
            let context = type_path(&implementation.self_ty).map(|(name, _)| name);
            items.iter().find_map(|item| {
                let Item::Impl(inherent) = item else {
                    return None;
                };
                if inherent.trait_.is_some()
                    || type_path(&inherent.self_ty).map(|(name, _)| name) != context
                {
                    return None;
                }
                inherent.items.iter().find_map(|function| {
                    let verus_syn::ImplItem::Fn(function) = function else {
                        return None;
                    };
                    if function.sig.ident != call.method {
                        return None;
                    }
                    let parameters: Vec<String> = function
                        .sig
                        .inputs
                        .iter()
                        .filter_map(|input| match &input.kind {
                            verus_syn::FnArgKind::Typed(typed) => match &*typed.pat {
                                verus_syn::Pat::Ident(name) => Some(name.ident.to_string()),
                                _ => Some(String::new()),
                            },
                            verus_syn::FnArgKind::Receiver(_) => None,
                        })
                        .collect();
                    if parameters != arguments {
                        return None;
                    }
                    match only_expr(&function.block)? {
                        Expr::Match(body) => Some(body),
                        _ => None,
                    }
                })
            })
        }
        _ => None,
    }
}

/// The one expression a block holds, if it holds nothing else.
fn only_expr(block: &verus_syn::Block) -> Option<&Expr> {
    match block.stmts.as_slice() {
        [verus_syn::Stmt::Expr(expr, None)] => Some(expr),
        _ => None,
    }
}

/// `self.<table>`, the table of the bounded context a `meets` reads.
fn context_table(expr: &Expr) -> Option<String> {
    let Expr::Field(field) = expr else {
        return None;
    };
    let (Expr::Path(base), verus_syn::Member::Named(table)) = (&*field.base, &field.member) else {
        return None;
    };
    (segments(&base.path) == ["self"]).then(|| table.to_string())
}

/// Whether an expression is the path `name`, one segment.
fn is_name(expr: &Expr, name: &str) -> bool {
    matches!(expr, Expr::Path(p) if segments(&p.path) == [name])
}

/// The table a `meets` reads and how it names the aggregate: `held_in(self.loans, id)` is
/// `("loans", Met::Held)`, `free_in(self.people, id)` is `("people", Met::Created)`, both the
/// frame's, and `Some(self.book)` is `("book", Met::Alone)`. `None` for any other body.
fn met_table(function: &verus_syn::ImplItemFn) -> Option<(String, Met)> {
    let body = only_expr(&function.block)?;
    let Expr::Call(call) = body else {
        return None;
    };
    // An aggregate alone is always there: `Some(self.book)`.
    if is_name(&call.func, "Some")
        && let [value] = call.args.iter().collect::<Vec<_>>()[..]
    {
        return context_table(value).map(|table| (table, Met::Alone));
    }
    let Expr::Path(function) = &*call.func else {
        return None;
    };
    let path = segments(&function.path);
    let met = match path.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["trustbelt_domain", "context", "held_in"] => Met::Held,
        ["trustbelt_domain", "context", "free_in"] => Met::Created,
        _ => return None,
    };
    let [table, key] = call.args.iter().collect::<Vec<_>>()[..] else {
        return None;
    };
    if !is_name(key, "id") {
        return None;
    }
    context_table(table).map(|table| (table, met))
}

/// The command an implementation of the frame's `Meets` is for: `impl
/// ::trustbelt_domain::context::Meets<Repay> for Lender` is `Repay`.
fn met_command(implementation: &verus_syn::ItemImpl) -> Option<String> {
    if !implements(implementation, "Meets") {
        return None;
    }
    let (_, path, _) = implementation.trait_.as_ref()?;
    let verus_syn::PathArguments::AngleBracketed(arguments) = &path.segments.last()?.arguments
    else {
        return None;
    };
    let [verus_syn::GenericArgument::Type(verus_syn::Type::Path(command))] =
        arguments.args.iter().collect::<Vec<_>>()[..]
    else {
        return None;
    };
    segments(&command.path).last().cloned()
}

/// What is wrong with the aggregates the external commands meet, as `bounded_context!` wrote
/// them.
///
/// A scenario that names the error its command is rejected with (`rejected: AcceptOffer::
/// HasOpenLoan`) proves that the command gives it in what `Meets::meets(given, key)` gives, and
/// that the bounded context rejects the command. Those say the same thing only when `meets` is the
/// aggregate `step` decides the command in: the aggregate the command's table holds under its key,
/// the aggregate's `initial()` where the key is free for a command that creates one, or the
/// aggregate alone for a command on one. The
/// frame's `Meets` proves that `step` rejects the command exactly where the decision on what
/// `meets` gives does, which a decision cannot tell from an aggregate made up where none is
/// stored, one in which the command is always rejected; so each `meets` is also held here to the
/// arm of `step` for its command.
fn met_aggregates(implementation: &verus_syn::ItemImpl, items: &[Item]) -> Vec<(usize, String)> {
    let stepped = stepped_tables(implementation, items);
    let mut found = Vec::new();
    for item in items {
        let Item::Impl(met) = item else {
            continue;
        };
        let Some(routed) = met_command(met) else {
            continue;
        };
        // A command of another bounded context of the crate meets an aggregate of that one.
        if type_path(&met.self_ty).map(|(name, _)| name)
            != type_path(&implementation.self_ty).map(|(name, _)| name)
        {
            continue;
        }
        for function in &met.items {
            let verus_syn::ImplItem::Fn(function) = function else {
                continue;
            };
            if function.sig.ident != "meets" {
                continue;
            }
            let at = function.sig.ident.span().start().line;
            let step = stepped.iter().find(|(a, _)| *a == routed).map(|(_, t)| t);
            let met = met_table(function);
            match (step, met) {
                (Some(step), Some(met)) if *step == met => {}
                (Some((table, how)), _) => {
                    let wanted = match how {
                        Met::Created => format!("`free_in(self.{table}, id)`"),
                        Met::Held => format!("`held_in(self.{table}, id)`"),
                        Met::Alone => format!("`Some(self.{table})`"),
                    };
                    found.push((
                        at,
                        format!(
                            "`Meets<{routed}>::meets` is not the aggregate `step` decides `{routed}` \
                             in, {wanted}; a scenario that names an error of `{routed}` would \
                             read it in another aggregate than the bounded context decides in"
                        ),
                    ));
                }
                (None, _) => found.push((
                    at,
                    format!(
                        "`Meets<{routed}>::meets` names an aggregate for a command that no arm of \
                         `step` decides through `handled_in` or `created_in` of a table, or \
                         `handled_alone` of an aggregate alone; a \
                         scenario that names an error of `{routed}` would read it in an \
                         aggregate the bounded context never decides in"
                    ),
                )),
            }
        }
    }
    found
}

/// The segments of a path, as written.
fn segments(path: &verus_syn::Path) -> Vec<String> {
    path.segments.iter().map(|s| s.ident.to_string()).collect()
}

/// The arms of a function of an implementation whose body is one `match`, with the function's
/// line; `None` for the arms when its body is anything else.
fn match_arms<'a>(
    implementation: &'a verus_syn::ItemImpl,
    name: &str,
) -> (Option<&'a [verus_syn::Arm]>, Option<usize>) {
    let function = implementation.items.iter().find_map(|item| match item {
        verus_syn::ImplItem::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let arms = function.and_then(|f| match f.block.stmts.as_slice() {
        [verus_syn::Stmt::Expr(Expr::Match(m), None)] => Some(m.arms.as_slice()),
        _ => None,
    });
    (arms, function.map(|f| f.sig.ident.span().start().line))
}

/// The variant an arm's pattern names, as `[Enum, Variant]`, whatever it binds of the fields.
fn arm_variant(arm: &verus_syn::Arm) -> Vec<String> {
    match &arm.pat {
        verus_syn::Pat::Path(p) => segments(&p.path),
        verus_syn::Pat::Struct(p) => segments(&p.path),
        verus_syn::Pat::TupleStruct(p) => segments(&p.path),
        _ => Vec::new(),
    }
}

/// The value an arm gives when it is a path, such as `PackKind::Packed`, as its segments.
fn arm_value(arm: &verus_syn::Arm) -> Vec<String> {
    match &*arm.body {
        Expr::Path(p) => segments(&p.path),
        _ => Vec::new(),
    }
}

/// Whether the arms of a `match` give each variant of `over` exactly one arm, `[over, v] =>
/// [to, w]` with `w` what `gives` asks of `v`.
fn one_arm_each(
    arms: Option<&[verus_syn::Arm]>,
    over: (&str, &Enum),
    to: &str,
    gives: impl Fn(&str, &str) -> bool,
) -> bool {
    let Some(arms) = arms else {
        return false;
    };
    let mut named: Vec<String> = Vec::new();
    for arm in arms {
        if arm.guard.is_some() {
            return false;
        }
        match (arm_variant(arm).as_slice(), arm_value(arm).as_slice()) {
            ([e, v], [k, w]) if e == over.0 && k == to && gives(v, w) => named.push(v.clone()),
            _ => return false,
        }
    }
    named.sort();
    let mut wanted = over.1.variants.clone();
    wanted.sort();
    named == wanted
}

/// The conjuncts of a condition: `a && (b && c)` is `a`, `b` and `c`.
fn conjuncts(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Paren(p) => conjuncts(&p.expr),
        Expr::Binary(b) if matches!(b.op, verus_syn::BinOp::And(_)) => {
            let mut all = conjuncts(&b.left);
            all.extend(conjuncts(&b.right));
            all
        }
        _ => vec![expr],
    }
}

/// What is wrong with a decider's events, kinds and arrows, as `command!` wrote them.
///
/// The frame asks one example for each arrow and proves that every arrow is walked. That says
/// every event happens only when the kinds are the events by name, `kind` gives each event the
/// kind of its own name and each kind is the kind of an arrow; and that every arrow drawn is
/// walked only when each arrow is of the kind it is named for and an arrow named for the state it
/// starts from (`ExpiredFromQuoted`) goes from that state in `along`.
fn events_and_arrows(
    implementation: &verus_syn::ItemImpl,
    enums: &[(String, Enum)],
    line: usize,
) -> Vec<(usize, String)> {
    let named = |name: &str| -> Option<(&Enum, String, usize)> {
        let (ty, at) = associated(implementation, name)?;
        let (name, framed) = type_path(ty)?;
        if framed {
            return None;
        }
        let found: Vec<&Enum> = enums
            .iter()
            .filter(|(n, _)| *n == name)
            .map(|(_, e)| e)
            .collect();
        match found.as_slice() {
            [one] => Some((*one, name, at)),
            _ => None,
        }
    };
    let (Some((events, event_name, _)), Some((kinds, kind_name, kind_at))) =
        (named("Event"), named("Kind"))
    else {
        return vec![(
            line,
            "`type Event` and `type Kind` of this `Decider` are not enums of the block; the \
             frame proves that every arrow is walked, which says that every event happens only \
             when the kinds are the events by name"
                .to_string(),
        )];
    };
    let mut found = Vec::new();
    let mut wanted = events.variants.clone();
    wanted.sort();
    let mut given = kinds.variants.clone();
    given.sort();
    if wanted != given {
        found.push((
            kind_at,
            format!(
                "`{kind_name}` is not one variant for each event of `{event_name}`, of the \
                 same name; the frame proves that every arrow is walked, which says that every \
                 event happens only when the kinds are the events by name"
            ),
        ));
    }
    let (arms, at) = match_arms(implementation, "kind");
    if !one_arm_each(arms, (&event_name, events), &kind_name, |v, w| v == w) {
        found.push((
            at.unwrap_or(line),
            format!(
                "`kind` does not give each event of `{event_name}` the kind of its own name \
                 in one arm of a `match`; the frame proves that every arrow is walked, which \
                 says that every event happens only then"
            ),
        ));
    }
    let Some((arrows, arrow_name, arrow_at)) = named("Arrow") else {
        found.push((
            line,
            "`type Arrow` of this `Decider` is not an enum of the block; the frame proves that \
             every arrow is walked, which says that every arrow drawn is walked only for an enum \
             with one variant for each arrow"
                .to_string(),
        ));
        return found;
    };
    if !arrows.plain {
        found.push((
            arrow_at,
            format!(
                "`{arrow_name}` is not an enum with at least one variant, none carrying \
                 anything; the frame proves that every arrow is walked, which says that every \
                 arrow drawn is walked only when each value is one arrow"
            ),
        ));
    }
    // The state an arrow is named for: `Quoted` of `ExpiredFromQuoted`, of the kind `Expired`.
    let from = |arrow: &str, kind: &str| -> Option<String> {
        arrow
            .strip_prefix(kind)?
            .strip_prefix("From")
            .filter(|state| !state.is_empty())
            .map(str::to_string)
    };
    let (arms, at) = match_arms(implementation, "arrow_kind");
    let of_its_kind = one_arm_each(arms, (&arrow_name, arrows), &kind_name, |a, k| {
        a == k || from(a, k).is_some()
    });
    // An arrow named for its kind alone is the one arrow of that kind.
    let pairs: Vec<(String, String)> = arms
        .into_iter()
        .flatten()
        .filter_map(|arm| {
            Some((
                arm_variant(arm).last()?.clone(),
                arm_value(arm).last()?.clone(),
            ))
        })
        .collect();
    let alone = pairs
        .iter()
        .any(|(a, k)| a == k && pairs.iter().any(|(other, kind)| kind == k && other != a));
    if !of_its_kind || alone {
        found.push((
            at.unwrap_or(line),
            format!(
                "`arrow_kind` does not give each arrow of `{arrow_name}` the kind it is named \
                 for in one arm of a `match` (`Paid` for the one arrow of `Paid`, `Expired` for \
                 each of `ExpiredFromQuoted` and `ExpiredFromAccepted`); the frame proves that \
                 every arrow is walked, which says that every arrow drawn is walked only then"
            ),
        ));
    }
    for kind in &kinds.variants {
        if wanted == given && of_its_kind && !pairs.iter().any(|(_, k)| k == kind) {
            found.push((
                at.unwrap_or(line),
                format!(
                    "`{kind}` of `{kind_name}` is the kind of no arrow of `{arrow_name}`; the \
                     frame proves that every arrow is walked, which says that the event \
                     `{kind}` happens only when an arrow is of its kind"
                ),
            ));
        }
    }
    let kind_of = |arrow: &str| -> Option<String> {
        pairs
            .iter()
            .find(|(a, _)| a == arrow)
            .map(|(_, k)| k.clone())
    };
    let (along, at) = match_arms(implementation, "along");
    for arrow in &arrows.variants {
        let Some(state) = kind_of(arrow).and_then(|kind| from(arrow, &kind)) else {
            continue;
        };
        let goes = along.into_iter().flatten().any(|arm| {
            arm_variant(arm).last() == Some(arrow)
                && arm.guard.is_none()
                && conjuncts(&arm.body).iter().any(|c| {
                    matches!(c, Expr::Is(is) if *is.variant_ident == state
                        && matches!(&*is.base, Expr::Path(p) if p.path.is_ident("before")))
                })
        });
        if !goes {
            found.push((
                at.unwrap_or(line),
                format!(
                    "`along` does not hold the arrow `{arrow}` to start from `{state}` \
                     (`before is {state}`); the frame proves that every arrow is walked, which \
                     says that the arrow from `{state}` is walked only then"
                ),
            ));
        }
    }
    found
}

/// What is wrong with a decider's errors and their kinds, as `command!` wrote them.
///
/// The frame asks one example for each kind of error and proves that every kind of error is
/// given. That says every reason to reject is given only when the error is the frame's `NoError`
/// and so is its kind, or the error is an enum of the block and its kinds an enum of unit variants
/// that are the errors by name, which `error_kind` gives each error by its own name.
fn errors_and_kinds(
    implementation: &verus_syn::ItemImpl,
    enums: &[(String, Enum)],
    line: usize,
) -> Vec<(usize, String)> {
    let no_error = |ty: &verus_syn::Type| {
        type_path(ty).is_some_and(|(name, framed)| name == NO_ERROR && framed)
    };
    let of_the_block = |ty: &verus_syn::Type| -> Option<(String, &Enum)> {
        let (name, framed) = type_path(ty)?;
        if framed {
            return None;
        }
        let found: Vec<&Enum> = enums
            .iter()
            .filter(|(n, _)| *n == name)
            .map(|(_, e)| e)
            .collect();
        match found.as_slice() {
            [one] if !one.variants.is_empty() => Some((name, *one)),
            _ => None,
        }
    };
    let error = associated(implementation, "Error");
    let kind = associated(implementation, "ErrorKind");
    let mut found = Vec::new();
    match error {
        Some((ty, _)) if no_error(ty) => {
            if !kind.is_some_and(|(ty, _)| no_error(ty)) {
                found.push((
                    kind.map_or(line, |(_, at)| at),
                    format!(
                        "`type ErrorKind` of this `Decider` is not the frame's `{NO_ERROR}`, \
                         though its `type Error` is; a decider that rejects nothing has no kind \
                         of error but that one"
                    ),
                ));
            }
        }
        Some((ty, at)) => {
            let Some((error_name, errors)) = of_the_block(ty) else {
                found.push((
                    at,
                    format!(
                        "`type Error` of this `Decider` is neither the frame's `{NO_ERROR}` nor \
                         an enum of the block with at least one variant; the frame asks one \
                         example for each kind of it, which is one for each reason to reject \
                         only for such an enum"
                    ),
                ));
                return found;
            };
            let kinds = kind.and_then(|(ty, at)| of_the_block(ty).map(|k| (k, at)));
            let Some(((kind_name, kinds), kind_at)) = kinds else {
                found.push((
                    kind.map_or(line, |(_, at)| at),
                    format!(
                        "`type ErrorKind` of this `Decider` is not an enum of the block; the \
                         frame asks one example for each kind of error, which is one for each \
                         reason to reject only when the kinds are the errors of \
                         `{error_name}` by name"
                    ),
                ));
                return found;
            };
            let mut wanted = errors.variants.clone();
            wanted.sort();
            let mut given = kinds.variants.clone();
            given.sort();
            if !kinds.plain || wanted != given {
                found.push((
                    kind_at,
                    format!(
                        "`{kind_name}` is not one variant for each error of `{error_name}`, of \
                         the same name and carrying nothing; the frame asks one example for each \
                         kind of error, which is one for each reason to reject only when the \
                         kinds are the errors by name"
                    ),
                ));
            }
            let (arms, at) = match_arms(implementation, "error_kind");
            if !one_arm_each(arms, (&error_name, errors), &kind_name, |v, w| v == w) {
                found.push((
                    at.unwrap_or(line),
                    format!(
                        "`error_kind` does not give each error of `{error_name}` the kind of its \
                         own name in one arm of a `match`; the frame asks one example for each \
                         kind of error, which is one for each reason to reject only then"
                    ),
                ));
            }
        }
        None => found.push((line, "this `Decider` has no `type Error`".to_string())),
    }
    found
}

/// What is wrong with a bounded context's kinds of external commands, as `bounded_context!` wrote
/// them.
fn external_kinds(
    implementation: &verus_syn::ItemImpl,
    enums: &[(String, Enum)],
    line: usize,
) -> Vec<(usize, String)> {
    let named = |ty: Option<(&verus_syn::Type, usize)>| -> Option<(&Enum, String, usize)> {
        let (ty, at) = ty?;
        let (name, framed) = type_path(ty)?;
        if framed {
            return None;
        }
        let found: Vec<&Enum> = enums
            .iter()
            .filter(|(n, _)| *n == name)
            .map(|(_, e)| e)
            .collect();
        match found.as_slice() {
            [one] => Some((*one, name, at)),
            _ => None,
        }
    };
    let external = named(associated(implementation, "External"));
    let kinds = named(associated(implementation, "ExternalKind"));
    let (Some((commands, external_name, _)), Some((kinds, kind_name, at))) = (external, kinds)
    else {
        return vec![(
            line,
            "`type External` and `type ExternalKind` of this `BoundedContext` are not enums of the \
             block; the frame asks one carried example for each kind of external command, which \
             is one for each command only when the kinds are the commands by name"
                .to_string(),
        )];
    };
    let mut found = Vec::new();
    let mut wanted = commands.variants.clone();
    wanted.sort();
    let mut given = kinds.variants.clone();
    given.sort();
    if !kinds.plain || wanted != given {
        found.push((
            at,
            format!(
                "`{kind_name}` is not one variant for each command of `{external_name}`, of the \
                 same name and carrying nothing; the frame asks one carried example for each \
                 kind, which is one for each command only when the kinds are the commands by \
                 name"
            ),
        ));
    }
    let function = implementation.items.iter().find_map(|item| match item {
        verus_syn::ImplItem::Fn(f) if f.sig.ident == "external_kind" => Some(f),
        _ => None,
    });
    let arms = function.and_then(|f| match f.block.stmts.as_slice() {
        [verus_syn::Stmt::Expr(Expr::Match(m), None)] => Some(&m.arms),
        _ => None,
    });
    let own = |arm: &verus_syn::Arm| -> bool {
        let routed = match &arm.pat {
            verus_syn::Pat::TupleStruct(p) => p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>(),
            _ => return false,
        };
        let kind = match &*arm.body {
            Expr::Path(p) => p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>(),
            _ => return false,
        };
        matches!((routed.as_slice(), kind.as_slice()),
            ([e, a], [k, b]) if *e == external_name && *k == kind_name && a == b)
    };
    match arms {
        Some(arms) if arms.iter().all(own) && arms.len() == commands.variants.len() => {}
        Some(_) | None => found.push((
            function.map_or(line, |f| f.sig.ident.span().start().line),
            format!(
                "`external_kind` does not give each command of `{external_name}` the kind of its \
                 own name in one arm of a `match`; the frame asks one carried example for each \
                 kind, which is one for each command only then"
            ),
        )),
    }
    found
}

/// Where in a block's text a literal stands, which decides whether it may.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Region {
    /// In `value_objects!`, where every number and text of a domain gets its type and its
    /// constants.
    Values,
    /// In `steps left` of `aggregate!`: a measure, counted in `nat`, which no business meaning has.
    Measure,
    /// In example data: `examples` of `command!`, the value or the context after `refuses`
    /// beside an invariant of a state in `aggregate!` or of the context in `bounded_context!`,
    /// and `scenario!`, where a literal is a value's number, written `OrderId(7)`.
    Example,
    /// Anywhere else: the invariants, decisions, arrows and reactions of the bounded context.
    Elsewhere,
}

/// A literal in the author's text: its line, as written, where it stands, and the type whose
/// number it is when it is written alone inside `T(..)`.
#[derive(Debug, Clone)]
pub struct Literal {
    pub line: usize,
    pub text: String,
    pub region: Region,
    pub wrapped_in: Option<String>,
}

/// What the rules that read the crate together need of a block's text.
#[derive(Debug, Default, Clone)]
pub struct Text {
    /// The number types a `value_objects!` declares.
    pub numbers: Vec<String>,
    /// The texts a `value_objects!` declares, `Address(Text);`.
    pub texts: Vec<String>,
    /// The lists a `value_objects!` declares, `Lines(List<Line>, at most 10);`, each with the
    /// most it holds, when it is written as a number.
    pub lists: Vec<(String, Option<usize>)>,
    /// `T([..])` in example data, a list written with its elements: `(line, T, how many)`.
    pub listed: Vec<(usize, String, usize)>,
    pub literals: Vec<Literal>,
    /// `T(..)` with anything but one literal inside: `(line, T)`. When `T` is a number of
    /// `value_objects!`, that builds a value from a bare number or takes one apart.
    pub wrapped: Vec<(usize, String)>,
    /// `.0` and the like, a field by its position: the line.
    pub positions: Vec<usize>,
    /// Every name the text writes.
    pub names: Vec<String>,
    /// Every name the text calls (`open_borrower(..)`), as the document reads it: a helper
    /// formula so called is a statement, which the document prints.
    pub calls: Vec<String>,
    /// `proved by <lemma>` in a row of `commands` of `bounded_context!`: `(line, lemma)`.
    pub proofs: Vec<(usize, String)>,
    /// `<Command> proved by <lemma>` in `proofs` of a tie: `(line, command, lemma)`.
    pub tie_proofs: Vec<(usize, String, String)>,
    /// Each theorem `theorems` of a `joins` names: `(line, lemma)`.
    pub theorems: Vec<(usize, String)>,
    /// `proved by <lemma>` in `aggregate!`, `command!` or `value_objects!`, after what the lemma
    /// gives an argument for (an arrow, a command of `handles`, a row of `steps left`, an
    /// operation): `(line, lemma)`.
    pub arguments: Vec<(usize, String)>,
    /// `shown by <scenario>` in a row of `commands` of `bounded_context!`: `(line, command,
    /// scenario)`.
    pub examples: Vec<(usize, String, String)>,
    /// The name a `bounded_context!` declares, and the command each proof is named for: `(lemma,
    /// command)`.
    pub context: Option<String>,
    pub proved_commands: Vec<(String, String)>,
    /// The name a `scenario!` declares.
    pub scenario: Option<String>,
    /// What the block names and where, read by the block's own parser (`trustbelt_dsl::shape`):
    /// `None` for `value_objects!`, and for a block that does not parse (which `unparsed`
    /// reports).
    pub shape: Option<trustbelt_dsl::Shape>,
    /// Whether the block does not parse, so that its shape is unknown.
    pub unshaped: bool,
    /// What a `bounded_context!` is, read from its head: `None` for the other blocks.
    pub head: Option<Head>,
    /// The name of the block's macro (`aggregate`), and the names it declares that no other
    /// block of the crate may declare, each with its line (see [`declares`]).
    pub block: String,
    pub declares: Vec<Named>,
    /// Every name the block takes, as the frame's `trustbelt-dsl` lists it from the functions
    /// that write the names (see [`taken_of`]): none of a block that does not parse, and none of
    /// the form `@gathered`.
    pub taken: Vec<TakenName>,
    /// The block's text as written, and the line its call stands at, for the rule `known`, which
    /// reads every block of the crate together with the blocks' own parsers.
    pub tokens: TokenStream,
    pub first: usize,
}

/// A name a block takes: every item it writes at the top of the module, and the functions of a
/// number of `value_objects!`, for the rule `taken`.
#[derive(Debug, Clone)]
pub struct TakenName {
    /// The name as Rust reads it (`r#Payment` is `Payment`), and the line of the author's name it
    /// is or is made of.
    pub name: String,
    pub line: usize,
    /// `None` at the top of the module, or the number among whose functions it stands.
    pub within: Option<String>,
    /// The author's own name, written as it is, rather than one the block makes or fixes.
    pub own: bool,
    /// What the block writes under it, what the author renames to free it, and an example.
    pub what: String,
    pub from: Option<String>,
    pub example: &'static str,
}

/// Every name a block takes, from `trustbelt_dsl::taken`; none of a block that does not parse,
/// which `unparsed` reports.
pub fn taken_of(name: &str, input: &TokenStream) -> Vec<TakenName> {
    let bare = |ident: &proc_macro2::Ident| {
        let text = ident.to_string();
        text.strip_prefix("r#").map_or(text.clone(), str::to_string)
    };
    trustbelt_dsl::taken(name, input.clone())
        .map(|taken| {
            taken
                .into_iter()
                .map(|t| TakenName {
                    name: bare(&t.name),
                    line: t.name.span().start().line,
                    within: t.within.as_ref().map(bare),
                    own: t.own,
                    what: t.what,
                    from: t.from,
                    example: t.example,
                })
                .collect()
        })
        .unwrap_or_default()
}

/// What a `bounded_context!` is, read from its head alone, with the lines of its names.
#[derive(Debug, Clone)]
pub enum Head {
    /// The block that declares a context: its name, and each part its `parts` names, the
    /// modules of its path after `crate` and its name (none for a context of one block).
    Declaring {
        name: Named,
        parts: Vec<(Vec<String>, Named)>,
    },
    /// A part, `part loans of Lender;`: its name, and the context it is part of.
    Part { name: Named, of: Named },
    /// `@gathered [..] { .. }`, the form only the blocks write.
    Gathered,
    /// A tie, `tie of Bookings to Members;`: the context it ties and those it ties it to.
    Tie { left: Named, to: Vec<Named> },
    /// A `joins`: its name, and each row's context with its tie.
    Joins {
        name: Named,
        rows: Vec<(Named, Option<Named>)>,
    },
    /// A head that does not parse, which `unparsed` reports.
    Unread,
}

/// What a `bounded_context!` is, from its head.
pub fn head_of(input: &TokenStream) -> Head {
    match trustbelt_dsl::context_block(input.clone()) {
        Ok(trustbelt_dsl::ContextBlock::Declaring { name, parts }) => Head::Declaring {
            name: named(&name),
            parts: parts
                .iter()
                .map(|path| {
                    (
                        path.module.iter().map(ToString::to_string).collect(),
                        named(&path.name),
                    )
                })
                .collect(),
        },
        Ok(trustbelt_dsl::ContextBlock::Part { name, of }) => Head::Part {
            name: named(&name),
            of: named(&of),
        },
        Ok(trustbelt_dsl::ContextBlock::Gathered) => Head::Gathered,
        Ok(trustbelt_dsl::ContextBlock::Tie { left, to }) => Head::Tie {
            left: named(&left),
            to: to.iter().map(named).collect(),
        },
        Ok(trustbelt_dsl::ContextBlock::Joins { name, rows }) => Head::Joins {
            name: named(&name),
            rows: rows
                .iter()
                .map(|(context, tie)| (named(context), tie.as_ref().map(named)))
                .collect(),
        },
        Err(_) => Head::Unread,
    }
}

/// Whether `@gathered [..]` names a part still to visit: what follows is not the whole context.
pub fn gathered_with_paths_left(input: &TokenStream) -> bool {
    input.clone().into_iter().nth(2).is_some_and(|tree| {
        matches!(tree, TokenTree::Group(group) if group.delimiter() == Delimiter::Bracket
            && !group.stream().is_empty())
    })
}

/// A name in a block's text, and its line.
pub type Named = (String, usize);

/// A name the author wrote, and its line.
pub fn named(ident: &proc_macro2::Ident) -> Named {
    (ident.to_string(), ident.span().start().line)
}

/// What a block names and where, or `Err` when it does not parse.
fn shaped(name: &str, input: &TokenStream) -> Result<Option<trustbelt_dsl::Shape>, ()> {
    match trustbelt_dsl::shape(name, input.clone()) {
        Ok(shape) => Ok(shape),
        // A scenario that does not parse names nothing the other blocks are read with; `unparsed`
        // reports it, and the rules that read where scenarios start pass it over.
        Err(_) if name == "scenario" => Ok(None),
        Err(_) => Err(()),
    }
}

/// Whether a literal is a number or a text: not `true` or `false`, which are names.
fn is_number_or_text(text: &str) -> bool {
    text.chars().next().is_some_and(|c| {
        c.is_ascii_digit() || c == '"' || c == '\'' || c == 'b' || c == 'r' || c == 'c'
    })
}

/// The top-level trees of a block's text, each with the region it stands in.
fn regions(name: &str, input: &TokenStream) -> Vec<(TokenTree, Region)> {
    let trees: Vec<TokenTree> = input.clone().into_iter().collect();
    let mut out = Vec::new();
    let mut region = match name {
        "value_objects" => Region::Values,
        "scenario" => Region::Example,
        _ => Region::Elsewhere,
    };
    for (at, tree) in trees.iter().enumerate() {
        // A field's `:` stands alone, as in `parts`.
        let next_is = |c: char| {
            matches!(trees.get(at + 1), Some(TokenTree::Punct(p))
                if p.as_char() == c && p.spacing() == proc_macro2::Spacing::Alone)
        };
        let next_group = matches!(trees.get(at + 1), Some(TokenTree::Group(_)));
        if let TokenTree::Ident(ident) = tree {
            let key = ident.to_string();
            region = match (name, key.as_str()) {
                ("aggregate", "left") if next_group => Region::Measure,
                ("aggregate", "become") if next_group => Region::Elsewhere,
                // The value an aggregate of one state refuses, `refuses { .. }` after its
                // invariant, and then `handles`, which is no example.
                ("aggregate", "refuses") if next_group => Region::Example,
                ("aggregate", "handles") if next_is(':') => Region::Elsewhere,
                ("command", "examples") if next_group => Region::Example,
                _ => region,
            };
        }
        out.push((tree.clone(), region));
    }
    out
}

/// What the rules need of the text of one block.
pub fn text_of(name: &str, input: &TokenStream) -> Text {
    let mut text = Text::default();
    match shaped(name, input) {
        Ok(shape) => text.shape = shape,
        Err(()) => text.unshaped = true,
    }
    if name == "bounded_context" {
        let head = head_of(input);
        if matches!(head, Head::Gathered) {
            // The form only the blocks write, which the rule `blocks` refuses: it says nothing
            // of the context a reader reads.
            text.shape = None;
            text.unshaped = false;
        }
        text.head = Some(head);
    }
    text.block = name.to_string();
    text.tokens = input.clone();
    text.declares = declares(name, input, text.head.as_ref());
    if !matches!(text.head, Some(Head::Gathered)) {
        text.taken = taken_of(name, input);
    }
    let trees = regions(name, input);
    walk(&trees, &mut text);
    text.calls = trustbelt_dsl::document::calls(input);
    if name == "value_objects" {
        // A number is a name followed by the type it holds, in parentheses, at the top; a text
        // holds the frame's `Text` there, and a list the frame's `List<..>`.
        let top: Vec<&TokenTree> = trees.iter().map(|(tree, _)| tree).collect();
        for pair in top.windows(2) {
            if let (TokenTree::Ident(ident), TokenTree::Group(group)) = (pair[0], pair[1])
                && group.delimiter() == Delimiter::Parenthesis
            {
                let held: Vec<TokenTree> = group.stream().into_iter().collect();
                match held.first() {
                    Some(TokenTree::Ident(first)) if first == "Text" && held.len() == 1 => {
                        text.texts.push(ident.to_string());
                    }
                    Some(TokenTree::Ident(first)) if first == "List" => {
                        let most = match held.last() {
                            Some(TokenTree::Literal(most)) => most.to_string().parse().ok(),
                            Some(_) | None => None,
                        };
                        text.lists.push((ident.to_string(), most));
                    }
                    Some(_) | None => text.numbers.push(ident.to_string()),
                }
            }
        }
    }
    if name == "aggregate" || name == "command" || name == "value_objects" {
        arguments(input, &mut text.arguments);
    }
    if name == "bounded_context" {
        let top: Vec<&TokenTree> = trees.iter().map(|(tree, _)| tree).collect();
        for pair in top.windows(2) {
            if let (TokenTree::Ident(key), TokenTree::Group(group)) = (pair[0], pair[1])
                && key == "commands"
            {
                for (line, routed, said, named) in clauses(&group.stream()) {
                    if said == "proved" {
                        text.proved_commands.push((named.clone(), routed));
                        text.proofs.push((line, named));
                    } else {
                        text.examples.push((line, routed, named));
                    }
                }
            }
            if let (TokenTree::Ident(key), TokenTree::Group(group)) = (pair[0], pair[1])
                && key == "proofs"
                && matches!(text.head, Some(Head::Tie { .. }))
            {
                let inner: Vec<TokenTree> = group.stream().into_iter().collect();
                for at in 0..inner.len() {
                    if let (
                        TokenTree::Ident(command),
                        Some(TokenTree::Ident(proved)),
                        Some(TokenTree::Ident(by)),
                        Some(TokenTree::Ident(lemma)),
                    ) = (
                        &inner[at],
                        inner.get(at + 1),
                        inner.get(at + 2),
                        inner.get(at + 3),
                    ) && proved == "proved"
                        && by == "by"
                    {
                        text.tie_proofs.push((
                            lemma.span().start().line,
                            command.to_string(),
                            lemma.to_string(),
                        ));
                    }
                }
            }
            if let (TokenTree::Ident(key), TokenTree::Group(group)) = (pair[0], pair[1])
                && key == "theorems"
            {
                for tree in group.stream() {
                    if let TokenTree::Ident(lemma) = tree {
                        text.theorems
                            .push((lemma.span().start().line, lemma.to_string()));
                    }
                }
            }
        }
    }
    if name == "bounded_context" {
        text.context = match &text.head {
            Some(Head::Declaring { name, .. }) => Some(name.0.clone()),
            Some(Head::Part { of, .. }) => Some(of.0.clone()),
            Some(Head::Gathered | Head::Tie { .. } | Head::Joins { .. }) => None,
            Some(Head::Unread) | None => trees.iter().find_map(|(tree, _)| match tree {
                TokenTree::Ident(ident) => Some(ident.to_string()),
                TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => None,
            }),
        };
    }
    if name == "scenario" {
        text.scenario = trees.iter().find_map(|(tree, _)| match tree {
            TokenTree::Ident(ident) => Some(ident.to_string()),
            TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => None,
        });
        // `proved by <lemma>` at the end of the scenario's body.
        for (tree, _) in &trees {
            if let TokenTree::Group(body) = tree
                && body.delimiter() == Delimiter::Brace
            {
                let inner: Vec<TokenTree> = body.stream().into_iter().collect();
                for at in 0..inner.len() {
                    if let (
                        TokenTree::Ident(proved),
                        Some(TokenTree::Ident(by)),
                        Some(TokenTree::Ident(lemma)),
                    ) = (&inner[at], inner.get(at + 1), inner.get(at + 2))
                        && proved == "proved"
                        && by == "by"
                    {
                        text.proofs
                            .push((lemma.span().start().line, lemma.to_string()));
                    }
                }
            }
        }
    }
    text
}

/// The lemmas a block other than `bounded_context!` names after `proved by`, at any depth:
/// `(line, lemma)`.
fn arguments(stream: &TokenStream, out: &mut Vec<(usize, String)>) {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(said) if said == "proved" => {
                if let (Some(TokenTree::Ident(by)), Some(TokenTree::Ident(name))) =
                    (trees.get(at + 1), trees.get(at + 2))
                    && by == "by"
                {
                    out.push((name.span().start().line, name.to_string()));
                }
            }
            TokenTree::Group(group) => arguments(&group.stream(), out),
            TokenTree::Ident(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
    }
}

/// The names a row of `commands` gives after `proved by` and `shown by`: `(line, command,
/// "proved" or "shown", name)`, the command being the name after `external`.
fn clauses(stream: &TokenStream) -> Vec<(usize, String, String, String)> {
    let trees: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut out = Vec::new();
    let mut routed: Option<String> = None;
    for (at, tree) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(word) if word == "external" || word == "internal" => {
                routed = match trees.get(at + 1) {
                    Some(TokenTree::Ident(name)) => Some(name.to_string()),
                    Some(_) | None => None,
                };
            }
            TokenTree::Ident(said) if said == "proved" || said == "shown" => {
                if let (Some(TokenTree::Ident(by)), Some(TokenTree::Ident(name)), Some(routed)) =
                    (trees.get(at + 1), trees.get(at + 2), &routed)
                    && by == "by"
                    // `proved by one step`, the old field's words, names no lemma: the block
                    // refuses it with what to write.
                    && !(name == "one"
                        && matches!(trees.get(at + 3), Some(TokenTree::Ident(step)) if step == "step"))
                {
                    out.push((
                        name.span().start().line,
                        routed.clone(),
                        said.to_string(),
                        name.to_string(),
                    ));
                }
            }
            TokenTree::Punct(semi) if semi.as_char() == ';' => routed = None,
            TokenTree::Ident(_)
            | TokenTree::Punct(_)
            | TokenTree::Group(_)
            | TokenTree::Literal(_) => {}
        }
    }
    out
}

/// Walks trees, each in its region, the inside of groups in the region of the group.
/// The trees inside a group, where a value an invariant refuses is example data: after the word
/// `refuses` and up to the `,` that ends it, `refuses { attempts: Attempts::NONE }` of a state in
/// the states of `aggregate!` and `refuses { orders: { .. }, rest: empty }` of an invariant in
/// `invariants` of `bounded_context!`; after `broken` too, the old word the blocks refuse with what
/// to write, so that the rule `literals` adds nothing to that refusal. No formula writes either
/// word followed by braces or by a name.
fn refused_values(
    trees: impl IntoIterator<Item = (TokenTree, Region)>,
) -> Vec<(TokenTree, Region)> {
    let trees: Vec<(TokenTree, Region)> = trees.into_iter().collect();
    let mut out = Vec::new();
    let mut example = false;
    for (at, (tree, region)) in trees.iter().enumerate() {
        match tree {
            TokenTree::Ident(ident)
                if (ident == "refuses" || ident == "broken") && *region == Region::Elsewhere =>
            {
                example = match trees.get(at + 1) {
                    Some((TokenTree::Group(group), _)) => group.delimiter() == Delimiter::Brace,
                    Some((TokenTree::Ident(_), _)) => true,
                    Some(_) | None => false,
                };
            }
            // What the examples of the contexts tied to one suppose of it, `stands: ..` of its
            // `open`, which is example data as the context an invariant refuses is.
            TokenTree::Ident(ident)
                if ident == "stands"
                    && *region == Region::Elsewhere
                    && matches!(trees.get(at + 1), Some((TokenTree::Punct(p), _)) if p.as_char() == ':') =>
            {
                example = true;
            }
            TokenTree::Punct(punct) if punct.as_char() == ',' => example = false,
            TokenTree::Ident(_)
            | TokenTree::Punct(_)
            | TokenTree::Group(_)
            | TokenTree::Literal(_) => {}
        }
        let region = if example { Region::Example } else { *region };
        out.push((tree.clone(), region));
    }
    out
}

fn walk(trees: &[(TokenTree, Region)], text: &mut Text) {
    for (at, (tree, region)) in trees.iter().enumerate() {
        let previous = at.checked_sub(1).map(|before| &trees[before].0);
        match tree {
            TokenTree::Group(group) => {
                // An attribute, such as a doc comment, holds no number of the domain.
                if group.delimiter() == Delimiter::Bracket
                    && matches!(previous, Some(TokenTree::Punct(p)) if p.as_char() == '#')
                {
                    continue;
                }
                let inside = refused_values(group.stream().into_iter().map(|t| (t, *region)));
                let wrapper = match previous {
                    Some(TokenTree::Ident(ident))
                        if group.delimiter() == Delimiter::Parenthesis =>
                    {
                        Some(ident.to_string())
                    }
                    _ => None,
                };
                match (inside.as_slice(), &wrapper) {
                    ([(TokenTree::Literal(literal), _)], Some(wrapper)) => {
                        let written = literal.to_string();
                        if *region != Region::Values && is_number_or_text(&written) {
                            text.literals.push(Literal {
                                line: literal.span().start().line,
                                text: written,
                                region: *region,
                                wrapped_in: Some(wrapper.clone()),
                            });
                        }
                        continue;
                    }
                    // A list of example data written with its elements, `Lines([..])`.
                    ([(TokenTree::Group(elements), _)], Some(wrapper))
                        if *region == Region::Example
                            && elements.delimiter() == Delimiter::Bracket =>
                    {
                        let elements =
                            refused_values(elements.stream().into_iter().map(|t| (t, *region)));
                        let written = elements
                            .split(|(tree, _)| {
                                matches!(tree, TokenTree::Punct(p) if p.as_char() == ',')
                            })
                            .filter(|element| !element.is_empty())
                            .count();
                        text.listed
                            .push((group.span().start().line, wrapper.clone(), written));
                    }
                    (_, Some(wrapper)) if *region != Region::Values => {
                        text.wrapped
                            .push((group.span().start().line, wrapper.clone()));
                    }
                    (_, Some(_) | None) => {}
                }
                walk(&inside, text);
            }
            TokenTree::Ident(ident) => text.names.push(ident.to_string()),
            TokenTree::Literal(literal) => {
                let written = literal.to_string();
                // `x.0`, and not the end of a range `0..3`.
                let dot = |back: usize| {
                    at.checked_sub(back).is_some_and(|before| {
                        matches!(&trees[before].0, TokenTree::Punct(p) if p.as_char() == '.')
                    })
                };
                let after_dot = dot(1) && !dot(2);
                if *region != Region::Values
                    && after_dot
                    && written.starts_with(|c: char| c.is_ascii_digit())
                {
                    text.positions.push(literal.span().start().line);
                } else if *region != Region::Values && is_number_or_text(&written) {
                    text.literals.push(Literal {
                        line: literal.span().start().line,
                        text: written,
                        region: *region,
                        wrapped_in: None,
                    });
                }
            }
            TokenTree::Punct(_) => {}
        }
    }
}

/// The names a block declares, by which `trustbelt expand` finds it: each number, choice and
/// record of `value_objects!`, and the name the other blocks declare first.
pub fn declared(name: &str, input: &TokenStream) -> Vec<String> {
    declared_at(name, input)
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

/// The names a block declares, each with its line: each number, choice and record of
/// `value_objects!`, the name of a bounded context or of a part, and the name the other blocks
/// declare first (an aggregate, a command, a scenario).
pub fn declared_at(name: &str, input: &TokenStream) -> Vec<Named> {
    let trees: Vec<TokenTree> = input.clone().into_iter().collect();
    if name == "value_objects" {
        return trees
            .windows(2)
            .filter_map(|pair| match pair {
                [TokenTree::Ident(ident), TokenTree::Group(group)]
                    if group.delimiter() != Delimiter::Bracket =>
                {
                    Some(named(ident))
                }
                _ => None,
            })
            .collect();
    }
    if name == "bounded_context" {
        match head_of(input) {
            Head::Declaring { name, .. } | Head::Part { name, .. } => return vec![name],
            Head::Tie { left, .. } => return vec![(format!("{}Tie", left.0), left.1)],
            Head::Joins { name, .. } => return vec![name],
            Head::Gathered | Head::Unread => {}
        }
    }
    trees
        .iter()
        .find_map(|tree| match tree {
            TokenTree::Ident(ident) => Some(named(ident)),
            TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => None,
        })
        .into_iter()
        .collect()
}

/// The names a block declares that no other block of the crate may declare, each with its line,
/// for the rule `blocks`: every name [`declared_at`] gives, but a part's, which is named with its
/// context (and two parts of one context of one name are refused by the rule `parts`), and
/// none of a `bounded_context!` whose head does not parse (which `unparsed` reports) or that is
/// written `@gathered` (which `blocks` refuses).
fn declares(name: &str, input: &TokenStream, head: Option<&Head>) -> Vec<Named> {
    match head {
        Some(Head::Part { .. } | Head::Gathered | Head::Unread) => Vec::new(),
        Some(Head::Declaring { .. } | Head::Tie { .. } | Head::Joins { .. }) | None => {
            declared_at(name, input)
        }
    }
}

/// Whether a macro called inside a function written by hand is refused there: one of the
/// frame's blocks, by any path, or the macro a part of a bounded context becomes, whose name
/// begins `__part_` and which only the blocks call.
pub fn refused_in_body(name: &str) -> bool {
    is_block_name(name) || name.starts_with(PART_MACRO)
}

/// How the name of the macro a part of a bounded context becomes begins.
pub const PART_MACRO: &str = "__part_";

/// Why a call of `name!` inside a function written by hand is refused, for the rule `blocks`.
pub fn in_body_refusal(name: &str) -> String {
    if name.starts_with(PART_MACRO) {
        format!(
            "`{name}!` is the macro a part of a bounded context becomes, and only the blocks call \
             it; called inside a function it is read by no rule and no document: delete it. A \
             part is read with the block that declares its context, which names it in `parts` \
             (`parts: crate::loan::context::loans,`)"
        )
    } else {
        format!(
            "`{name}!` is called inside a function written by hand, where no rule and no \
             document reads it; a block stands at the top of a file, outside `verus!` and \
             outside any function: move it there, with `use {BLOCK_CRATE}::{name};` at the top \
             of the file, as `{name}! {{ .. }}`"
        )
    }
}
