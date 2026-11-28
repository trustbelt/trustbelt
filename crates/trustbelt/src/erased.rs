//! What the plain build erases of the inside of `verus!`, and the names that stand where it does
//! not: the part of the rule `hidden` that holds a name imported under `#[cfg(verus_only)]`.
//!
//! The plain build expands `verus!` erasing every ghost item and every ghost part of an
//! executable one (`verus_builtin_macros`, `EraseGhost::EraseAll`, which is what it is when the
//! crate is not built by Verus), so what it erases is never resolved there and a name in it
//! needs no import. It erases:
//!
//! - a `spec fn`, a `proof fn`, an `axiom fn` and a `spec` or `proof` constant, whole, at the top
//!   of a module, in an `impl` and in a `trait`;
//! - of an executable function, its `requires`, `recommends`, `ensures`, `returns`, `decreases`,
//!   `opens_invariants`, `unwind` and prover, and the name of its result;
//! - in executable code, a `proof { .. }` block, an `assert(..)` (with `by`, and `assert forall`),
//!   an `assume(..)`, a `reveal(..)` or `hide(..)`, a `broadcast use`, a `let ghost` or `let
//!   tracked` statement whole, the value inside `Ghost(..)` and `Tracked(..)`, the `invariant`,
//!   `invariant_except_break`, `ensures` and `decreases` of a loop, and the `requires` and
//!   `ensures` of a closure;
//! - a `broadcast group`.
//!
//! It keeps, and so resolves every name of: the types of an executable function's parameters and
//! result, also inside `Ghost<..>` and `Tracked<..>` (a ghost type is not erased, since an
//! executable signature names it), the type arguments of `Ghost::<T>(..)`, a struct, an enum, a
//! type alias, an `impl` header and its associated types, the signature of an executable
//! method of a trait, an executable constant, and the rest of an executable body, the tokens of
//! a macro such as `assert!` or `vec!` among it (Rust's `assert!` is not Verus's `assert`).

use verus_syn::punctuated::Punctuated;
use verus_syn::visit::{self, Visit};
use verus_syn::{Expr, File, FnMode, Item, Pat, Stmt, UnOp};

/// Every name that stands in executable code in `file`, with its line: the first segment of each
/// path written without a leading `::` that is no local binding in scope, and the segment after
/// `self::`, `super::` or `crate::` at its start, each name in a pattern
/// that is no binding, and the same in the arguments of a macro other than `verus!` (read as
/// expressions where they parse as such, and as tokens otherwise); the inside of `verus!` is read
/// as items. The inside of an inline `mod` is a scope of its own and is not read, but for one that
/// reads every name of its parent (`use super::*;`, what a `scenario!` writes beside its lemma),
/// whose names are its parent's but for those it declares itself.
///
/// A name in a pattern is a binding when it begins with a lower-case letter, or is written with
/// `ref`, `mut` or `@`: a constant, a static or a unit struct a pattern could match is named in
/// upper case, which the workspace's lints hold (`non_upper_case_globals` and
/// `non_camel_case_types`, warnings that the workspace denies and the rule `escapes` keeps
/// denied).
pub fn executable(file: &File) -> Vec<(String, usize)> {
    let mut names = Executable {
        found: Vec::new(),
        scopes: Vec::new(),
        items: Vec::new(),
        erasing: true,
    };
    names.visit_file(file);
    names.found
}

/// Every name that stands in `file`, read as [`executable`] reads it but in what the plain build
/// erases too: a `spec fn` and a `proof fn`, the specification of a function (with its parameters
/// and the name of its result in scope), a `proof { .. }`, an `assert(..)` and an `assert forall`
/// (with what it binds in scope), a ghost value, a `let ghost`, a `broadcast use` and the
/// conditions of a loop or a closure. A name this gives and [`executable`] does not stands only
/// where the plain build erases it.
pub fn everywhere(file: &File) -> Vec<(String, usize)> {
    let mut names = Executable {
        found: Vec::new(),
        scopes: Vec::new(),
        items: Vec::new(),
        erasing: false,
    };
    names.visit_file(file);
    names.found
}

/// The names a path may start with to name a module, its parent or the crate, after which the
/// next segment is a name an import of the module, the parent or the crate's root may bind.
const MODULES: [&str; 3] = ["self", "super", "crate"];

/// Whether an item is `use super::*;`, which reads every name of the parent module.
pub(crate) fn reads_its_parent(item: &Item) -> bool {
    matches!(item, Item::Use(used) if used.leading_colon.is_none()
        && matches!(&used.tree, verus_syn::UseTree::Path(path) if path.ident == "super"
            && matches!(&*path.tree, verus_syn::UseTree::Glob(_))))
}

/// Whether a function or a constant of this mode is erased whole by the plain build.
fn ghost(mode: &FnMode) -> bool {
    match mode {
        FnMode::Spec(_) | FnMode::SpecChecked(_) | FnMode::Proof(_) | FnMode::ProofAxiom(_) => true,
        FnMode::Exec(_) | FnMode::Default => false,
    }
}

/// Whether a name in a pattern binds a new local rather than naming an item.
fn binds(pat: &verus_syn::PatIdent) -> bool {
    pat.by_ref.is_some()
        || pat.mutability.is_some()
        || pat.subpat.is_some()
        || !pat
            .ident
            .to_string()
            .starts_with(|c: char| c.is_ascii_uppercase())
}

/// The locals a pattern binds.
fn bindings(pat: &Pat) -> Vec<String> {
    struct Bound(Vec<String>);
    impl<'ast> Visit<'ast> for Bound {
        fn visit_pat_ident(&mut self, node: &'ast verus_syn::PatIdent) {
            if binds(node) {
                self.0.push(node.ident.to_string());
            }
            visit::visit_pat_ident(self, node);
        }
        // A type in a pattern binds nothing.
        fn visit_type(&mut self, _: &'ast verus_syn::Type) {}
    }
    let mut bound = Bound(Vec::new());
    bound.visit_pat(pat);
    bound.0
}

/// The locals the `let`s of a condition bind (`if let Some(x) = a && let Ok(y) = b`).
fn let_bindings(expr: &Expr) -> Vec<String> {
    match expr {
        Expr::Let(let_) => bindings(&let_.pat),
        Expr::Binary(binary) if matches!(binary.op, verus_syn::BinOp::And(_)) => {
            let mut out = let_bindings(&binary.left);
            out.extend(let_bindings(&binary.right));
            out
        }
        Expr::Paren(paren) => let_bindings(&paren.expr),
        _ => Vec::new(),
    }
}

/// The arguments of a macro read as `key => value` pairs separated by commas, each side an
/// expression: what `map!` takes. `None` when they are not so.
fn pairs(tokens: &proc_macro2::TokenStream) -> Option<Vec<Expr>> {
    let mut sides: Vec<Vec<proc_macro2::TokenTree>> = vec![Vec::new()];
    let mut arrows = 0;
    let trees: Vec<proc_macro2::TokenTree> = tokens.clone().into_iter().collect();
    let mut index = 0;
    while index < trees.len() {
        match &trees[index] {
            proc_macro2::TokenTree::Punct(punct) if punct.as_char() == ',' => {
                sides.push(Vec::new())
            }
            proc_macro2::TokenTree::Punct(punct)
                if punct.as_char() == '='
                    && punct.spacing() == proc_macro2::Spacing::Joint
                    && matches!(trees.get(index + 1), Some(proc_macro2::TokenTree::Punct(next)) if next.as_char() == '>') =>
            {
                arrows += 1;
                sides.push(Vec::new());
                index += 1;
            }
            tree => sides.last_mut()?.push(tree.clone()),
        }
        index += 1;
    }
    if arrows == 0 {
        return None;
    }
    sides
        .into_iter()
        .filter(|side| !side.is_empty())
        .map(|side| verus_syn::parse2::<Expr>(side.into_iter().collect()).ok())
        .collect()
}

struct Executable {
    found: Vec<(String, usize)>,
    /// The locals in scope, innermost last.
    scopes: Vec<Vec<String>>,
    /// The items of each inline module read, innermost last, which a name in it means before
    /// its parent's.
    items: Vec<Vec<String>>,
    /// What the plain build erases is left unread ([`executable`]), or read too
    /// ([`everywhere`]).
    erasing: bool,
}

impl Executable {
    fn local(&self, name: &str) -> bool {
        self.scopes
            .iter()
            .chain(&self.items)
            .any(|scope| scope.iter().any(|n| n == name))
    }

    /// Visits with these locals in scope.
    fn within(&mut self, locals: Vec<String>, visit: impl FnOnce(&mut Self)) {
        self.scopes.push(locals);
        visit(self);
        self.scopes.pop();
    }

    /// The executable part of a function: its generics, the types of its parameters and of its
    /// result, without its specification and without the name of its result, and its body with
    /// its parameters in scope. A function stands apart from the locals around it.
    fn function(&mut self, sig: &verus_syn::Signature, body: Option<&verus_syn::Block>) {
        let outer = std::mem::take(&mut self.scopes);
        self.visit_generics(&sig.generics);
        let mut params = Vec::new();
        for input in &sig.inputs {
            if let verus_syn::FnArgKind::Typed(typed) = &input.kind {
                params.extend(bindings(&typed.pat));
            }
            self.visit_fn_arg(input);
        }
        if let verus_syn::ReturnType::Type(_, _, named, ty) = &sig.output {
            self.visit_type(ty);
            if !self.erasing {
                // The specification, with the parameters and the name of the result in scope.
                let mut with_result = params.clone();
                if let Some(named) = named {
                    with_result.extend(bindings(&named.1));
                }
                self.within(with_result, |this| this.visit_signature_spec(&sig.spec));
            }
        } else if !self.erasing {
            self.within(params.clone(), |this| this.visit_signature_spec(&sig.spec));
        }
        if let Some(body) = body {
            self.within(params, |this| this.visit_block(body));
        }
        self.scopes = outer;
    }

    /// The conditions of a loop, read where the plain build's erasure is not followed.
    fn loop_conditions(
        &mut self,
        except_break: Option<&verus_syn::InvariantExceptBreak>,
        invariant: Option<&verus_syn::Invariant>,
        ensures: Option<&verus_syn::Ensures>,
        decreases: Option<&verus_syn::Decreases>,
    ) {
        if let Some(except_break) = except_break {
            self.visit_invariant_except_break(except_break);
        }
        if let Some(invariant) = invariant {
            self.visit_invariant(invariant);
        }
        if let Some(ensures) = ensures {
            self.visit_ensures(ensures);
        }
        if let Some(decreases) = decreases {
            self.visit_decreases(decreases);
        }
    }

    /// The arguments of a macro: as expressions separated by commas where they parse so
    /// (`vec![..]`, `assert!(..)`), and as tokens otherwise, where an identifier is a name unless
    /// `::` (but after `self`, `super` or `crate`) or one `.` stands before it or it is a local in
    /// scope.
    fn arguments(&mut self, tokens: &proc_macro2::TokenStream) {
        let parser = Punctuated::<Expr, verus_syn::Token![,]>::parse_terminated;
        match verus_syn::parse::Parser::parse2(parser, tokens.clone()) {
            Ok(exprs) => {
                for expr in &exprs {
                    self.visit_expr(expr);
                }
            }
            Err(_) => match pairs(tokens) {
                // `map![key => value, ..]`.
                Some(exprs) => {
                    for expr in &exprs {
                        self.visit_expr(expr);
                    }
                }
                None => self.idents(tokens.clone()),
            },
        }
    }

    fn idents(&mut self, tokens: proc_macro2::TokenStream) {
        let mut before: Vec<String> = Vec::new();
        for token in tokens {
            match &token {
                proc_macro2::TokenTree::Ident(ident) => {
                    let name = ident.to_string();
                    // After `::`, a name of the path, but one after `self::`, `super::` or
                    // `crate::`, which reaches what the file may import.
                    let after_path = before.len() >= 2
                        && before[before.len() - 2..] == [":", ":"]
                        && !(before.len() >= 3
                            && MODULES.contains(&before[before.len() - 3].as_str()));
                    // After `.`, a field or a method; after `..`, a name.
                    let after_dot = before.last().is_some_and(|last| last == ".")
                        && !(before.len() >= 2 && before[before.len() - 2] == ".");
                    if !after_path && !after_dot && !self.local(&name) {
                        self.found.push((name.clone(), ident.span().start().line));
                    }
                    before.push(name);
                }
                proc_macro2::TokenTree::Group(group) => {
                    self.idents(group.stream());
                    before.push(String::new());
                }
                proc_macro2::TokenTree::Punct(punct) => before.push(punct.as_char().to_string()),
                proc_macro2::TokenTree::Literal(_) => before.push(String::new()),
            }
        }
    }
}

impl<'ast> Visit<'ast> for Executable {
    fn visit_item(&mut self, node: &'ast Item) {
        match node {
            // A module that reads every name of its parent: its names are the parent's, but for
            // the items it declares.
            Item::Mod(verus_syn::ItemMod {
                content: Some((_, items)),
                ..
            }) if items.iter().any(reads_its_parent) => {
                let own = items
                    .iter()
                    .filter_map(|item| match item {
                        Item::Fn(function) => Some(function.sig.ident.to_string()),
                        _ => None,
                    })
                    .collect();
                self.items.push(own);
                for item in items {
                    self.visit_item(item);
                }
                self.items.pop();
            }
            // A scope of its own; no name is used by a `use`, and these are erased whole.
            Item::Mod(module) if module.content.is_some() => {}
            Item::Use(_) | Item::AssumeSpecification(_) => {}
            Item::BroadcastUse(_) | Item::BroadcastGroup(_) if self.erasing => {}
            _ => visit::visit_item(self, node),
        }
    }

    fn visit_item_fn(&mut self, node: &'ast verus_syn::ItemFn) {
        if !self.erasing || !ghost(&node.sig.mode) {
            self.function(&node.sig, Some(&node.block));
        }
    }

    fn visit_impl_item_fn(&mut self, node: &'ast verus_syn::ImplItemFn) {
        if !self.erasing || !ghost(&node.sig.mode) {
            self.function(&node.sig, Some(&node.block));
        }
    }

    fn visit_trait_item_fn(&mut self, node: &'ast verus_syn::TraitItemFn) {
        if !self.erasing || !ghost(&node.sig.mode) {
            self.function(&node.sig, node.default.as_ref());
        }
    }

    fn visit_item_const(&mut self, node: &'ast verus_syn::ItemConst) {
        if !self.erasing || !ghost(&node.mode) {
            self.visit_generics(&node.generics);
            self.visit_type(&node.ty);
            if let Some(block) = &node.block {
                self.visit_block(block);
            }
            if let Some(expr) = &node.expr {
                self.visit_expr(expr);
            }
        }
    }

    fn visit_impl_item_const(&mut self, node: &'ast verus_syn::ImplItemConst) {
        if !self.erasing || !ghost(&node.mode) {
            self.visit_generics(&node.generics);
            self.visit_type(&node.ty);
            if let Some(block) = &node.block {
                self.visit_block(block);
            }
            if let Some(expr) = &node.expr {
                self.visit_expr(expr);
            }
        }
    }

    fn visit_attribute(&mut self, _: &'ast verus_syn::Attribute) {}

    fn visit_broadcast_use(&mut self, node: &'ast verus_syn::BroadcastUse) {
        if !self.erasing {
            visit::visit_broadcast_use(self, node);
        }
    }

    /// A block's statements in order: a `let` brings its locals into scope for what follows it,
    /// after its value is read; `let ghost` and `let tracked` are erased whole.
    fn visit_block(&mut self, node: &'ast verus_syn::Block) {
        self.within(Vec::new(), |this| {
            for stmt in &node.stmts {
                match stmt {
                    Stmt::Local(local)
                        if this.erasing && (local.ghost.is_some() || local.tracked.is_some()) => {}
                    Stmt::Local(local) => {
                        if let Some(init) = &local.init {
                            this.visit_expr(&init.expr);
                            if let Some((_, diverge)) = &init.diverge {
                                this.visit_expr(diverge);
                            }
                        }
                        this.visit_pat(&local.pat);
                        let bound = bindings(&local.pat);
                        if let Some(scope) = this.scopes.last_mut() {
                            scope.extend(bound);
                        }
                    }
                    other => this.visit_stmt(other),
                }
            }
        });
    }

    fn visit_arm(&mut self, node: &'ast verus_syn::Arm) {
        self.visit_pat(&node.pat);
        self.within(bindings(&node.pat), |this| {
            if let Some((_, guard)) = &node.guard {
                this.visit_expr(guard);
            }
            this.visit_expr(&node.body);
        });
    }

    fn visit_expr(&mut self, node: &'ast Expr) {
        if !self.erasing {
            match node {
                // What it binds is in scope in its condition and in its proof.
                Expr::AssertForall(assert) => {
                    let mut bound = Vec::new();
                    for input in &assert.inputs {
                        bound.extend(bindings(input));
                        self.visit_pat(input);
                    }
                    self.within(bound, |this| {
                        this.visit_expr(&assert.expr);
                        if let Some((_, implies)) = &assert.implies {
                            this.visit_expr(implies);
                        }
                        this.visit_block(&assert.body);
                    });
                }
                _ => visit::visit_expr(self, node),
            }
            return;
        }
        match node {
            Expr::Assert(_) | Expr::AssertForall(_) | Expr::Assume(_) | Expr::RevealHide(_) => {}
            Expr::Unary(unary) if matches!(unary.op, UnOp::Proof(_)) => {}
            // `Ghost(..)` and `Tracked(..)`: the value is erased, the type arguments are not.
            Expr::Call(call)
                if call.args.len() == 1
                    && matches!(&*call.func, Expr::Path(path)
                    if path.qself.is_none()
                        && path.path.segments.len() == 1
                        && path.path.segments.first().is_some_and(|segment| {
                            segment.ident == "Ghost" || segment.ident == "Tracked"
                        })) =>
            {
                self.visit_expr(&call.func);
            }
            _ => visit::visit_expr(self, node),
        }
    }

    fn visit_expr_if(&mut self, node: &'ast verus_syn::ExprIf) {
        self.visit_expr(&node.cond);
        self.within(let_bindings(&node.cond), |this| {
            this.visit_block(&node.then_branch)
        });
        if let Some((_, otherwise)) = &node.else_branch {
            self.visit_expr(otherwise);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast verus_syn::ExprWhile) {
        self.visit_expr(&node.cond);
        if !self.erasing {
            self.loop_conditions(
                node.invariant_except_break.as_ref(),
                node.invariant.as_ref(),
                node.ensures.as_ref(),
                node.decreases.as_ref(),
            );
            if let Some(ensures) = &node.invariant_ensures {
                self.visit_invariant_ensures(ensures);
            }
        }
        self.within(let_bindings(&node.cond), |this| {
            this.visit_block(&node.body)
        });
    }

    fn visit_expr_loop(&mut self, node: &'ast verus_syn::ExprLoop) {
        if !self.erasing {
            self.loop_conditions(
                node.invariant_except_break.as_ref(),
                node.invariant.as_ref(),
                node.ensures.as_ref(),
                node.decreases.as_ref(),
            );
            if let Some(ensures) = &node.invariant_ensures {
                self.visit_invariant_ensures(ensures);
            }
        }
        self.visit_block(&node.body);
    }

    fn visit_expr_for_loop(&mut self, node: &'ast verus_syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.visit_pat(&node.pat);
        if !self.erasing {
            let mut bound = bindings(&node.pat);
            if let Some(named) = &node.expr_name {
                bound.push(named.0.to_string());
            }
            self.within(bound, |this| {
                this.loop_conditions(
                    node.invariant_except_break.as_ref(),
                    node.invariant.as_ref(),
                    node.ensures.as_ref(),
                    node.decreases.as_ref(),
                );
            });
        }
        self.within(bindings(&node.pat), |this| this.visit_block(&node.body));
    }

    fn visit_expr_closure(&mut self, node: &'ast verus_syn::ExprClosure) {
        let mut params = Vec::new();
        for input in &node.inputs {
            params.extend(bindings(&input.pat));
            self.visit_closure_arg(input);
        }
        if let verus_syn::ReturnType::Type(_, _, named, ty) = &node.output {
            self.visit_type(ty);
            if let Some(named) = named {
                params.extend(bindings(&named.1));
            }
        }
        self.within(params, |this| {
            if !this.erasing {
                if let Some(requires) = &node.requires {
                    this.visit_requires(requires);
                }
                if let Some(ensures) = &node.ensures {
                    this.visit_ensures(ensures);
                }
            }
            this.visit_expr(&node.body)
        });
    }

    fn visit_path(&mut self, node: &'ast verus_syn::Path) {
        if node.leading_colon.is_none()
            && let Some(first) = node.segments.first()
        {
            let name = first.ident.to_string();
            let local = node.segments.len() == 1 && self.local(&name);
            if !local {
                self.found.push((name, first.ident.span().start().line));
            }
            // `self::equal`, `super::equal`, `crate::equal`: the name after the modules at the
            // start of the path is one a file may import, as `equal` alone is.
            if let Some(after) = node
                .segments
                .iter()
                .find(|segment| !MODULES.contains(&segment.ident.to_string().as_str()))
                && after.ident != first.ident
            {
                self.found
                    .push((after.ident.to_string(), after.ident.span().start().line));
            }
        }
        visit::visit_path(self, node);
    }

    fn visit_pat_ident(&mut self, node: &'ast verus_syn::PatIdent) {
        if !binds(node) {
            self.found
                .push((node.ident.to_string(), node.ident.span().start().line));
        }
        visit::visit_pat_ident(self, node);
    }

    fn visit_macro(&mut self, node: &'ast verus_syn::Macro) {
        let verus = node
            .path
            .segments
            .last()
            .is_some_and(|segment| segment.ident == "verus");
        if verus {
            let tokens = verus_syn::rejoin_tokens(node.tokens.clone());
            if let Ok(inside) = verus_syn::parse2::<File>(tokens) {
                self.visit_file(&inside);
            }
            return;
        }
        self.visit_path(&node.path);
        self.arguments(&node.tokens);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names_in(text: &str) -> Vec<String> {
        let file = verus_syn::parse_file(text).expect("the sample parses");
        let mut names: Vec<String> = executable(&file).into_iter().map(|(n, _)| n).collect();
        names.sort();
        names.dedup();
        names
    }

    /// What the plain build erases is not read, and what it keeps is.
    #[test]
    fn only_what_the_plain_build_keeps_is_executable() {
        let text = r#"
spec fn s() -> bool { erased_in_spec() }
proof fn p() { erased_in_proof(); }
pub fn f(x: KeptParam, g: Ghost<KeptGhostType>) -> (out: KeptResult)
    requires erased_requires(x),
    ensures erased_ensures(out),
    decreases erased_decreases(),
{
    proof { erased_proof_block(); }
    assert(erased_assert());
    assert(erased_assert_by()) by { erased_by(); }
    assert forall|i: int| erased_forall(i) by {}
    let ghost erased_ghost_local = erased_ghost_value();
    let tracked erased_tracked = erased_tracked_value();
    let kept_local = Ghost::<KeptTurbofish>(erased_inside_ghost());
    let mut i = kept_value();
    while kept_condition(i)
        invariant erased_invariant(i),
        decreases erased_loop_decreases(i),
    {
        i = kept_body(i);
    }
    let c = |y: u8| -> u8 requires erased_closure_requires(y) { kept_closure_body(y) };
    assert!(kept_rust_assert());
    vec![kept_in_macro()];
    kept_last()
}
impl Trait for Kept {
    type Associated = KeptAssociated;
    open spec fn s(&self) -> bool { erased_impl_spec() }
    fn e(&self) -> KeptMethod { kept_method_body() }
}
pub struct KeptStruct { field: KeptFieldType }
spec const ERASED_CONST: u8 = erased_const_value();
const KEPT_CONST: u8 = kept_const_value();
broadcast use erased_broadcast;
mod inline { fn other_scope() -> u8 { other_scope_name() } }
"#;
        let names = names_in(text);
        let kept: Vec<&String> = names.iter().filter(|n| n.starts_with("erased")).collect();
        assert_eq!(kept, Vec::<&String>::new(), "{names:#?}");
        for wanted in [
            "KeptParam",
            "KeptGhostType",
            "KeptResult",
            "KeptTurbofish",
            "kept_value",
            "kept_condition",
            "kept_body",
            "kept_closure_body",
            "kept_rust_assert",
            "kept_in_macro",
            "kept_last",
            "Kept",
            "KeptAssociated",
            "KeptMethod",
            "kept_method_body",
            "KeptFieldType",
            "kept_const_value",
        ] {
            assert!(names.iter().any(|n| n == wanted), "{wanted}: {names:#?}");
        }
        assert!(!names.iter().any(|n| n == "other_scope_name"), "{names:#?}");
    }

    /// A name reached through `self::`, `super::` or `crate::` is the name a file may import, in
    /// a path and in a macro's tokens; one after `..` in tokens is a name, not a field.
    #[test]
    fn a_name_after_the_modules_of_a_path_or_after_a_range_is_read() {
        let names = names_in(
            "fn f() -> u8 { self::by_self(1) + super::by_super(2) + crate::m::by_crate(3) }
             fn g() -> u8 { m!(a; ..after_range()) + m!(b; self::in_tokens()) + m!(c; x.field) }",
        );
        for wanted in ["by_self", "by_super", "m", "after_range", "in_tokens"] {
            assert!(names.iter().any(|n| n == wanted), "{wanted}: {names:#?}");
        }
        for unwanted in ["by_crate", "field"] {
            assert!(
                !names.iter().any(|n| n == unwanted),
                "{unwanted}: {names:#?}"
            );
        }
    }

    /// Everywhere, what the plain build erases is read too, and what a specification, a
    /// quantifier, an `assert forall` or a `let ghost` binds is no name; a `map!` is read as its
    /// pairs, so that a field name in it is no name either.
    #[test]
    fn everywhere_reads_what_is_erased_and_not_what_it_binds() {
        let text = r#"
spec fn s(param: u8) -> bool { erased_in_spec(param) && forall|bound: int| uses(bound) }
proof fn p() ensures out_of_scope(), { erased_in_proof(); }
pub fn f(x: Kept) -> (result: bool)
    ensures result == erased_ensures(x),
{
    let ghost local = erased_ghost_value();
    assert forall|i: int| erased_forall(i, local) by {}
    let m = map![Key(1) => Value { field: 1 }];
    kept_last(m)
}
broadcast use erased_broadcast;
"#;
        let file = verus_syn::parse_file(text).expect("the sample parses");
        let mut names: Vec<String> = everywhere(&file).into_iter().map(|(n, _)| n).collect();
        names.sort();
        names.dedup();
        for wanted in [
            "erased_in_spec",
            "uses",
            "out_of_scope",
            "erased_in_proof",
            "Kept",
            "erased_ensures",
            "erased_ghost_value",
            "erased_forall",
            "Key",
            "Value",
            "kept_last",
            "erased_broadcast",
        ] {
            assert!(names.iter().any(|n| n == wanted), "{wanted}: {names:#?}");
        }
        for bound in ["param", "bound", "result", "local", "i", "field", "x", "m"] {
            assert!(!names.iter().any(|n| n == bound), "{bound}: {names:#?}");
        }
    }

    /// A module that reads every name of its parent, as a scenario's does, is read as its
    /// parent's names but for the functions it declares, in its own functions and in another
    /// module's; any other inline module is a scope of its own.
    #[test]
    fn a_module_that_reads_its_parent_names_what_the_parent_imports() {
        let text = r#"
mod a_paid_order {
    use super::*;
    spec fn given() -> Shop { earlier::then() }
    spec fn then() -> Shop { Shop { orders: map![OrderId(7) => Order::Paid], ..given() } }
}
mod apart {
    spec fn other() -> Unread { unread() }
}
"#;
        let file = verus_syn::parse_file(text).expect("the sample parses");
        let mut names: Vec<String> = everywhere(&file).into_iter().map(|(n, _)| n).collect();
        names.sort();
        names.dedup();
        assert_eq!(names, ["Order", "OrderId", "Shop", "earlier", "map"]);
    }
}
