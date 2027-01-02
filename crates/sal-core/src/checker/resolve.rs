//! Logical namespace resolution.
//!
//! Rewrites every type, constructor, call, variant and unit reference of an item to
//! its qualified name (`a::b::name`) and names the item itself by its qualified name,
//! so the checker, the interpreter and target analysis keep comparing plain strings.
//! An unqualified name resolves to the item's own namespace first and then to
//! top-level items; any other namespace must be named (`ns::name`) and only exposes
//! `public` items, except to code inside the declaring namespace (or nested in it).
//! Modules without namespaces resolve to themselves, unchanged.

mod exposure;
mod variants;

use super::{Diagnostic, diag};
use crate::ast::{
    ContractClause, Expr, FnSig, Item, MatchArm, Module, Span, Stmt, TypeExpr, Visibility, qualify,
};
use crate::builtins::lookup_builtin;
use crate::builtins::poly::{CORE_INTRINSICS, POLY_BUILTINS};
use crate::builtins::types::{self, is_builtin_type_name};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
struct Scope {
    namespace: Vec<String>,
    visibility: Visibility,
}

/// Which declarations a reference may name, mirroring the checker's own lookups.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lookup {
    /// Type positions: units, records, and choices.
    Type,
    /// Variable positions: choice variants, then functions.
    Value,
    Pattern,
    /// Call callees: record constructors, then variants, then functions.
    Callee,
}

/// Qualified name of every declaration (and choice variant) with its namespace and
/// visibility. Types and values (`Item::namespace()`) are separate scopes, so a
/// `private record Foo` and a `public function Foo` never overwrite each other.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NameIndex {
    types: BTreeMap<String, Scope>,
    records: BTreeSet<String>,
    variants: BTreeMap<String, Scope>,
    owners: BTreeMap<String, BTreeSet<String>>,
    aliases: BTreeMap<String, String>,
    values: BTreeMap<String, Scope>,
    /// Unqualified name of a namespaced declaration to one qualified spelling, for hints.
    short: BTreeMap<String, String>,
}

impl NameIndex {
    // @sace-calls index_declarations
    pub fn from_items<'a>(items: impl IntoIterator<Item = &'a Item>) -> Self {
        Self::index_declarations(items)
    }

    fn lookup_scope(&self, qualified: &str, lookup: Lookup) -> Option<&Scope> {
        let value = || self.variants.get(qualified).or_else(|| self.values.get(qualified));
        match lookup {
            Lookup::Type => self.types.get(qualified),
            Lookup::Callee if self.records.contains(qualified) => self.types.get(qualified),
            Lookup::Pattern | Lookup::Value | Lookup::Callee => value(),
        }
    }

    /// No namespaced declarations: resolution is the identity.
    fn is_flat(&self) -> bool {
        self.short.is_empty() && self.variants.is_empty()
    }
}

/// Builtin functions, variants and types never need a namespace hint.
// @sace-calls is_builtin_type_name
fn is_builtin_name(name: &str) -> bool {
    lookup_builtin(name).is_some()
        || is_builtin_type_name(name)
        || POLY_BUILTINS.contains(&name)
        || CORE_INTRINSICS.contains(&name) || crate::builtins::float_math::is_float_math(name)
        || matches!(name, "Some" | "None" | "Ok" | "Err")
}

/// The qualified name of a declaration; already-qualified names are kept, so
/// resolving a resolved module is the identity.
fn own_name(namespace: &[String], name: &str) -> String {
    if name.contains("::") { name.to_string() } else { qualify(namespace, name) }
}

pub(super) struct Resolver<'a> {
    index: &'a NameIndex,
    namespace: Vec<String>,
    /// Parameters and bindings seen so far; they shadow declarations.
    pub(super) locals: BTreeSet<String>,
    symbol: String,
    span: Span,
    diags: Vec<Diagnostic>,
}

impl Resolver<'_> {
    // @sace-calls is_builtin_name
    // @sace-calls lookup_scope
    // @sace-calls constructor
    fn name(&mut self, name: &mut String, span: Span, lookup: Lookup) {
        let local = qualify(&self.namespace, name);
        if lookup != Lookup::Type && self.index.aliases.contains_key(&local) {
            name.clone_from(&local);
        }
        if name.contains("::") {
            if let Some(scope) = self.index.lookup_scope(name, lookup)
                && scope.visibility == Visibility::Private
                && !self.namespace.starts_with(&scope.namespace)
            {
                let ns = scope.namespace.join(".");
                self.diags.push(diag(
                    &self.symbol,
                    span,
                    format!("`{name}` is private to namespace `{ns}`"),
                    Some(format!("mark it `public` or use it from inside `namespace {ns}`")),
                ));
            }
            if lookup != Lookup::Type { self.constructor(name, span, lookup); }
            return;
        }
        if self.index.lookup_scope(&local, lookup).is_some() {
            *name = local;
        } else if self.index.lookup_scope(name, lookup).is_none()
            && !is_builtin_name(name)
            && let Some(qualified) = self.index.short.get(name.as_str())
        {
            self.diags.push(diag(
                &self.symbol,
                span,
                format!("`{name}` is declared in another namespace; refer to it as `{qualified}`"),
                None,
            ));
        }
        if lookup != Lookup::Type { self.constructor(name, span, lookup); }
    }

    // @sace-calls is_builtin_generic
    pub(super) fn ty(&mut self, ty: &mut TypeExpr) {
        match ty {
            // Lowercase opaque type parameters are never namespace-qualified.
            TypeExpr::Named(name) if crate::ast::is_type_param_name(name) => {}
            TypeExpr::Named(name) => self.name(name, self.span, Lookup::Type),
            TypeExpr::Generic { name, args } => {
                if !types::is_builtin_generic(name) {
                    self.name(name, self.span, Lookup::Type);
                }
                args.iter_mut().for_each(|arg| self.ty(arg));
            }
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => self.ty(elem),
            TypeExpr::IntLit(_) => {}
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.ty(lhs);
                self.ty(rhs);
            }
            TypeExpr::Fn { params, ret, contracts, .. } => {
                params.iter_mut().for_each(|p| self.ty(&mut p.ty));
                self.ty(ret);
                if !contracts.is_empty() {
                    let saved = self.locals.clone();
                    for p in params {
                        if let Some(name) = &p.name { self.locals.insert(name.clone()); }
                    }
                    self.locals.insert("result".to_string());
                    for clause in &mut contracts.0 {
                        let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) | ContractClause::Decreases(e, _)) = clause;
                        self.expr(e);
                    }
                    self.locals = saved;
                }
            }
        }
    }

    // @sace-calls own_name
    fn sig(&mut self, sig: &mut FnSig) {
        for param in &mut sig.params {
            self.ty(&mut param.ty);
            if let Some(default) = &mut param.default {
                self.expr(default);
            }
            self.locals.insert(param.name.clone());
        }
        self.ty(&mut sig.ret);
        sig.name = own_name(&self.namespace, &sig.name);
    }

    pub(super) fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Var(name, span) if !self.locals.contains(name.as_str()) => self.name(name, *span, Lookup::Value),
            Expr::GenericValue { name, type_args, span } => {
                if !self.locals.contains(name.as_str()) { self.name(name, *span, Lookup::Callee); }
                type_args.iter_mut().for_each(|ty| self.ty(ty));
            }
            Expr::Call { callee, args, span, type_args } => {
                if callee.starts_with("$spec.") {
                    let mut saved = self.locals.clone();
                    for arg in args {
                        if let Some(name) = &arg.name { self.locals.insert(name.clone()); }
                        self.expr(&mut arg.expr);
                    }
                    std::mem::swap(&mut self.locals, &mut saved);
                    return;
                }
                // A function-valued local shadows every declaration of the same name.
                if !self.locals.contains(callee.as_str()) { self.name(callee, *span, Lookup::Callee); }
                type_args.iter_mut().for_each(|ty| self.ty(ty));
                args.iter_mut().for_each(|arg| self.expr(&mut arg.expr));
            }
            Expr::UnitWrap { expr, unit, span } => {
                self.name(unit, *span, Lookup::Type);
                self.expr(expr);
            }
            Expr::Cast { expr, ty, .. } => {
                self.ty(ty);
                self.expr(expr);
            }
            Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. }
            | Expr::FieldAccess { base: expr, .. } => self.expr(expr),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::ChainedCmp { operands, .. } => {
                operands.iter_mut().for_each(|e| self.expr(e));
            }
            Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
                self.expr(receiver);
                args.iter_mut().for_each(|arg| self.expr(&mut arg.expr));
            }
            Expr::If { cond, then_body, else_body, .. } => { self.expr(cond); self.block(then_body); self.block(else_body); }
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                self.expr(scrutinee); pattern.visit_variants_mut(&mut |n| self.name(n, *span, Lookup::Pattern));
                let saved = self.locals.clone(); self.locals.extend(pattern.bound_names());
                self.stmts(then_body); self.locals = saved; self.block(else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| self.expr(e)),
            Expr::Unsafe { body, .. } => self.block(body),
            // @sace-calls closure_expr
            Expr::Closure { params, ret_type, body, .. } => self.closure_expr(params, ret_type, body),
            Expr::Var(..) | Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
        }
    }

    /// Pattern bindings are local to their arm.
    fn arms(&mut self, arms: &mut [MatchArm]) {
        for arm in arms {
            let saved = self.locals.clone();
            arm.pattern.visit_variants_mut(&mut |name| self.name(name, arm.span, Lookup::Pattern));
            self.locals.extend(arm.pattern.bound_names());
            if let Some(guard) = &mut arm.guard { self.expr(guard); }
            self.stmts(&mut arm.body);
            self.locals = saved;
        }
    }

    /// A nested block: its `let` bindings never shadow names after it.
    // @sace-calls stmts
    fn block(&mut self, stmts: &mut [Stmt]) {
        let saved = self.locals.clone();
        self.stmts(stmts);
        self.locals = saved;
    }

    pub(super) fn stmts(&mut self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    if let Some(ty) = ty { self.ty(ty); }
                    self.expr(value);
                    self.locals.insert(name.clone());
                }
                Stmt::Assign { target: a, value: b, .. } => {
                    self.expr(a);
                    self.expr(b);
                }
                Stmt::If { cond, then_body, else_body, .. } => { self.expr(cond); self.block(then_body); self.block(else_body); }
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                    self.expr(scrutinee); pattern.visit_variants_mut(&mut |n| self.name(n, *span, Lookup::Pattern));
                    let saved = self.locals.clone(); self.locals.extend(pattern.bound_names());
                    self.stmts(then_body); self.locals = saved; self.block(else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.block(body);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    let saved = self.locals.clone();
                    self.locals.insert(var.clone());
                    self.stmts(body);
                    self.locals = saved;
                }
                Stmt::ForEach { var, iter, body, .. } => {
                    self.expr(iter);
                    let saved = self.locals.clone();
                    self.locals.insert(var.clone());
                    self.stmts(body);
                    self.locals = saved;
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                Stmt::Return { value: Some(value), .. } | Stmt::Expr { expr: value, .. } => self.expr(value),
                Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => self.block(body),
                // @sace-calls fiber
                Stmt::Fiber(fiber) => self.fiber(fiber),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls sig
    // @sace-calls stmts
    // @sace-calls own_name
    // @sace-calls declaration
    fn item(&mut self, item: &mut Item) {
        let ns = self.namespace.clone();
        match item {
            Item::Unit(unit) => {
                self.ty(&mut unit.base);
                if let Some(delta) = &mut unit.delta {
                    self.ty(delta);
                }
                unit.name = own_name(&ns, &unit.name);
            }
            Item::TypeAlias(alias) => {
                self.ty(&mut alias.base);
                if let Some(pred) = &mut alias.predicate {
                    let saved = self.locals.clone();
                    self.locals.insert("self".to_string());
                    self.expr(pred);
                    self.locals = saved;
                }
                alias.name = own_name(&ns, &alias.name);
            }
            Item::Record(record) => {
                record.fields.iter_mut().for_each(|field| self.ty(&mut field.ty));
                if !record.invariants.is_empty() { let saved = self.locals.clone(); self.locals.insert("self".to_string()); record.invariants.iter_mut().for_each(|(inv, _)| self.expr(inv)); self.locals = saved; }
                record.name = own_name(&ns, &record.name);
            }
            Item::Choice(choice) => {
                for variant in &mut choice.variants {
                    variant.fields.iter_mut().for_each(|field| self.ty(&mut field.ty));
                    variant.name = self.index.declaration(&own_name(&ns, &choice.name), own_name(&ns, &variant.name));
                }
                choice.name = own_name(&ns, &choice.name);
            }
            Item::Fn(function) => {
                self.sig(&mut function.sig);
                for clause in &mut function.contracts {
                    match clause {
                        ContractClause::Requires(expr, _) | ContractClause::Decreases(expr, _) => self.expr(expr),
                        // `result` names the return value only in `ensures`; a parameter
                        // called `result` stays bound afterwards.
                        ContractClause::Ensures(expr, _) => {
                            let saved = self.locals.clone();
                            self.locals.insert("result".to_string());
                            self.expr(expr);
                            self.locals = saved;
                        }
                    }
                }
                let saved = self.locals.clone();
                self.stmts(&mut function.body);
                for ov in &mut function.target_overrides {
                    self.locals = saved.clone();
                    self.stmts(&mut ov.body);
                }
            }
            Item::ExternFn(sig) => self.sig(sig),
            Item::Test(test) => {
                self.stmts(&mut test.body);
                test.name = own_name(&ns, &test.name);
            }
            Item::Global(g) => {
                self.ty(&mut g.ty);
                self.expr(&mut g.value);
                g.name = own_name(&ns, &g.name);
            }
            Item::Const(c) => {
                if let Some(ty) = &mut c.ty { self.ty(ty); }
                self.expr(&mut c.value);
                c.name = own_name(&ns, &c.name);
            }
            Item::Flags(f) => {
                if let Some(ty) = &mut f.backing { self.ty(ty); }
                for m in &mut f.members {
                    self.expr(&mut m.value);
                }
                f.name = own_name(&ns, &f.name);
            }
            Item::Law(_) | Item::Use(_) => {}
        }
    }
}

/// Resolves one item against `index`, returning the qualified item and any
/// namespace or visibility diagnostics.
// @sace-calls item
// @sace-calls check_exposure
// @sace-calls is_flat
/// Resolves one item in place against `index`, returning namespace/visibility diagnostics.
// @sace-calls item
// @sace-calls check_exposure
// @sace-calls is_flat
pub(super) fn resolve_item_in_place(item: &mut Item, index: &NameIndex) -> Vec<Diagnostic> {
    if index.is_flat() && item.namespace_path().is_empty() { return Vec::new(); }
    let mut resolver = Resolver { index, namespace: item.namespace_path().to_vec(), locals: BTreeSet::new(), symbol: item.qualified_name(), span: item.span(), diags: Vec::new() };
    resolver.item(item);
    resolver.check_exposure(item);
    resolver.diags
}

// @sace-calls resolve_item_in_place
// @sace-calls is_flat
pub(super) fn resolve_item<'i>(item: &'i Item, index: &NameIndex) -> (Cow<'i, Item>, Vec<Diagnostic>) {
    if index.is_flat() && item.namespace_path().is_empty() { return (Cow::Borrowed(item), Vec::new()); }
    let mut resolved = item.clone();
    let diags = resolve_item_in_place(&mut resolved, index);
    (Cow::Owned(resolved), diags)
}

/// Resolves only a function signature (skipping body and contract resolution) for `SymbolTable`.
// @sace-calls sig
// @sace-calls is_flat
pub(super) fn resolve_fn_sig(sig: &FnSig, index: &NameIndex) -> FnSig {
    if index.is_flat() && sig.namespace.is_empty() { return sig.clone(); }
    let mut r = Resolver { index, namespace: sig.namespace.clone(), locals: BTreeSet::new(), symbol: qualify(&sig.namespace, &sig.name), span: sig.span, diags: Vec::new() };
    let mut out = sig.clone();
    r.sig(&mut out);
    out
}

/// Rewrites a module so every declaration and reference uses its qualified name, expanding any
/// `Item::Use` namespace shorthands first. Use it before running or analyzing a checked module
/// that contains namespaces or `use` declarations.
// @sace-calls expand_uses_in_module
// @sace-calls resolve_item
#[must_use]
pub fn resolve_module(module: &Module) -> Module {
    let owned_expanded;
    let expanded: &Module = if module.items.iter().any(|i| matches!(i, Item::Use(_))) {
        owned_expanded = super::uses::expand_uses_in_module(module).unwrap_or_else(|_| Module {
            items: module.items.iter().filter(|i| !matches!(i, Item::Use(_))).cloned().collect(),
        });
        &owned_expanded
    } else {
        module
    };
    let index = NameIndex::from_items(&expanded.items);
    Module {
        items: crate::parallel::par_map(&expanded.items, 32, |item| resolve_item(item, &index).0.into_owned()),
    }
}
