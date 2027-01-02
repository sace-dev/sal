//! AST rewriter for `Item::Use` prefix aliases (`use a::b as c`) and opened namespaces (`use a::b`).

mod fiber;

use super::{OpenIndex, UseScope};
use crate::ast::{
    ContractClause, Expr, FnSig, Item, MatchArm, Span, Stmt, TypeExpr, Visibility,
    is_type_param_name,
};
use crate::builtins::lookup_builtin;
use crate::builtins::poly::{CORE_INTRINSICS, POLY_BUILTINS};
use crate::builtins::types::{is_builtin_generic, is_builtin_type_name};
use crate::checker::{Diagnostic, diag};
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpenKind {
    Type,
    Value,
    Callee,
}

fn is_builtin_symbol(name: &str) -> bool {
    is_builtin_type_name(name)
        || is_builtin_generic(name)
        || lookup_builtin(name).is_some()
        || POLY_BUILTINS.contains(&name)
        || CORE_INTRINSICS.contains(&name) || crate::builtins::float_math::is_float_math(name)
        || matches!(name, "Some" | "None" | "Ok" | "Err" | "Unit")
}

fn visible_in_ns(caller_ns: &str, decl_ns: &str, vis: Visibility) -> bool {
    vis == Visibility::Public
        || caller_ns == decl_ns
        || caller_ns
            .strip_prefix(decl_ns)
            .is_some_and(|rest| rest.starts_with("::"))
}

fn has_own(index: &OpenIndex, own_ns: &str, name: &str, kind: OpenKind) -> bool {
    if own_ns.is_empty() {
        return false;
    }
    let has_t = index.own_types.get(own_ns).is_some_and(|s| s.contains(name));
    let has_v = index.own_values.get(own_ns).is_some_and(|s| s.contains(name));
    match kind {
        OpenKind::Type => has_t,
        OpenKind::Value => has_v,
        OpenKind::Callee => has_t || has_v,
    }
}

fn has_top(index: &OpenIndex, name: &str, kind: OpenKind) -> bool {
    match kind {
        OpenKind::Type => index.top_types.contains(name),
        OpenKind::Value => index.top_values.contains(name),
        OpenKind::Callee => index.top_types.contains(name) || index.top_values.contains(name),
    }
}

/// Rewrites aliased and opened-namespace references in `item`, pushing any ambiguity diagnostics.
// @sace-calls item
pub(super) fn expand_item(
    index: &OpenIndex,
    scope: &UseScope,
    item: &mut Item,
    diags: &mut Vec<Diagnostic>,
) {
    if scope.aliases.is_empty() && scope.opens.is_empty() {
        return;
    }
    let mut expander = UseExpander {
        index,
        own_ns: item.namespace_path().join("::"),
        symbol: item.qualified_name(),
        scope,
        locals: BTreeSet::new(),
        item_span: item.span(),
        diags,
    };
    expander.item(item);
}

struct UseExpander<'a> {
    index: &'a OpenIndex,
    own_ns: String,
    symbol: String,
    scope: &'a UseScope,
    locals: BTreeSet<String>,
    item_span: Span,
    diags: &'a mut Vec<Diagnostic>,
}

impl UseExpander<'_> {
    // @sace-calls visible_in_ns
    fn matching_namespaces(&self, entries: Option<&Vec<(String, Visibility)>>, out: &mut Vec<String>) {
        let Some(entries) = entries else { return };
        for open in &self.scope.opens {
            if entries
                .iter()
                .any(|(ns, vis)| ns == open && visible_in_ns(&self.own_ns, ns, *vis))
                && !out.contains(open)
            {
                out.push(open.clone());
            }
        }
    }

    // @sace-calls has_own
    // @sace-calls matching_namespaces
    fn resolve_choice_prefix(&mut self, name: &mut String, span: Span) {
        let Some((head, _)) = name.split_once("::") else { return };
        if self.index.ns_roots.contains(head)
            || self.index.top_choices.contains(head)
            || has_own(self.index, &self.own_ns, head, OpenKind::Type)
        {
            return;
        }
        let mut matches = Vec::new();
        self.matching_namespaces(self.index.choices.get(head), &mut matches);
        match matches.as_slice() {
            [] => {}
            [only] => *name = format!("{only}::{name}"),
            [first, second, ..] => self.diags.push(diag(
                &self.symbol,
                span,
                format!(
                    "ambiguous unqualified name `{head}`: declared in both `{first}` and `{second}` (qualify as `{first}::{head}` or `{second}::{head}`)"
                ),
                None,
            )),
        }
    }

    // @sace-calls is_builtin_symbol
    // @sace-calls has_own
    // @sace-calls has_top
    // @sace-calls resolve_choice_prefix
    // @sace-calls matching_namespaces
    fn rewrite_name(&mut self, name: &mut String, span: Span, kind: OpenKind) {
        if let Some((head, tail)) = name.split_once("::") {
            if let Some(target) = self.scope.aliases.get(head) {
                *name = format!("{target}::{tail}");
                return;
            }
            if kind != OpenKind::Type {
                self.resolve_choice_prefix(name, span);
            }
            return;
        }
        if self.scope.opens.is_empty()
            || is_builtin_symbol(name)
            || has_own(self.index, &self.own_ns, name, kind)
            || has_top(self.index, name, kind)
        {
            return;
        }
        let mut matches = Vec::new();
        match kind {
            OpenKind::Type => self.matching_namespaces(self.index.types.get(name.as_str()), &mut matches),
            OpenKind::Value => self.matching_namespaces(self.index.values.get(name.as_str()), &mut matches),
            OpenKind::Callee => {
                self.matching_namespaces(self.index.types.get(name.as_str()), &mut matches);
                self.matching_namespaces(self.index.values.get(name.as_str()), &mut matches);
            }
        }
        match matches.as_slice() {
            [] => {}
            [only] => *name = format!("{only}::{name}"),
            [first, second, ..] => self.diags.push(diag(
                &self.symbol,
                span,
                format!(
                    "ambiguous unqualified name `{name}`: declared in both `{first}` and `{second}` (qualify as `{first}::{name}` or `{second}::{name}`)"
                ),
                None,
            )),
        }
    }

    // @sace-calls rewrite_name
    fn ty(&mut self, ty: &mut TypeExpr, span: Span) {
        match ty {
            TypeExpr::Named(name) if is_type_param_name(name) => {}
            TypeExpr::Named(name) => self.rewrite_name(name, span, OpenKind::Type),
            TypeExpr::Generic { name, args } => {
                if !is_builtin_generic(name) { self.rewrite_name(name, span, OpenKind::Type); }
                for arg in args { self.ty(arg, span); }
            }
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => self.ty(elem, span),
            TypeExpr::IntLit(_) => {}
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.ty(lhs, span);
                self.ty(rhs, span);
            }
            TypeExpr::Fn { params, ret, contracts, .. } => {
                for p in params.iter_mut() { self.ty(&mut p.ty, span); }
                self.ty(ret, span);
                if !contracts.is_empty() {
                    let saved = self.locals.clone();
                    params.iter().filter_map(|p| p.name.as_ref()).for_each(|n| { self.locals.insert(n.clone()); });
                    self.locals.insert("result".to_string());
                    contracts.0.iter_mut().for_each(|c| { let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) | ContractClause::Decreases(e, _)) = c; self.expr(e); });
                    self.locals = saved;
                }
            }
        }
    }

    // @sace-calls ty
    fn sig(&mut self, sig: &mut FnSig) {
        for p in &mut sig.params {
            self.ty(&mut p.ty, p.span);
            if let Some(default) = &mut p.default {
                self.expr(default);
            }
            self.locals.insert(p.name.clone());
        }
        self.ty(&mut sig.ret, sig.span);
    }

    // @sace-calls rewrite_name
    // @sace-calls ty
    // @sace-calls block
    // @sace-calls arms
    // @sace-calls stmts
    fn expr(&mut self, expr: &mut Expr) {
        match expr {
            Expr::Var(name, span) if !self.locals.contains(name.as_str()) => {
                self.rewrite_name(name, *span, OpenKind::Value);
            }
            Expr::GenericValue { name, type_args, span } => {
                if !self.locals.contains(name.as_str()) {
                    self.rewrite_name(name, *span, OpenKind::Callee);
                }
                for t in type_args { self.ty(t, *span); }
            }
            Expr::Call { callee, args, span, type_args } => {
                if callee.starts_with("$spec.") {
                    let saved = self.locals.clone();
                    for arg in args {
                        if let Some(n) = &arg.name {
                            self.locals.insert(n.clone());
                        }
                        self.expr(&mut arg.expr);
                    }
                    self.locals = saved;
                    return;
                }
                if !self.locals.contains(callee.as_str()) {
                    self.rewrite_name(callee, *span, OpenKind::Callee);
                }
                for t in type_args { self.ty(t, *span); }
                for a in args { self.expr(&mut a.expr); }
            }
            Expr::UnitWrap { expr, unit, span } => {
                self.rewrite_name(unit, *span, OpenKind::Type);
                self.expr(expr);
            }
            Expr::Cast { expr, ty, span } => {
                self.ty(ty, *span);
                self.expr(expr);
            }
            Expr::Unary { expr, .. }
            | Expr::Old { expr, .. }
            | Expr::Try { expr, .. }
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
                for a in args {
                    self.expr(&mut a.expr);
                }
            }
            Expr::If { cond, then_body, else_body, .. } => { self.expr(cond); self.block(then_body); self.block(else_body); }
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                self.expr(scrutinee); pattern.visit_variants_mut(&mut |n| self.rewrite_name(n, *span, OpenKind::Value));
                let saved = self.locals.clone(); self.locals.extend(pattern.bound_names());
                self.stmts(then_body); self.locals = saved; self.block(else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| self.expr(e)),
            Expr::Unsafe { body, .. } => self.block(body),
            Expr::Closure { params, ret_type, body, span, .. } => {
                for p in params.iter_mut() { self.ty(&mut p.ty, p.span); }
                self.ty(ret_type, *span);
                let saved = self.locals.clone();
                for p in params { self.locals.insert(p.name.clone()); }
                self.stmts(body);
                self.locals = saved;
            }
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => {}
        }
    }

    // @sace-calls rewrite_name
    // @sace-calls stmts
    fn arms(&mut self, arms: &mut [MatchArm]) {
        for arm in arms {
            let saved = self.locals.clone();
            arm.pattern.visit_variants_mut(&mut |name| self.rewrite_name(name, arm.span, OpenKind::Value));
            self.locals.extend(arm.pattern.bound_names());
            if let Some(guard) = &mut arm.guard { self.expr(guard); }
            self.stmts(&mut arm.body);
            self.locals = saved;
        }
    }

    // @sace-calls stmts
    fn block(&mut self, stmts: &mut [Stmt]) {
        let saved = self.locals.clone();
        self.stmts(stmts);
        self.locals = saved;
    }

    // @sace-calls ty
    // @sace-calls expr
    // @sace-calls block
    // @sace-calls arms
    fn stmts(&mut self, stmts: &mut [Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, span, .. } => {
                    if let Some(t) = ty {
                        self.ty(t, *span);
                    }
                    self.expr(value);
                    self.locals.insert(name.clone());
                }
                Stmt::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => { self.expr(cond); self.block(then_body); self.block(else_body); }
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                    self.expr(scrutinee); pattern.visit_variants_mut(&mut |n| self.rewrite_name(n, *span, OpenKind::Value));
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
                Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => self.block(body),
                Stmt::Fiber(fiber) => self.fiber(fiber),
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => self.expr(e),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls ty
    // @sace-calls sig
    // @sace-calls expr
    // @sace-calls stmts
    fn item(&mut self, item: &mut Item) {
        let span = self.item_span;
        match item {
            Item::Unit(u) => {
                self.ty(&mut u.base, span);
                if let Some(delta) = &mut u.delta {
                    self.ty(delta, span);
                }
            }
            Item::TypeAlias(alias) => {
                self.ty(&mut alias.base, span);
                if let Some(pred) = &mut alias.predicate {
                    let saved = self.locals.clone();
                    self.locals.insert("self".to_string());
                    self.expr(pred);
                    self.locals = saved;
                }
            }
            Item::Record(r) => {
                for f in &mut r.fields { self.ty(&mut f.ty, f.span); }
                if !r.invariants.is_empty() { let saved = self.locals.clone(); self.locals.insert("self".to_string()); r.invariants.iter_mut().for_each(|(inv, _)| self.expr(inv)); self.locals = saved; }
            }
            Item::Choice(c) => for v in &mut c.variants { for f in &mut v.fields { self.ty(&mut f.ty, f.span); } },
            Item::Fn(function) => {
                self.sig(&mut function.sig);
                for clause in &mut function.contracts {
                    match clause {
                        ContractClause::Requires(e, _) | ContractClause::Decreases(e, _) => self.expr(e),
                        ContractClause::Ensures(e, _) => {
                            let saved = self.locals.clone();
                            self.locals.insert("result".to_string());
                            self.expr(e);
                            self.locals = saved;
                        }
                    }
                }
                let saved = self.locals.clone();
                self.stmts(&mut function.body);
                for ov in &mut function.target_overrides { self.locals = saved.clone(); self.stmts(&mut ov.body); }
            }
            Item::ExternFn(sig) => self.sig(sig),
            Item::Test(test) => self.stmts(&mut test.body),
            Item::Law(law) => {
                for p in &mut law.params {
                    self.ty(&mut p.ty, p.span);
                    self.locals.insert(p.name.clone());
                }
                for clause in &mut law.clauses {
                    match clause {
                        crate::ast::LawClause::Let { name, ty, value, span } => {
                            if let Some(t) = ty {
                                self.ty(t, *span);
                            }
                            self.expr(value);
                            self.locals.insert(name.clone());
                        }
                        crate::ast::LawClause::Requires(e, _) | crate::ast::LawClause::Ensures(e, _) => {
                            self.expr(e);
                        }
                    }
                }
            }
            Item::Global(g) => {
                self.ty(&mut g.ty, span);
                self.expr(&mut g.value);
            }
            Item::Const(c) => {
                if let Some(ty) = &mut c.ty { self.ty(ty, span); }
                self.expr(&mut c.value);
            }
            Item::Flags(f) => {
                if let Some(ty) = &mut f.backing { self.ty(ty, span); }
                for m in &mut f.members {
                    self.expr(&mut m.value);
                }
            }
            Item::Use(_) => {}
        }
    }
}
