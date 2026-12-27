//! Shared namespace-resolved refined type alias extraction, contract injection, and nested
//! compound alias erasure for verification backends (`sal-prove` and `sal-emit/lean`).

use super::subst_self;
use sal_core::ast::{
    BinOp, ContractClause, Expr, Item, LawClause, MatchArm, Module, ParamMode, Pattern, Span, Stmt,
    TypeAliasDecl, TypeExpr, qualify,
};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Canonical resolved name of a declaration (idempotent when `name` is already qualified with `::`).
#[must_use]
pub fn canonical_alias_name(namespace: &[String], name: &str) -> String {
    if name.contains("::") { name.to_string() } else { qualify(namespace, name) }
}

fn conjoin_preds(preds: Vec<Expr>) -> Option<Expr> {
    let mut it = preds.into_iter();
    let first = it.next()?;
    Some(it.fold(first, |acc, next| {
        let span = next.span();
        Expr::Binary { op: BinOp::And, lhs: Box::new(acc), rhs: Box::new(next), span }
    }))
}

/// Collects `(refined_specs, all_int_alias_widths)` from an already-resolved `module`,
/// walking full alias chains from base-most to outermost, conjoining all ancestor predicates,
/// and including unrefined aliases of refined aliases (`type MyPort = Port`), keyed strictly
/// by resolved canonical name.
// @sace-calls canonical_alias_name
// @sace-calls conjoin_preds
#[must_use]
pub fn collect_refined_alias_specs(
    resolved: &Module,
) -> (BTreeMap<String, (IntWidth, Expr)>, BTreeMap<String, IntWidth>) {
    let mut aliases: BTreeMap<String, &TypeAliasDecl> = BTreeMap::new();
    let mut unit_bases: BTreeMap<String, &TypeExpr> = BTreeMap::new();
    for item in &resolved.items {
        match item {
            Item::TypeAlias(ta) => {
                aliases.insert(canonical_alias_name(&ta.namespace, &ta.name), ta);
            }
            Item::Unit(u) => {
                unit_bases.insert(canonical_alias_name(&u.namespace, &u.name), &u.base);
            }
            _ => {}
        }
    }
    let mut specs = BTreeMap::new();
    let mut widths = BTreeMap::new();
    for (canon, ta) in &aliases {
        let mut preds = Vec::new();
        let mut seen = BTreeSet::new();
        let mut cur: &TypeExpr = &ta.base;
        if let Some(p) = &ta.predicate {
            preds.push(p.clone());
        }
        seen.insert(canon.as_str());
        let mut base_width = None;
        while let TypeExpr::Named(n) = cur {
            if n == "Int" {
                base_width = Some(IntWidth::Int64);
                break;
            }
            if let Some(w) = IntWidth::from_type_name(n) {
                base_width = Some(w);
                break;
            }
            if !seen.insert(n.as_str()) {
                break;
            }
            if let Some(next_ta) = aliases.get(n) {
                if let Some(p) = &next_ta.predicate {
                    preds.push(p.clone());
                }
                cur = &next_ta.base;
            } else if let Some(ub) = unit_bases.get(n) {
                cur = ub;
            } else {
                break;
            }
        }
        let Some(width) = base_width else { continue };
        widths.insert(canon.clone(), width);
        preds.reverse();
        if let Some(pred) = conjoin_preds(preds) {
            specs.insert(canon.clone(), (width, pred));
        }
    }
    (specs, widths)
}

// @sace-calls subst_self
fn contract_expr_for_type(
    ty: &TypeExpr,
    var_name: &str,
    span: Span,
    specs: &BTreeMap<String, (IntWidth, Expr)>,
) -> Option<Expr> {
    match ty {
        TypeExpr::Named(name) => specs
            .get(name)
            .map(|(_, pred)| subst_self(pred, &Expr::Var(var_name.to_string(), span))),
        TypeExpr::Generic { name, args } if name == "Option" && args.len() == 1 => {
            let inner = contract_expr_for_type(&args[0], "$ref_v", span, specs)?;
            Some(Expr::Match {
                scrutinee: Box::new(Expr::Var(var_name.to_string(), span)),
                arms: vec![
                    MatchArm {
                        pattern: Pattern::simple_variant("Some", vec!["$ref_v".to_string()]), guard: None,
                        body: vec![Stmt::Expr { expr: inner, span }],
                        span,
                    },
                    MatchArm {
                        pattern: Pattern::Wildcard, guard: None,
                        body: vec![Stmt::Expr { expr: Expr::BoolLit(true, span), span }],
                        span,
                    },
                ],
                span,
            })
        }
        TypeExpr::Generic { name, args } if name == "Result" && args.len() == 2 => {
            let ok_pred = contract_expr_for_type(&args[0], "$ref_v", span, specs);
            let err_pred = contract_expr_for_type(&args[1], "$ref_e", span, specs);
            if ok_pred.is_none() && err_pred.is_none() {
                return None;
            }
            let mut arms = Vec::new();
            if let Some(p) = ok_pred {
                arms.push(MatchArm {
                    pattern: Pattern::simple_variant("Ok", vec!["$ref_v".to_string()]), guard: None,
                    body: vec![Stmt::Expr { expr: p, span }],
                    span,
                });
            }
            if let Some(p) = err_pred {
                arms.push(MatchArm {
                    pattern: Pattern::simple_variant("Err", vec!["$ref_e".to_string()]), guard: None,
                    body: vec![Stmt::Expr { expr: p, span }],
                    span,
                });
            }
            if arms.len() < 2 {
                arms.push(MatchArm {
                    pattern: Pattern::Wildcard, guard: None,
                    body: vec![Stmt::Expr { expr: Expr::BoolLit(true, span), span }],
                    span,
                });
            }
            Some(Expr::Match { scrutinee: Box::new(Expr::Var(var_name.to_string(), span)), arms, span })
        }
        _ => None,
    }
}

fn erase_type_all(ty: &mut TypeExpr, widths: &BTreeMap<String, IntWidth>) {
    match ty {
        TypeExpr::Named(name) => {
            if let Some(w) = widths.get(name) {
                *name = w.type_name().to_string();
            }
        }
        TypeExpr::Generic { args, .. } => args.iter_mut().for_each(|a| erase_type_all(a, widths)),
        TypeExpr::Array { elem, .. } => erase_type_all(elem, widths),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter_mut().for_each(|p| erase_type_all(&mut p.ty, widths));
            erase_type_all(ret, widths);
        }
    }
}

// @sace-calls erase_type_all
fn erase_type_nested(ty: &mut TypeExpr, widths: &BTreeMap<String, IntWidth>) {
    match ty {
        TypeExpr::Named(_) => {}
        TypeExpr::Generic { args, .. } => args.iter_mut().for_each(|a| erase_type_all(a, widths)),
        TypeExpr::Array { elem, .. } => erase_type_all(elem, widths),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter_mut().for_each(|p| erase_type_all(&mut p.ty, widths));
            erase_type_all(ret, widths);
        }
    }
}

// @sace-calls erase_type_nested
// @sace-calls erase_type_all
fn erase_nested_in_expr(expr: &mut Expr, widths: &BTreeMap<String, IntWidth>) {
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => {}
        Expr::UnitWrap { expr: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Try { expr: e, .. } => erase_nested_in_expr(e, widths),
        Expr::Unsafe { body, .. } => erase_nested_in_stmts(body, widths),
        Expr::Cast { expr: e, ty, .. } => {
            erase_nested_in_expr(e, widths);
            erase_type_nested(ty, widths);
        }
        Expr::Binary { lhs, rhs, .. } => {
            erase_nested_in_expr(lhs, widths);
            erase_nested_in_expr(rhs, widths);
        }
        Expr::Call { args, type_args, .. } => {
            args.iter_mut().for_each(|a| erase_nested_in_expr(&mut a.expr, widths));
            type_args.iter_mut().for_each(|t| erase_type_all(t, widths));
        }
        Expr::MethodCall { receiver, args, .. } => {
            erase_nested_in_expr(receiver, widths);
            args.iter_mut().for_each(|a| erase_nested_in_expr(&mut a.expr, widths));
        }
        Expr::CallExpr { callee, args, .. } => {
            erase_nested_in_expr(callee, widths);
            args.iter_mut().for_each(|a| erase_nested_in_expr(&mut a.expr, widths));
        }
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            erase_nested_in_expr(cond, widths);
            erase_nested_in_stmts(then_body, widths);
            erase_nested_in_stmts(else_body, widths);
        }
        Expr::Match { scrutinee, arms, .. } => {
            erase_nested_in_expr(scrutinee, widths);
            arms.iter_mut().for_each(|a| erase_nested_in_stmts(&mut a.body, widths));
        }
        Expr::ArrayLit { elements, .. } => elements.iter_mut().for_each(|e| erase_nested_in_expr(e, widths)),
        Expr::Closure { params, ret_type, body, .. } => {
            params.iter_mut().for_each(|p| erase_type_nested(&mut p.ty, widths));
            erase_type_nested(ret_type, widths);
            erase_nested_in_stmts(body, widths);
        }
    }
}

// @sace-calls erase_nested_in_expr
// @sace-calls erase_type_nested
fn erase_nested_in_stmts(stmts: &mut [Stmt], widths: &BTreeMap<String, IntWidth>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { ty, value, .. } => {
                if let Some(t) = ty {
                    erase_type_nested(t, widths);
                }
                erase_nested_in_expr(value, widths);
            }
            Stmt::Assign { target, value, .. } => {
                erase_nested_in_expr(target, widths);
                erase_nested_in_expr(value, widths);
            }
            Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                erase_nested_in_expr(cond, widths);
                erase_nested_in_stmts(then_body, widths);
                erase_nested_in_stmts(else_body, widths);
            }
            Stmt::While { cond, body, .. } => {
                erase_nested_in_expr(cond, widths);
                erase_nested_in_stmts(body, widths);
            }
            Stmt::ForRange { start, end, body, .. } => {
                erase_nested_in_expr(start, widths);
                erase_nested_in_expr(end, widths);
                erase_nested_in_stmts(body, widths);
            }
            Stmt::ForEach { iter, body, .. } => {
                erase_nested_in_expr(iter, widths);
                erase_nested_in_stmts(body, widths);
            }
            Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => erase_nested_in_stmts(body, widths),
            Stmt::Fiber(fiber) => {
                for arm in &mut fiber.arms {
                    arm.args.iter_mut().for_each(|arg| erase_nested_in_expr(&mut arg.expr, widths));
                    erase_nested_in_stmts(&mut arm.body, widths);
                }
            }
            Stmt::Match { scrutinee, arms, .. } => {
                erase_nested_in_expr(scrutinee, widths);
                arms.iter_mut().for_each(|a| erase_nested_in_stmts(&mut a.body, widths));
            }
            Stmt::Return { value: Some(v), .. } => erase_nested_in_expr(v, widths),
            Stmt::Expr { expr, .. } => erase_nested_in_expr(expr, widths),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn qualify_law_type(ty: &mut TypeExpr, ns: &[String], widths: &BTreeMap<String, IntWidth>) {
    match ty {
        TypeExpr::Named(name) => {
            if !name.contains("::") && !ns.is_empty() {
                let q = qualify(ns, name);
                if widths.contains_key(&q) {
                    *name = q;
                }
            }
        }
        TypeExpr::Generic { args, .. } => args.iter_mut().for_each(|a| qualify_law_type(a, ns, widths)),
        TypeExpr::Array { elem, .. } => qualify_law_type(elem, ns, widths),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter_mut().for_each(|p| qualify_law_type(&mut p.ty, ns, widths));
            qualify_law_type(ret, ns, widths);
        }
    }
}

/// Resolves `module`, injects parameter `requires`, `edit`-parameter post-state `ensures`,
/// return `ensures`, `Option`/`Result` payload contracts, and `law` `requires`, and erases
/// refined alias names in signatures and nested compound types.
// @sace-calls collect_refined_alias_specs
// @sace-calls contract_expr_for_type
// @sace-calls erase_type_all
// @sace-calls erase_type_nested
// @sace-calls erase_nested_in_stmts
// @sace-calls qualify_law_type
#[must_use]
pub fn lower_refined_spec_module(module: &Module) -> Module {
    let mut out = sal_core::checker::resolve_module(module);
    let (specs, widths) = collect_refined_alias_specs(&out);
    if specs.is_empty() && widths.is_empty() {
        return out;
    }
    for item in &mut out.items {
        match item {
            Item::Fn(f) => {
                let mut extra_req = Vec::new();
                let mut extra_ens = Vec::new();
                for p in &mut f.sig.params {
                    if let Some(expr) = contract_expr_for_type(&p.ty, &p.name, p.span, &specs) {
                        extra_req.push(ContractClause::Requires(expr.clone(), p.span));
                        if p.mode == ParamMode::Edit {
                            extra_ens.push(ContractClause::Ensures(expr, p.span));
                        }
                    }
                    erase_type_all(&mut p.ty, &widths);
                }
                if let Some(expr) = contract_expr_for_type(&f.sig.ret, "result", f.sig.span, &specs) {
                    extra_ens.push(ContractClause::Ensures(expr, f.sig.span));
                }
                erase_type_all(&mut f.sig.ret, &widths);
                if !extra_req.is_empty() {
                    extra_req.append(&mut f.contracts);
                    f.contracts = extra_req;
                }
                f.contracts.extend(extra_ens);
                erase_nested_in_stmts(&mut f.body, &widths);
                for ov in &mut f.target_overrides {
                    erase_nested_in_stmts(&mut ov.body, &widths);
                }
            }
            Item::ExternFn(sig) => {
                sig.params.iter_mut().for_each(|p| erase_type_all(&mut p.ty, &widths));
                erase_type_all(&mut sig.ret, &widths);
            }
            Item::Record(r) => r.fields.iter_mut().for_each(|f| erase_type_nested(&mut f.ty, &widths)),
            Item::Choice(c) => {
                for v in &mut c.variants {
                    v.fields.iter_mut().for_each(|f| erase_type_nested(&mut f.ty, &widths));
                }
            }
            Item::Law(l) => {
                let mut extra_req = Vec::new();
                for p in &mut l.params {
                    qualify_law_type(&mut p.ty, &l.namespace, &widths);
                    if let Some(expr) = contract_expr_for_type(&p.ty, &p.name, p.span, &specs) {
                        extra_req.push(LawClause::Requires(expr, p.span));
                    }
                    erase_type_all(&mut p.ty, &widths);
                }
                if !extra_req.is_empty() {
                    extra_req.append(&mut l.clauses);
                    l.clauses = extra_req;
                }
            }
            _ => {}
        }
    }
    out
}
