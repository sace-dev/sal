//! Proved-total functions: the functions of a backend's executable `SAL-MIR` that provably
//! return a value for *every* argument, with no fault, no side effect and no memory access
//! visible to the caller (so a backend may mark them, e.g., LLVM `nounwind willreturn
//! speculatable memory(none)`, and drop the trap path of a module made only of them).
//!
//! The analysis is a least fixpoint and fail-closed: a function is total only when
//!
//! * it is `effects none` (`pure`), its facts are current ([`Elided::current`]), it declares no
//!   `requires` (checked *or* dropped: its certified sites would then hold only under the
//!   clause, and a speculated call may violate it), and it is not a `f$proved` clone;
//! * its parameters are by-value scalars (`Int*`, `Float*`, `Bool`; no `edit`), its result a
//!   scalar or `Unit`, and every value it handles is plain data (scalars, fixed arrays, records
//!   and choices of plain data: no heap handle, `String`, `Decimal`, view or `Own` box);
//! * it has no `Decimal` frame, no `Drop`, no secret scrub, no runtime builtin, no float
//!   intrinsic, no `while` loop (termination is unproved) and never assigns a `for` variable;
//! * every obligation site of its executable body (arithmetic, division, shift, rotate, cast,
//!   bounds, every remaining `TrapIf`) is a certified node of [`ProvedNodes`];
//! * every call is a by-value call of a function already proved total (so recursion and calls
//!   to externs are never total).

use super::{Elided, ProvedNodes};
use crate::mir::{MirArg, MirDecFrame, MirExpr, MirExprKind, MirFnOrigin, MirFunction, MirModule, MirStmt, MirType, obligation_site_nodes};
use sal_core::ast::ParamMode;
use std::collections::BTreeSet;

/// Deepest record / choice nesting [`plain`] follows before giving up (fail-closed).
const MAX_DEPTH: u32 = 32;

// @sace-calls standalone_total
// @sace-calls body_callees
/// Names of the proved-total functions of `mir` (see the module docs).
pub(super) fn total_functions(mir: &MirModule, proved: &ProvedNodes, el: &Elided) -> BTreeSet<String> {
    let candidates: Vec<(&MirFunction, BTreeSet<&str>)> = mir
        .functions
        .iter()
        .filter(|f| standalone_total(mir, f, proved, el))
        .map(|f| {
            let mut callees = BTreeSet::new();
            body_callees(&f.body, &mut callees);
            (f, callees)
        })
        .collect();
    let mut total = BTreeSet::new();
    loop {
        let before = total.len();
        for (f, callees) in &candidates {
            if !total.contains(&f.name) && callees.iter().all(|c| total.contains(*c)) {
                total.insert(f.name.clone());
            }
        }
        if total.len() == before {
            return total;
        }
    }
}

// @sace-calls plain_scalar
// @sace-calls stmts_total
// @sace-calls obligation_site_nodes
/// Every per-function condition of the module docs except the callees'.
fn standalone_total(mir: &MirModule, f: &MirFunction, proved: &ProvedNodes, el: &Elided) -> bool {
    let shape = f.pure
        && el.current.contains(&f.name)
        && !el.assumes.contains(&f.name)
        && matches!(f.origin, MirFnOrigin::User | MirFnOrigin::Synth)
        && f.dec_frame == MirDecFrame::Skip
        && f.keep_decimals.is_empty()
        && !mir.scrubs.fns.contains_key(&f.name)
        && f.params.iter().all(|p| p.mode != ParamMode::Edit && plain_scalar(&p.ty))
        && (f.ret == MirType::Unit || plain_scalar(&f.ret));
    shape
        && stmts_total(mir, &f.body, &mut Vec::new())
        && obligation_site_nodes(f, &|_| 0).iter().all(|(s, node)| proved.contains_key(&(*node, s.kind)))
}

const fn plain_scalar(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool)
}

// @sace-calls plain_scalar
/// `true` for plain data: no heap handle, string, decimal, view or box anywhere inside.
fn plain(mir: &MirModule, ty: &MirType, depth: u32) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match ty {
        MirType::Unit => true,
        MirType::Array(elem, _) => plain(mir, elem, depth + 1),
        MirType::Record(name) => mir.records.get(name).is_some_and(|r| r.fields.iter().all(|f| plain(mir, &f.ty, depth + 1))),
        MirType::Choice(name) => mir.choices.get(name).is_some_and(|c| c.variants.iter().all(|v| v.fields.iter().all(|f| plain(mir, &f.ty, depth + 1)))),
        other => plain_scalar(other),
    }
}

// @sace-calls plain
// @sace-calls expr_total
/// `true` when every statement of `stmts` is total-safe (`loop_vars`: enclosing `for` variables).
fn stmts_total(mir: &MirModule, stmts: &[MirStmt], loop_vars: &mut Vec<String>) -> bool {
    stmts.iter().all(|s| match s {
        MirStmt::Let { ty, value, .. } => plain(mir, ty, 0) && expr_total(mir, value),
        MirStmt::Assign { place, value } => !loop_vars.contains(&place.local) && plain(mir, &place.ty, 0) && expr_total(mir, value),
        MirStmt::ArraySet { place, index, value } => {
            matches!(place.ty, MirType::Array(..)) && !loop_vars.contains(&place.local) && plain(mir, &place.ty, 0) && expr_total(mir, index) && expr_total(mir, value)
        }
        MirStmt::If { cond, then_body, else_body } => expr_total(mir, cond) && stmts_total(mir, then_body, loop_vars) && stmts_total(mir, else_body, loop_vars),
        MirStmt::ForRange { var, ty, start, end, body } => {
            if !(matches!(ty, MirType::Int(_)) && expr_total(mir, start) && expr_total(mir, end)) {
                return false;
            }
            loop_vars.push(var.clone());
            let ok = stmts_total(mir, body, loop_vars);
            loop_vars.pop();
            ok
        }
        MirStmt::Match { scrutinee, arms } => {
            expr_total(mir, scrutinee) && arms.iter().all(|a| stmts_total(mir, &a.body, loop_vars))
        }
        MirStmt::TrapIf { cond, .. } => expr_total(mir, cond),
        MirStmt::Return(value) => value.as_ref().is_none_or(|v| expr_total(mir, v)),
        MirStmt::Expr(e) => expr_total(mir, e),
        MirStmt::Break | MirStmt::Continue => true,
        MirStmt::While { .. } | MirStmt::Drop(_) => false,
    })
}

// @sace-calls plain
/// `true` when `e` and every subexpression is plain data built without runtime calls.
fn expr_total(mir: &MirModule, e: &MirExpr) -> bool {
    if !plain(mir, &e.ty, 0) {
        return false;
    }
    let all = |es: &[MirExpr]| es.iter().all(|x| expr_total(mir, x));
    match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero | MirExprKind::Local(_) => true,
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) => expr_total(mir, x),
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } => {
            expr_total(mir, a) && expr_total(mir, b)
        }
        MirExprKind::Call { args, .. } => args.iter().all(|a| matches!(a, MirArg::Value(v) if expr_total(mir, v))),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().all(|(_, v)| expr_total(mir, v)),
        MirExprKind::ArrayLit(items) => all(items),
        MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Runtime { .. }
        | MirExprKind::OwnNew(_)
        | MirExprKind::Unbox { .. }
        | MirExprKind::DeepClone(_)
        | MirExprKind::View { .. }
        | MirExprKind::FloatMath { .. } => false,
    }
}

// @sace-calls expr_callees
/// Every function `stmts` call.
fn body_callees<'m>(stmts: &'m [MirStmt], out: &mut BTreeSet<&'m str>) {
    for s in stmts {
        match s {
            MirStmt::Let { value, .. } | MirStmt::Assign { value, .. } | MirStmt::Expr(value) | MirStmt::TrapIf { cond: value, .. } | MirStmt::Return(Some(value)) => expr_callees(value, out),
            MirStmt::ArraySet { index, value, .. } => {
                expr_callees(index, out);
                expr_callees(value, out);
            }
            MirStmt::If { cond, then_body, else_body } => {
                expr_callees(cond, out);
                body_callees(then_body, out);
                body_callees(else_body, out);
            }
            MirStmt::While { cond, body } => {
                expr_callees(cond, out);
                body_callees(body, out);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                expr_callees(start, out);
                expr_callees(end, out);
                body_callees(body, out);
            }
            MirStmt::Match { scrutinee, arms } => {
                expr_callees(scrutinee, out);
                for a in arms {
                    body_callees(&a.body, out);
                }
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
        }
    }
}

// @sace-calls expr_children
/// Every function `e` calls.
fn expr_callees<'m>(e: &'m MirExpr, out: &mut BTreeSet<&'m str>) {
    if let MirExprKind::Call { callee, .. } = &e.kind {
        out.insert(callee.as_str());
    }
    for child in crate::mir::refs::expr_children(e) {
        expr_callees(child, out);
    }
}

#[cfg(test)]
mod total_tests {
    use crate::elide::{PlainLowering, elide_proved_for_target, link_proved};
    use crate::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
    use crate::fir::lower_spec_to_fir_partial;
    use crate::mir::lower_module_to_mir;
    use crate::spec::lower_module_to_spec_mir;
    use std::collections::BTreeSet;

    const SRC: &str = "function sq(x: Int32) returns Int64\n  effects none\ndo\n  let w = x as Int64\n  return w * w\nend\n\
function sumSq(a: Int32, b: Int32) returns Int64\n  effects none\ndo\n  return sq(a) + sq(b)\nend\n\
function spin(n: Int) returns Int\n  effects none\ndo\n  var i = 0\n  while i < n\n    i = i + 1\n  end\n  return i\nend\n\
function need(x: Int) returns Int\n  effects none\n  requires x >= 1\ndo\n  return 100 / x\nend\n";

    fn totals(certify: &dyn Fn(&str) -> bool) -> Result<BTreeSet<String>, String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let spec = lower_module_to_spec_mir(&module, None).map_err(|e| e.to_string())?;
        let (fir, _) = lower_spec_to_fir_partial(&spec);
        let mut facts = ProvedFacts::default();
        for f in fir.functions.iter().filter(|f| certify(&f.name)) {
            let sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
            facts.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
        }
        let el = elide_proved_for_target(&module, sal_core::TargetId::Native, &facts, None, false);
        let mut mir = lower_module_to_mir(&el.module, None).map_err(|e| e.to_string())?;
        Ok(link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| e.to_string())?.total)
    }

    #[test]
    fn total_is_a_fail_closed_least_fixpoint() -> Result<(), String> {
        // `spin` (unbounded loop) and `need` (holds only under its `requires`) never are.
        assert_eq!(totals(&|_| true)?, BTreeSet::from(["sq".to_string(), "sumSq".to_string()]));
        // An unproved callee makes its caller non-total; no facts at all proves nothing.
        assert_eq!(totals(&|f| f != "sq")?, BTreeSet::new());
        assert_eq!(totals(&|_| false)?, BTreeSet::new());
        Ok(())
    }
}
