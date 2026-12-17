//! Shared test helpers for `crates/sal-mir/tests/*`.

#![allow(dead_code)]

use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_mir::debug_map::for_each_stmt;
use sal_mir::fir::FirExpr;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt};

/// Parse `src` or panic with the source attached.
pub fn parse_sal(src: &str) -> Module {
    parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"))
}

/// Parse and type-check `src`, panicking with diagnostics on failure.
pub fn check_sal(src: &str) -> Module {
    let module = parse_sal(src);
    if let Err(e) = check_module(&module) {
        panic!("check: {:#?}\n{src}", e.diagnostics);
    }
    module
}

/// First `FirExpr::Ite` reached through `Let` / `Ret` / `Check` wrappers.
pub fn find_fir_ite(e: &FirExpr) -> Option<(&FirExpr, &FirExpr, &FirExpr)> {
    match e {
        FirExpr::Ite { cond, then_e, else_e } => Some((cond, then_e, else_e)),
        FirExpr::Let { value, body, .. } => find_fir_ite(value).or_else(|| find_fir_ite(body)),
        FirExpr::Ret(x) | FirExpr::Check { then: x, .. } => find_fir_ite(x),
        _ => None,
    }
}

/// Collect every `MirExprKind::Runtime` symbol inside `e` in evaluation order.
fn collect_runtime_expr(e: &MirExpr, out: &mut Vec<String>) {
    match &e.kind {
        MirExprKind::Runtime { symbol, args, .. } => {
            out.push(symbol.clone());
            args.iter().for_each(|a| collect_runtime_expr(a, out));
        }
        MirExprKind::Field { base: x, .. }
        | MirExprKind::Unary { operand: x, .. }
        | MirExprKind::Cast(x)
        | MirExprKind::BitCount(_, x)
        | MirExprKind::OwnNew(x)
        | MirExprKind::DeepClone(x)
        | MirExprKind::Unbox { boxed: x, .. } => collect_runtime_expr(x, out),
        MirExprKind::Binary { lhs, rhs, .. }
        | MirExprKind::Wrapping { lhs, rhs, .. }
        | MirExprKind::Rotate { value: lhs, count: rhs, .. }
        | MirExprKind::ArrayGet { array: lhs, index: rhs } => {
            collect_runtime_expr(lhs, out);
            collect_runtime_expr(rhs, out);
        }
        MirExprKind::Call { args, .. } => {
            for a in args {
                if let MirArg::Value(v) = a {
                    collect_runtime_expr(v, out);
                }
            }
        }
        MirExprKind::View { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::FloatMath { args, .. } => {
            args.iter().for_each(|a| collect_runtime_expr(a, out));
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            fields.iter().for_each(|(_, v)| collect_runtime_expr(v, out));
        }
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => {}
    }
}

/// Every `sal_rt_*` runtime symbol called anywhere in `body`, in statement pre-order.
pub fn runtime_symbols_in_body(body: &[MirStmt]) -> Vec<String> {
    let mut out = Vec::new();
    for_each_stmt(body, &mut |_, s| match s {
        MirStmt::Let { value: e, .. }
        | MirStmt::Assign { value: e, .. }
        | MirStmt::TrapIf { cond: e, .. }
        | MirStmt::Expr(e)
        | MirStmt::Return(Some(e))
        | MirStmt::If { cond: e, .. }
        | MirStmt::While { cond: e, .. }
        | MirStmt::Match { scrutinee: e, .. } => collect_runtime_expr(e, &mut out),
        MirStmt::ForRange { start, end, .. } | MirStmt::ArraySet { index: start, value: end, .. } => {
            collect_runtime_expr(start, &mut out);
            collect_runtime_expr(end, &mut out);
        }
        MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
    });
    out
}

/// Every `sal_rt_*` runtime symbol called anywhere in `mir`, in function/statement order.
pub fn runtime_symbols_in_module(mir: &MirModule) -> Vec<String> {
    mir.functions.iter().flat_map(|f| runtime_symbols_in_body(&f.body)).collect()
}
