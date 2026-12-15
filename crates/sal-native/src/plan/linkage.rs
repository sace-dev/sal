#![forbid(unsafe_code)]
//! Native symbol policy, recursion-guard budget, and MIR recursion analysis shared across
//! Cranelift (JIT/AOT) and LLVM object backends.

use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt};
use std::collections::{BTreeMap, BTreeSet};

/// Stack bytes AOT/LLVM recursion may use below the first guarded frame of a thread (half of an
/// 8 MiB main-thread stack, so 10k-deep `Own` list recursion still fits).
pub(crate) const SAL_NATIVE_STACK_BUDGET: i64 = 4 << 20;

/// `true` if defining `symbol` as a global would capture or clash with a libc / libm /
/// loader / compiler-runtime / `sal_rt_*` symbol (SAL's own `__sal_*` helpers excepted): the
/// shared [`sal_core::symbols::c::is_reserved_c_symbol`] table every backend uses.
#[must_use]
pub(crate) fn is_reserved_c_symbol(symbol: &str) -> bool {
    sal_core::symbols::c::is_reserved_c_symbol(symbol)
}

// @sace-calls is_reserved_c_symbol
/// Object symbol of a SAL function that is not exported: a reserved `symbol` becomes
/// `.sal.fn.<symbol>`, any other one is kept.
#[must_use]
pub(crate) fn internal_fn_symbol(symbol: String) -> String {
    if is_reserved_c_symbol(&symbol) { format!(".sal.fn.{symbol}") } else { symbol }
}

// @sace-calls is_reserved_c_symbol
// @sace-calls mangle_symbol
/// Why the exported SAL function `name` cannot be exported from a native object, if it cannot.
#[must_use]
pub(crate) fn reserved_export_error(name: &str) -> Option<String> {
    let symbol = sal_mir::mir::mangle_symbol(name);
    is_reserved_c_symbol(&symbol).then(|| {
        format!(
            "`{name}` would be exported as the reserved C symbol `{symbol}`, which would hijack or clash with \
             libc, the compiler runtime or the `sal_rt_*` runtime; rename the function"
        )
    })
}

fn collect_expr_callees<'m>(e: &'m MirExpr, out: &mut BTreeSet<&'m str>) {
    match &e.kind {
        MirExprKind::Call { callee, args } => {
            out.insert(callee.as_str());
            for arg in args {
                if let MirArg::Value(x) = arg {
                    collect_expr_callees(x, out);
                }
            }
        }
        MirExprKind::Field { base: x, .. }
        | MirExprKind::Unary { operand: x, .. }
        | MirExprKind::Cast(x)
        | MirExprKind::BitCount(_, x)
        | MirExprKind::OwnNew(x)
        | MirExprKind::Unbox { boxed: x, .. }
        | MirExprKind::DeepClone(x) => collect_expr_callees(x, out),
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. }
        | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => {
            collect_expr_callees(a, out);
            collect_expr_callees(b, out);
        }
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => {
            for x in args {
                collect_expr_callees(x, out);
            }
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            for (_, x) in fields {
                collect_expr_callees(x, out);
            }
        }
        _ => {}
    }
}

// @sace-calls collect_expr_callees
fn collect_stmt_callees<'m>(stmts: &'m [MirStmt], out: &mut BTreeSet<&'m str>) {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) => {
                collect_expr_callees(e, out);
            }
            MirStmt::If { cond, then_body, else_body } => {
                collect_expr_callees(cond, out);
                collect_stmt_callees(then_body, out);
                collect_stmt_callees(else_body, out);
            }
            MirStmt::While { cond, body } => {
                collect_expr_callees(cond, out);
                collect_stmt_callees(body, out);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                collect_expr_callees(start, out);
                collect_expr_callees(end, out);
                collect_stmt_callees(body, out);
            }
            MirStmt::Match { scrutinee, arms } => {
                collect_expr_callees(scrutinee, out);
                for arm in arms {
                    collect_stmt_callees(&arm.body, out);
                }
            }
            MirStmt::ArraySet { index, value, .. } => {
                collect_expr_callees(index, out);
                collect_expr_callees(value, out);
            }
            MirStmt::Drop(_) | MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) => {}
        }
    }
}

// @sace-calls collect_stmt_callees
/// Functions that can call themselves through some chain of calls: Cranelift JIT and AOT give
/// each one a stack guard (`jit/stack_guard.rs`).
#[must_use]
pub(crate) fn mir_recursive_fns(mir: &MirModule) -> BTreeSet<String> {
    let mut edges: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for f in &mir.functions {
        let mut callees = BTreeSet::new();
        collect_stmt_callees(&f.body, &mut callees);
        edges.insert(f.name.as_str(), callees);
    }
    let mut recursive = BTreeSet::new();
    for f in &mir.functions {
        let root = f.name.as_str();
        let (mut seen, mut stack) = (BTreeSet::new(), vec![root]);
        while let Some(at) = stack.pop() {
            for &next in edges.get(at).into_iter().flatten() {
                if next == root {
                    recursive.insert(root.to_string());
                    stack.clear();
                    break;
                }
                if seen.insert(next) {
                    stack.push(next);
                }
            }
        }
    }
    recursive
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_shared_reserved_symbol_is_reserved_natively() {
        for sym in sal_core::symbols::c::RESERVED_C_SYMBOLS {
            assert!(is_reserved_c_symbol(sym), "{sym}");
            assert!(reserved_export_error(sym).is_some(), "{sym}");
        }
    }

    #[test]
    fn reserved_names_rename_internally_and_refuse_export() {
        for sym in ["memset", "malloc", "abort", "main", "sal_rt_dec_add", "__multi3", "__sal_rt_stack_guard", "_Exit", "_start", "_exit", "_init", "_fini", "__stack_chk_fail", "pthread_mutex_lock", "pthread_self", "getrandom", "posix_memalign", "sigaction", "clock_gettime"] {
            assert!(is_reserved_c_symbol(sym), "{sym}");
            assert_eq!(internal_fn_symbol(sym.to_string()), format!(".sal.fn.{sym}"));
        }
        for sym in ["add", "entry", "kernel", "wait", "__sal_max_Int", "__sal_closure_0", "sal_ns_6memset"] {
            assert!(!is_reserved_c_symbol(sym), "{sym}");
            assert_eq!(internal_fn_symbol(sym.to_string()), sym);
        }
        assert!(reserved_export_error("memset").is_some_and(|m| m.contains("rename")));
        assert!(reserved_export_error("ffi::memset").is_none(), "namespaced names are mangled");
        assert!(reserved_export_error("__sal_max_Int").is_none() && reserved_export_error("kernel").is_none());
        assert!(reserved_export_error("__sal_rt_evil").is_some_and(|m| m.contains("`__sal_rt_evil`")), "user `__sal_rt_*` exports are reserved");
    }
}
